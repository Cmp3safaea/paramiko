"""
Client group-exchange must refuse a modulus shorter than the minimum it
just requested.

``KexGexSHA256`` advertises ``min_bits`` (2048) in
``SSH_MSG_KEX_DH_GEX_REQUEST``, but ``_parse_kexdh_gex_group`` still
continues the handshake for any prime from 1024 through 8192 bits. These
tests drive that parser through ``Transport``'s key-exchange dispatch and
fail until a prime shorter than the requested minimum is rejected before
any client public value is sent or any session key is derived.

Not covered here: a Paramiko server can still emit an out-of-range prime
when its moduli file has no size inside the client's range
(``paramiko/primes.py`` ``ModulusPack.get_modulus``, used from
``paramiko/kex_gex.py``). Group-exchange is not offered in server mode
unless the operator loads that file (``paramiko/transport.py``).
"""

import unittest
from hashlib import sha256
from io import BytesIO

from paramiko import RSAKey, Transport
from paramiko.common import MSG_KEXINIT, cMSG_KEXINIT
from paramiko.kex_gex import (
    KexGexSHA256,
    _MSG_KEXDH_GEX_GROUP,
    _MSG_KEXDH_GEX_REPLY,
    _MSG_KEXDH_GEX_REQUEST,
    _MSG_KEXDH_GEX_REQUEST_OLD,
    c_MSG_KEXDH_GEX_GROUP,
    c_MSG_KEXDH_GEX_REPLY,
)
from paramiko.kex_group14 import KexGroup14SHA256
from paramiko.message import Message
from paramiko.packet import Packetizer
from paramiko.ssh_exception import SSHException

from ._loop import LoopSocket
from .test_kex import FakeModulusPack


# RFC 3526 / Oakley 1024-bit MODP group, same value the older unit test feeds
# the client. Bit length is 1024, which is inside the live acceptance window.
P1024 = FakeModulusPack.P
# Next odd Miller-Rabin survivor (bases 2, 3, 5, 7, 11, 13, 23, 29, 31, 37)
# at or above 2^(bits-1) + the stated offset.
P1536 = (1 << 1535) + 0x12863  # search offset 0x12345
P2047 = (1 << 2046) + 0x543F7  # search offset 0x54321
P2048 = KexGroup14SHA256.P
P8193 = (1 << 8192) + 1


def _probable_prime(n):
    if n < 3 or n % 2 == 0:
        return n == 2
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for base in (2, 3, 5, 7, 11, 13, 23, 29, 31, 37):
        x = pow(base, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = pow(x, 2, n)
            if x == n - 1:
                break
        else:
            return False
    return True


class _RewindSwapsPrime(BytesIO):
    """
    First forward read returns ``initial``. A later rewind exposes
    ``swapped`` instead, so a check that re-parses the message observes a
    different modulus than the one it measured.
    """

    def __init__(self, initial, swapped):
        super().__init__(initial)
        self._swapped = swapped
        self._armed = False

    def read(self, n=-1):
        data = super().read(n)
        if not self._armed and self.getvalue() != self._swapped:
            if self.tell() >= len(self.getvalue()):
                self._armed = True
        return data

    def seek(self, offset, whence=0):
        if self._armed and self.getvalue() != self._swapped:
            self._armed = False
            super().seek(0)
            super().truncate(0)
            super().write(self._swapped)
        return super().seek(offset, whence)


class GexMinimumModulusTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.host_key = RSAKey.generate(2048)
        for prime, bits in (
            (P1024, 1024),
            (P1536, 1536),
            (P2047, 2047),
            (P2048, 2048),
        ):
            if prime.bit_length() != bits or not _probable_prime(prime):
                raise AssertionError(
                    "bad fixture prime of {} bits".format(bits)
                )
        if P8193.bit_length() != 8193:
            raise AssertionError("bad 8193-bit fixture")

    def setUp(self):
        self.client_sock = LoopSocket()
        self.server_sock = LoopSocket()
        self.client_sock.link(self.server_sock)
        self.transport = Transport(self.client_sock)
        self.transport.remote_version = "SSH-2.0-legacy-group-exchange"
        self.peer = Packetizer(self.server_sock)
        self.sent = []
        real_send = self.transport.packetizer.send_message

        def capture(data):
            self.sent.append(bytes(data.asbytes()))
            return real_send(data)

        self.transport.packetizer.send_message = capture

    def tearDown(self):
        self.client_sock.close()
        self.server_sock.close()

    def _server_kexinit(self):
        # Only the group-exchange method, so the client cannot pick a
        # higher-preference algorithm. Host key, cipher, MAC, and
        # compression are the client's defaults.
        m = Message()
        m.add_byte(cMSG_KEXINIT)
        m.add_bytes(b"\x11" * 16)
        m.add_list(["diffie-hellman-group-exchange-sha256"])
        m.add_list(["rsa-sha2-512"])
        m.add_list(["aes128-ctr"])
        m.add_list(["aes128-ctr"])
        m.add_list(["hmac-sha2-256"])
        m.add_list(["hmac-sha2-256"])
        m.add_list(["none"])
        m.add_list(["none"])
        m.add_list([])
        m.add_list([])
        m.add_boolean(False)
        m.add_int(0)
        return m

    def _negotiate(self):
        self.assertIn(
            "diffie-hellman-group-exchange-sha256",
            self.transport.preferred_kex,
        )
        self.peer.send_message(self._server_kexinit())
        ptype, message = self.transport.packetizer.read_message()
        self.assertEqual(MSG_KEXINIT, ptype)
        # Transport.run hands MSG_KEXINIT to this handler.
        self.transport._handler_table[ptype](message)
        self.assertIsInstance(self.transport.kex_engine, KexGexSHA256)
        self.assertEqual(
            "diffie-hellman-group-exchange-sha256",
            self.transport.kex_engine.name,
        )
        return self.transport.kex_engine

    def _requested_sizes(self):
        payloads = [
            payload
            for payload in self.sent
            if payload and payload[0] == _MSG_KEXDH_GEX_REQUEST
        ]
        self.assertTrue(payloads)
        body = Message(payloads[-1][1:])
        return body.get_int(), body.get_int(), body.get_int()

    def _dispatch(self, ptype, message):
        # Same expected-packet gate Transport.run uses before parse_next.
        expected = self.transport._expected_packet
        if ptype not in expected:
            raise SSHException(
                "Expecting packet from {!r}, got {:d}".format(expected, ptype)
            )
        self.transport._expected_packet = tuple()
        if not (30 <= ptype <= 41):
            self.fail("kex dispatch did not apply to {}".format(ptype))
        self.transport.kex_engine.parse_next(ptype, message)

    def _read_and_dispatch(self):
        ptype, message = self.transport.packetizer.read_message()
        self._dispatch(ptype, message)
        return ptype

    def _send_group(self, prime, generator=2):
        packet = Message()
        packet.add_byte(c_MSG_KEXDH_GEX_GROUP)
        packet.add_mpint(prime)
        packet.add_mpint(generator)
        self.peer.send_message(packet)
        return self._read_and_dispatch()

    def _assert_refused(self, prime):
        kex = self._negotiate()
        minimum, preferred, maximum = self._requested_sizes()
        self.assertEqual(kex.min_bits, minimum)
        self.assertEqual(kex.preferred_bits, preferred)
        self.assertEqual(kex.max_bits, maximum)
        self.assertLess(prime.bit_length(), minimum)
        before = len(self.sent)
        with self.assertRaises(SSHException) as caught:
            self._send_group(prime)
        text = str(caught.exception)
        self.assertIn("out of range", text)
        self.assertIn(str(prime.bit_length()), text)
        sent_after = self.sent[before:]
        self.assertFalse(
            any(payload[0] == 32 for payload in sent_after),
            "client sent SSH_MSG_KEX_DH_GEX_INIT for a short modulus",
        )
        self.assertIsNone(kex.e)
        self.assertIsNone(self.transport.K)
        self.assertIsNone(
            self.transport.packetizer._Packetizer__block_engine_out
        )

    def _finish_reply(self, kex, prime):
        self.assertEqual(prime, kex.p)
        self.assertGreaterEqual(kex.p.bit_length(), kex.min_bits)
        self.assertLessEqual(kex.p.bit_length(), kex.max_bits)
        self.assertEqual(pow(kex.g, kex.x, kex.p), kex.e)
        init = [
            payload for payload in self.sent if payload and payload[0] == 32
        ][-1]
        self.assertEqual(kex.e, Message(init[1:]).get_mpint())

        f = 3
        shared = pow(f, kex.x, kex.p)
        host_blob = self.host_key.asbytes()
        transcript = Message()
        transcript.add(
            self.transport.local_version,
            self.transport.remote_version,
            self.transport.local_kex_init,
            self.transport.remote_kex_init,
            host_blob,
        )
        if not kex.old_style:
            transcript.add_int(kex.min_bits)
        transcript.add_int(kex.preferred_bits)
        if not kex.old_style:
            transcript.add_int(kex.max_bits)
        transcript.add_mpint(kex.p)
        transcript.add_mpint(kex.g)
        transcript.add_mpint(kex.e)
        transcript.add_mpint(f)
        transcript.add_mpint(shared)
        digest = sha256(transcript.asbytes()).digest()
        signature = self.host_key.sign_ssh_data(
            digest, self.transport.host_key_type
        )
        reply = Message()
        reply.add_byte(c_MSG_KEXDH_GEX_REPLY)
        reply.add_string(host_blob)
        reply.add_mpint(f)
        reply.add_string(signature.asbytes())
        self.peer.send_message(reply)
        self.assertEqual(_MSG_KEXDH_GEX_REPLY, self._read_and_dispatch())
        self.assertEqual(shared, self.transport.K)
        self.assertEqual(digest, self.transport.H)
        self.assertEqual(digest, self.transport.session_id)
        self.assertIsNotNone(self.transport.host_key)
        self.assertIsNotNone(
            self.transport.packetizer._Packetizer__block_engine_out
        )
        self.assertTrue(any(payload[0] == 21 for payload in self.sent))

    def test_request_advertises_2048_bit_minimum(self):
        kex = self._negotiate()
        self.assertEqual((2048, 2048, 8192), self._requested_sizes())
        self.assertEqual(2048, kex.min_bits)

    def test_1024_bit_group_is_refused(self):
        self._assert_refused(P1024)

    def test_1536_bit_group_is_refused(self):
        self._assert_refused(P1536)

    def test_2047_bit_group_is_refused(self):
        self._assert_refused(P2047)

    def test_8193_bit_group_is_refused(self):
        kex = self._negotiate()
        minimum, _preferred, maximum = self._requested_sizes()
        self.assertGreater(P8193.bit_length(), maximum)
        self.assertGreaterEqual(2048, minimum)
        before = len(self.sent)
        with self.assertRaises(SSHException) as caught:
            self._send_group(P8193)
        self.assertIn("out of range", str(caught.exception))
        self.assertIn(str(P8193.bit_length()), str(caught.exception))
        self.assertFalse(
            any(payload[0] == 32 for payload in self.sent[before:])
        )
        self.assertIsNone(kex.e)
        self.assertIsNone(self.transport.K)

    def test_2048_bit_group_derives_session_keys(self):
        kex = self._negotiate()
        self.assertEqual(2048, self._requested_sizes()[0])
        self.assertEqual(_MSG_KEXDH_GEX_GROUP, self._send_group(P2048))
        self._finish_reply(kex, P2048)

    def test_reparsed_group_cannot_swap_in_a_shorter_prime(self):
        kex = self._negotiate()
        initial = Message()
        initial.add_mpint(P2048)
        initial.add_mpint(2)
        swapped = Message()
        swapped.add_mpint(P1024)
        swapped.add_mpint(2)
        buffer = _RewindSwapsPrime(initial.asbytes(), swapped.asbytes())
        message = Message()
        message.packet = buffer
        self._dispatch(_MSG_KEXDH_GEX_GROUP, message)
        self.assertEqual(P2048, kex.p)
        self._finish_reply(kex, P2048)
        # The trap is armed: a rewind now yields the 1024-bit prime, which
        # the finished exchange must not have used.
        buffer.seek(0)
        self.assertEqual(P1024, Message(buffer.getvalue()).get_mpint())
        self.assertEqual(pow(3, kex.x, P2048), self.transport.K)

    def test_floor_is_the_minimum_that_was_sent(self):
        kex = KexGexSHA256(self.transport)
        kex.min_bits = 3072
        kex.preferred_bits = 3072
        self.transport.kex_engine = kex
        # Cipher and host-key fields are unused when the group is refused
        # before the reply, but start_kex only needs a live transport.
        self.transport.local_cipher = "aes128-ctr"
        self.transport.local_mac = "hmac-sha2-256"
        kex.start_kex()
        self.assertEqual((3072, 3072, 8192), self._requested_sizes())
        before = len(self.sent)
        with self.assertRaises(SSHException) as caught:
            self._send_group(P2048)
        self.assertIn("out of range", str(caught.exception))
        self.assertIn("2048", str(caught.exception))
        self.assertFalse(
            any(payload[0] == 32 for payload in self.sent[before:])
        )
        self.assertIsNone(self.transport.K)

    def test_old_style_request_also_refuses_1024_bit_group(self):
        # Production clients send the new request. The old single-size
        # request is still parsed by the same group handler.
        kex = KexGexSHA256(self.transport)
        self.transport.kex_engine = kex
        kex.start_kex(_test_old_style=True)
        self.assertEqual(kex.min_bits, 2048)
        self.assertTrue(
            any(
                payload and payload[0] == _MSG_KEXDH_GEX_REQUEST_OLD
                for payload in self.sent
            )
        )
        before = len(self.sent)
        with self.assertRaises(SSHException) as caught:
            self._send_group(P1024)
        self.assertIn("out of range", str(caught.exception))
        self.assertFalse(
            any(payload[0] == 32 for payload in self.sent[before:])
        )
        self.assertIsNone(self.transport.K)
