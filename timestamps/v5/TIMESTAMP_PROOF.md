# Cryptographic Timestamp Proof — paper_cerny-1969-conjecture-quasi-eulerian (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_cerny-1969-conjecture-quasi-eulerian (v5)`
- **Proof Package Generated:** `2026-12-23 04:11:01 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `6832b5ad880a9e96c5b1cb3bfbb41cb9310a8f756e6ae35a664ab982af66913b`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 04:10:59 UTC** (signed by DigiCert, serial `0xB8453B5EA885C655A73420228E61D0D0`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 04:11 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `quasi_eulerian_cerny_v5_frozen.pdf` | 551,051 | `4553d2e0ddf7db83437b968d368c296529b4892dabaa5f8a7bf8448fe3c66ce6` |
| `quasi_eulerian_cerny_v5.tex` | 84,113 | `e6ce060c6656889f30c3a53e142425cfe16c1e744de1124505675968516852db` |
| `quasi_eulerian_cerny_v5_source.zip` | 32,501 | `6c2aeabe9cc59f6c4363bff0b7d35e7b7521df95d7c99ecdab78d538663c7956` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `6832b5ad880a9e96c5b1cb3bfbb41cb9310a8f756e6ae35a664ab982af66913b`) at **`2026-12-23 04:10:59 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `quasi_eulerian_cerny_v5_frozen.pdf.tsr` certifies `quasi_eulerian_cerny_v5_frozen.pdf` (SHA-256 `4553d2e0ddf7db83437b968d368c296529b4892dabaa5f8a7bf8448fe3c66ce6`) at **`2026-12-23 04:10:59 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `6832b5ad880a9e96c5b1cb3bfbb41cb9310a8f756e6ae35a664ab982af66913b`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:11 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `quasi_eulerian_cerny_v5_frozen.pdf.ots` certifies `quasi_eulerian_cerny_v5_frozen.pdf` (SHA-256 `4553d2e0ddf7db83437b968d368c296529b4892dabaa5f8a7bf8448fe3c66ce6`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:11 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25551198
- **GitHub:** https://github.com/david44hello/paper_cerny-1969-conjecture-quasi-eulerian/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25551198`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_cerny-1969-conjecture-quasi-eulerian/tree/v5`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_cerny-1969-conjecture-quasi-eulerian`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `quasi_eulerian_cerny_v5_frozen.pdf` and `quasi_eulerian_cerny_v5_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
