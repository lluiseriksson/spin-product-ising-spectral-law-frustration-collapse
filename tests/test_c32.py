"""Automated verification tests for Cycle 32 (ARR-2026-673TF4ED8A9Z3TRY)."""

from pathlib import Path
import subprocess
import sys
import numpy as np

REPO = Path(__file__).resolve().parent.parent


def test_zero_float_suite_and_master_sha():
    res = subprocess.run(
        [sys.executable, str(REPO / "verify" / "verify_zero_float.py")],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "ALL_6_SUITES_ZERO_FLOAT_AST_CLEAN=PASS" in res.stdout
    assert "MASTER_SHA256=fc6b434bba958456bc7745c2417034d4091b0ee81e4d891ddcf13eb8ced7e491" in res.stdout


def test_reproduce_numerics_runs():
    res = subprocess.run(
        [sys.executable, str(REPO / "scripts" / "reproduce_numerics.py")],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "max_abs_err=" in res.stdout
    assert "Omega_c(Star)=" in res.stdout


def test_kab_four_line_inequality():
    for a in range(1, 12):
        for b in range(a, 12):
            u_star = 0.5 * np.sqrt(a * b * b / (a + b))
            ga = (np.sqrt(u_star ** 2 + a ** 2) - u_star) / a
            gb = (np.sqrt(u_star ** 2 + b ** 2) - u_star) / b
            assert abs(ga - 2.0 * u_star / b) < 1e-13
            assert gb <= 2.0 * u_star / a + 1e-13


def test_jordan_wigner_pi_flux_hypercube_all_d():
    for d in (1, 2, 3, 4, 5):
        n = 1 << d
        A = np.zeros((n, n))
        for v in range(n):
            for j in range(d):
                # parity of bits < j
                par = bin(v & ((1 << j) - 1)).count("1") % 2
                sgn = -1.0 if par == 1 else 1.0
                A[v, v ^ (1 << j)] = sgn
        err = np.linalg.norm(A @ A - d * np.eye(n))
        assert err < 1e-12


def test_k2m_critical_fraction_limit():
    for m in (9, 10, 20, 50, 200, 1000):
        rc = (m * m + m * np.sqrt(m * m + 16 * m + 16)) / (4 * (m + 1))
        assert 0.5 * m + 1.0 < rc < 0.5 * m + 1.5
        assert abs(rc - (0.5 * m + 1.5)) < 7.5 / m
    rc_big = (1000**2 + 1000 * np.sqrt(1000**2 + 16000 + 16)) / (4 * 1001)
    assert abs(1000 * (501.5 - rc_big) - 7.5) < 0.15


def test_finite_omega_scale_reversal():
    sys.path.insert(0, str(REPO))
    from scripts.reproduce_numerics import biclique_omega_c

    for d in (2, 3, 4, 8, 16, 32):
        oc_star, _ = biclique_omega_c(1, d)
        oc_ghz, _ = biclique_omega_c(d, d)
        assert oc_star < oc_ghz
        assert np.sqrt(d + 1.0) / d <= oc_star <= 2.0 / np.sqrt(d)
