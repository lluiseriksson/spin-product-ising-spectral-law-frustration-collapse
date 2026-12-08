#!/usr/bin/env python3
"""Reproduce all numerical benchmarks and tables for Cycle 32 (ARR-2026-673TF4ED8A9Z3TRY)."""

from itertools import product
import json
import numpy as np


def solve_Fs(Gamma_A, gammas, w, s):
    bound = sum(g * abs(wr) for g, wr in zip(gammas, w)) / Gamma_A + 1.0
    lo, hi = -bound, bound
    for _ in range(90):
        mid = 0.5 * (lo + hi)
        val = sum(
            g * (sr * np.sqrt(0.25 * mid * mid + wr * wr) - 0.5 * mid)
            for g, wr, sr in zip(gammas, w, s)
        ) - Gamma_A * mid
        if val > 0.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def exact_block_eigs(Gamma_A, gammas, w):
    m = len(w)
    dim = 1 << m
    D = np.array(
        [Gamma_A + sum(gammas[i] for i in range(m) if (st >> i) & 1) for st in range(dim)],
        dtype=float,
    )
    D_inv = 1.0 / np.sqrt(D)
    M = np.zeros((dim, dim))
    for st in range(dim):
        for ri in range(m):
            if w[ri] != 0.0:
                nbr = st ^ (1 << ri)
                M[st, nbr] += gammas[ri] * w[ri] * D_inv[st] * D_inv[nbr]
    return np.sort(np.linalg.eigvalsh(M))


def finite_omega_min_curv(p, w, Omega):
    """Exact minimum eigenvalue of D + Omega * D^{-1/2} X_w D^{-1/2} on 2^m states."""
    m = len(w)
    dim = 1 << m
    D = np.array([p + bin(st).count("1") for st in range(dim)], dtype=float)
    D_inv = 1.0 / np.sqrt(D)
    M = np.diag(D)
    for st in range(dim):
        for ri in range(m):
            if w[ri] != 0.0:
                nbr = st ^ (1 << ri)
                M[st, nbr] += Omega * w[ri] * D_inv[st] * D_inv[nbr]
    return float(np.min(np.linalg.eigvalsh(M)))


def biclique_omega_c(p, m):
    """Exact finite-Omega positivity threshold Omega_c for uniform biclique cut (p, m)
    via the (m+1)x(m+1) symmetric Dicke tridiagonal matrix B_{p,m}."""
    B = np.zeros((m + 1, m + 1))
    for r in range(m):
        val = p * np.sqrt((r + 1) * (m - r)) / ((p + r) * (p + r + 1))
        B[r, r + 1] = B[r + 1, r] = val
    lmax = float(np.max(np.linalg.eigvalsh(B)))
    return 1.0 / lmax, lmax


def main():
    print("=== TABLE 1: COMPLETE 2^m SPIN-PRODUCT SPECTRUM BIJECTION ===")
    spec_cases = [
        ("Uniform 3q", 1.0, [1.0, 1.0, 1.0], [1.0, 2.0, -3.0]),
        ("Het 4q + zeros", 2.5, [0.7, 1.3, 2.1, 0.4], [0.0, 3.0, -1.5, 0.0]),
        ("Het 5q dense", 0.5, [1.0, 2.0, 3.0, 4.0, 5.0], [2.0, -1.0, 0.5, 4.0, -3.0]),
    ]
    for label, GA, gs, ws in spec_cases:
        e_mat = exact_block_eigs(GA, gs, ws)
        e_law = np.sort([solve_Fs(GA, gs, ws, s) for s in product((-1, 1), repeat=len(ws))])
        err = float(np.max(np.abs(e_mat - e_law)))
        print(f"  {label:16s} (2^{len(ws)}={1<<len(ws):2d} eigs): max_abs_err={err:.2e}, lam_max={e_law[-1]:.8f}")

    print("\n=== TABLE 2: ORTHOGONAL FRUSTRATION SATURATION VS FERROMAGNETIC CEILING ===")
    for d in (2, 3, 4, 8, 12, 16, 32):
        ferro_bip = d / np.sqrt(2.0)
        star = d / np.sqrt(d + 1.0)
        ram = 2.0 * np.sqrt(d * (d - 1.0) / (d + 1.0))
        ratio = ferro_bip / star
        print(f"  d={d:2d}: ferro_bip={ferro_bip:.6f}, star(Q_d^pi/H_d)={star:.6f}, ratio={ratio:.4f}, Ram_UB={ram:.6f}")

    print("\n=== TABLE 3: COMPLETE GRAPH K_n FERRO VS PALEY/CONFERENCE ===")
    for n in (5, 6, 9, 13, 17, 25, 29):
        ferro = max(np.sqrt(p * (n - p) ** 2 / n) for p in range(1, n))
        paley = (n - 1) / np.sqrt(n)
        print(f"  K_{n:2d}: ferro={ferro:.6f}, Paley/Conf={paley:.6f}, ratio={ferro/paley:.4f}")

    print("\n=== TABLE 4: K_{2,m}^{(k)} FRUSTRATION PHASE TRANSITION ===")
    for m in (2, 3, 4, 5, 6, 10, 20):
        rc = (m * m + m * np.sqrt(m * m + 16 * m + 16)) / (4 * (m + 1))
        kc_star = m - int(np.floor(rc))
        print(f"  m={m:2d}: star={m/np.sqrt(m+1):.6f}, r_c={rc:.4f}, k_min_STAR={kc_star} (k/m={kc_star/m:.4f})")

    print("\n=== TABLE 5: FINITE-OMEGA POSITIVITY THRESHOLD & SCALE REVERSAL ===")
    for d in (1, 2, 3, 4, 8, 16, 32, 64, 128):
        oc_star, lm_star = biclique_omega_c(1, d)
        oc_ghz, lm_ghz = biclique_omega_c(d, d)
        lb_cliff = np.sqrt(d + 1.0) / d
        ub_cliff = 2.0 / np.sqrt(d)
        print(
            f"  d={d:3d}: Omega_c(Star)={oc_star:.6f} in [{lb_cliff:.4f}, {ub_cliff:.4f}] | "
            f"Omega_c(GHZ K_{{d,d}})={oc_ghz:.6f} | lmax(B_1,d)/sqrt(d)={lm_star/np.sqrt(d):.6f}"
        )


if __name__ == "__main__":
    main()
