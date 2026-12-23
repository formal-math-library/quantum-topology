/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.ResidueRank.Move.Hankel
import Canon.Published3.LinearAlgebra.HankelMatrix

/-!
# Hankel and Toeplitz matrices of polynomials

The proof that ranks of residues do not change under a move of a braid compares the minors of
matrices formed with the coefficients of polynomials.  They are official Hankel and Toeplitz
matrices.

## Main results

* `Published3.Links.ResidueRank.hankel_eq_hankelMatrix`: the Hankel matrix of a polynomial.
* `Published3.Links.ResidueRank.toeplitz_eq_toeplitzMatrix`: the Toeplitz matrix of a polynomial.
-/

open Polynomial Cluster.ResidueRank

namespace Published3.Links.ResidueRank

variable {A : Type*} [CommRing A]

/-- **The Hankel matrix of a polynomial** is the official Hankel matrix of its coefficients, from
the index `o` on. -/
theorem hankel_eq_hankelMatrix (e : A[X]) (o : ℤ) (p q : ℕ) :
    hankel e o p q = hankelMatrix (fun k => intCoeff e (o + k)) p q :=
  Matrix.ext fun s t => congrArg (intCoeff e) (by push_cast; ring)

/-- **The Toeplitz matrix of a polynomial** is the official Toeplitz matrix of its coefficients. -/
theorem toeplitz_eq_toeplitzMatrix (e : A[X]) (N : ℕ) :
    toeplitz e N = toeplitzMatrix (intCoeff e) N N :=
  rfl

end Published3.Links.ResidueRank
