import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Symplectic bases

A nondegenerate alternating bilinear form on a finite dimensional vector space has a basis
`e 0, e 1, …` in which it is the standard form of consecutive pairs, `ω (e (2 k), e (2 k + 1)) = 1`.
Consequently the square of the pair sum of an invertible alternating matrix is a positive multiple
of its determinant.

## Main results

* `FurtherProofs.DInvariant.Matrix.pairsMatrix`: the matrix of consecutive pairs.
-/

open Module Matrix Equiv Function

namespace FurtherProofs.DInvariant.Matrix

variable {R : Type*} [CommRing R]

/-- The matrix with the entry `1` at `(2 k, 2 k + 1)`, the entry `-1` at `(2 k + 1, 2 k)` and `0`
elsewhere. -/
def pairsMatrix (R : Type*) [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if (i : ℕ) % 2 = 0 ∧ (j : ℕ) = i + 1 then 1
    else if (j : ℕ) % 2 = 0 ∧ (i : ℕ) = j + 1 then -1 else 0

theorem pairsMatrix_apply {n : ℕ} (i j : Fin n) :
    pairsMatrix R n i j = if (i : ℕ) % 2 = 0 ∧ (j : ℕ) = i + 1 then 1
      else if (j : ℕ) % 2 = 0 ∧ (i : ℕ) = j + 1 then -1 else 0 := rfl

end FurtherProofs.DInvariant.Matrix
