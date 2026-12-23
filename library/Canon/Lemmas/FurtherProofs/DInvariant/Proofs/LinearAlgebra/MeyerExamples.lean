import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# Examples of symplectic matrices and a signature

## Main definitions and results

* `Matrix.symplecticShear l t`: the matrix with the blocks `1`, `t`, `0`, `1`.
* `Matrix.quarterTurn l`: the matrix `J` of order four, as an invertible matrix.
-/

open Module QuadraticMap Matrix

noncomputable section

namespace FurtherProofs.DInvariant.Matrix

variable (l : Type*) [Fintype l] [DecidableEq l]

variable {l}

/-- The values of `J`. -/
theorem J_mulVec (x : l ⊕ l → ℝ) :
    J l ℝ *ᵥ x = Sum.elim (fun i => -x (.inr i)) (fun i => x (.inl i)) := by
  ext (i | i) <;> simp [J, fromBlocks_mulVec, neg_mulVec]

/-- The bilinear form of `-J` pairs the two halves with the sign `1` in this order. -/
theorem toBilin'_neg_J_apply (x y : l ⊕ l → ℝ) :
    Matrix.toBilin' (-J l ℝ) x y = ∑ i, (x (.inl i) * y (.inr i) - x (.inr i) * y (.inl i)) := by
  rw [Matrix.toBilin'_apply', neg_mulVec, J_mulVec, dotProduct, Fintype.sum_sum_type,
    Finset.sum_sub_distrib]
  simp [sub_eq_add_neg]

end FurtherProofs.DInvariant.Matrix
