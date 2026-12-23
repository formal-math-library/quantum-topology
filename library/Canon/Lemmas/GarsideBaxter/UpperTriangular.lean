/-
The diagonal of a product of upper triangular matrices.
-/
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Products of upper triangular matrices

The diagonal of a product of upper triangular matrices is the product of the diagonals.

## Main statements

* `GarsideBaxter.mul_apply_self_of_isUpperTriangular`
-/

open Matrix

namespace GarsideBaxter

/-- The diagonal of a product of upper triangular matrices. -/
theorem mul_apply_self_of_isUpperTriangular {n R : Type*} [Fintype n] [LinearOrder n]
    [NonUnitalNonAssocSemiring R] {A B : Matrix n n R}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) (i : n) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i (fun t _ ht => ?_) (by simp)]
  rcases lt_or_gt_of_ne ht with h | h
  · rw [hA h, zero_mul]
  · rw [hB h, mul_zero]

end GarsideBaxter
