/-
The reversal of the coordinates.
-/
import Canon.FockGoncharov.HigherTeichmuller.Positive
import Canon.Lemmas.FockGoncharov.Atlas.GenericApproximation

/-!
# The reversal of the coordinates

The reversal reverses rows on the left and columns on the right; its class is the flag `E⁻`.

## Main statements

* `GarsideBaxter.HigherTeichmuller.mul_revFrame_apply`
* `GarsideBaxter.HigherTeichmuller.minusFlag_eq`
-/

open scoped MatrixGroups
open Matrix FockGoncharov

namespace GarsideBaxter.HigherTeichmuller

variable {K : Type*} [Field K] {m : ℕ}

/-- The reversal of the coordinates, applied on the left. -/
theorem coe_revFrame_mul (A : Matrix (Fin m) (Fin m) K) :
    ((revFrame : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * A = A.submatrix Fin.rev id := by
  ext i j
  simp [revFrame, Matrix.mul_apply]

/-- The reversal of the coordinates, applied on the right. -/
theorem mul_coe_revFrame (A : Matrix (Fin m) (Fin m) K) :
    A * ((revFrame : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = A.submatrix id Fin.rev := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single j.rev (fun k _ hk => ?_) (by simp)]
  · simp [revFrame]
  · simp [revFrame, show j ≠ k.rev from fun e => hk (by rw [e, Fin.rev_rev])]

/-- An entry of a product with the reversal on the left. -/
theorem revFrame_mul_apply (g : GL (Fin m) K) (i j : Fin m) :
    ((revFrame * g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i j = g i.rev j := by
  rw [Units.val_mul, coe_revFrame_mul, submatrix_apply, id]

/-- An entry of a product with the reversal on the right: the first column is the last one of
`g`, and so on. -/
theorem mul_revFrame_apply (g : GL (Fin m) K) (i j : Fin m) :
    ((g * revFrame : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i j = g i j.rev := by
  rw [Units.val_mul, mul_coe_revFrame, submatrix_apply, id]

/-- The reversal of the coordinates is its own inverse. -/
theorem revFrame_inv : (revFrame : GL (Fin m) K)⁻¹ = revFrame :=
  inv_eq_of_mul_eq_one_left revFrame_mul_self

/-- The opposite flag is the flag of the reversal of the coordinates. -/
theorem minusFlag_eq : minusFlag m = ((revFrame : GL (Fin m) ℝ) : RealFlag m) := by
  refine congrArg _ (Units.ext ?_)
  rw [← Matrix.mul_one ((revFrame : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ), coe_revFrame_mul]

end GarsideBaxter.HigherTeichmuller
