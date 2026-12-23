/-
Dual frames in dimension three.
-/
import Canon.Published3.Cluster.DualFrame
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Dual frames in dimension three

In dimension three a decorated flag is given by the first vector of a frame of determinant one and
the vector product of the first two.

## Main statement

* `Published3.dualFrame_three`: the dual frame exchanges the two.
-/

namespace Published3

open Matrix
open scoped MatrixGroups

variable {K : Type*} [Field K]

/-- The first vector of the dual of a frame of determinant one is the vector product of the first
two vectors of the frame, and the other way round. -/
theorem dualFrame_three {g : GL (Fin 3) K} (hg : (g : Matrix (Fin 3) (Fin 3) K).det = 1) :
    (dualFrame g).valᵀ 0 = crossProduct (g.valᵀ 0) (g.valᵀ 1) ∧
      crossProduct ((dualFrame g).valᵀ 0) ((dualFrame g).valᵀ 1) = g.valᵀ 0 := by
  have hinv : (g⁻¹).val = (g : Matrix (Fin 3) (Fin 3) K).adjugate := by
    rw [coe_units_inv, Matrix.inv_def, hg]
    simp
  have hD (j : Fin 3) : (dualFrame g).valᵀ j = fun i => (-1) ^ (j : ℕ) * g.val.adjugate j.rev i := by
    rw [← hinv]; rfl
  rw [hD, hD]
  rw [det_fin_three] at hg
  have r0 : Fin.rev (0 : Fin 3) = 2 := rfl
  have r1 : Fin.rev (1 : Fin 3) = 1 := rfl
  constructor
  · ext i; fin_cases i <;> simp [cross_apply, adjugate_fin_three, r0] <;> ring
  · ext i; fin_cases i
    · simp [cross_apply, adjugate_fin_three, r0, r1]
      linear_combination (g.val 0 0) * hg
    · simp [cross_apply, adjugate_fin_three, r0, r1]
      linear_combination (g.val 1 0) * hg
    · simp [cross_apply, adjugate_fin_three, r0, r1]
      linear_combination (g.val 2 0) * hg

end Published3
