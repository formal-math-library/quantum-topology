/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Discs

/-!
# The disc of the torus under the quarter turns

The square `(0, 1) × (0, 1)` of the torus and its images under the two quarter turns are off the
circle `x₀ = 0`.

## Main results

* `LevelVacua.matrixDiffeo_squareChart_notMem`: the images are off the circle.
-/

open BordismB.SphereTorus Manifold
open scoped Manifold

noncomputable section

namespace LevelVacua

/-- The quarter turns keep the disc off the seam. -/
theorem matrixDiffeo_squareChart_notMem {A : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hA : A = quarterTurn ∨ A = quarterTurn⁻¹) (L : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    FlatTorus.matrixDiffeo A (FlatTorus.proj (squareChart 0 1 L x)) ∉ Set.range seam := by
  obtain ⟨-, h₀, h₁⟩ := squareChart_mem one_pos L x
  generalize squareChart 0 1 L x = z at h₀ h₁
  have h : FlatTorus.latticeMap A.1 z 0 = -z 1 ∨ FlatTorus.latticeMap A.1 z 0 = z 1 := by
    rw [FlatTorus.latticeMap_apply, Fin.sum_univ_two]
    rcases hA with rfl | rfl
    · left
      simp [quarterTurn]
    · right
      simp [(by decide : (quarterTurn⁻¹).1 = !![0, 1; -1, 0])]
  rw [FlatTorus.matrixDiffeo_proj, range_seam]
  intro he
  have he' : Int.fract (FlatTorus.latticeMap A.1 z 0) = 0 :=
    (lift_proj_apply _ _).symm.trans he
  have hf : Int.fract (z 1) = 0 := by
    rcases h with h | h
    · rwa [h, Int.fract_neg_eq_zero] at he'
    · rwa [h] at he'
  rw [Int.fract_eq_self.2 ⟨h₀.le, h₁⟩] at hf
  exact h₀.ne' hf

end LevelVacua

end
