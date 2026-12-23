/-
A disc with two holes and a standard system of two loops on it.
-/
import Canon.Lemmas.GoldmanTuraev.Geometry.StandardSystem
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# A disc with two holes

The disc of radius `2` about `1/2` without the discs of radius `1/4` about `0` and `1`.  Like
every planar surface it has a standard system, and the two loops of one do not commute, since
their classes form a free basis of the fundamental group.

## Main results

* `GoldmanTuraev.TwoHoles.exists_isStandardSystem`: a standard system, whose two loops do not
  commute.
-/

noncomputable section

namespace GoldmanTuraev.TwoHoles

open PlanarSurface

/-- The disc of radius `2` about `(1/2, 0)` without the discs of radius `1/4` about `(0, 0)` and
`(1, 0)`, based at its lowest point. -/
def twoHoles : PlanarSurface 2 where
  centre := !₂[1 / 2, 0]
  radius := 2
  holeCentre := ![!₂[0, 0], !₂[1, 0]]
  holeRadius _ := 1 / 4
  baseAngle := -(Real.pi / 2)
  radius_pos := two_pos
  holeRadius_pos _ := by norm_num
  subset_ball i := by
    refine Metric.closedBall_subset_ball' ?_
    fin_cases i <;>
      norm_num [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs, Real.dist_eq,
        show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]]
  disjoint i j h := by
    refine Metric.closedBall_disjoint_closedBall ?_
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl h
      | norm_num [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs, Real.dist_eq]

/-- **A standard system of two loops**, which do not commute. -/
theorem exists_isStandardSystem :
    ∃ γ : Fin 2 → twoHoles.Pi, twoHoles.IsStandardSystem γ ∧
      γ 1 * γ 0 ≠ twoHoles.outerLoop := by
  obtain ⟨γ, h⟩ := twoHoles.exists_isStandardSystem
  have h01 : γ 0 * γ 1 = twoHoles.outerLoop := by simpa using h.2.2
  refine ⟨γ, h, fun h10 => ?_⟩
  have := h.1.1 (a₁ := FreeGroup.of 0 * FreeGroup.of 1) (a₂ := FreeGroup.of 1 * FreeGroup.of 0)
    (by simp [h01, h10])
  exact absurd this (by decide)

end GoldmanTuraev.TwoHoles

end
