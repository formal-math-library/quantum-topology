/-
The flat disc of the four-ball and the cone over its boundary.
-/
import Canon.Lemmas.FurtherNotions.BallLift
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A conical disc in the four-ball

Moving the centre of the ball half way up the third axis carries the flat disc of the first two
coordinates onto the cone over its boundary.

## Main definitions and results

* `FurtherNotions.BallCone.apex`: the apex.
* `FurtherNotions.BallCone.image_lift_flatDisc`: the cone is the image of the flat disc.
-/

open Metric Set

noncomputable section

namespace FurtherNotions.BallCone

/-- The apex of the cone. -/
def apex : EuclideanSpace ℝ (Fin 4) := !₂[0, 0, 1 / 2, 0]

/-- The apex is half way up. -/
theorem norm_apex : ‖apex‖ = 1 / 2 := by
  refine (pow_left_inj₀ (norm_nonneg _) one_half_pos.le two_ne_zero).1 ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp [apex, Fin.sum_univ_four]

/-- The norm of a point of the plane of the flat disc. -/
theorem norm_eq {x : EuclideanSpace ℝ (Fin 4)} (h2 : x 2 = 0) (h3 : x 3 = 0) :
    ‖x‖ = √(x 0 ^ 2 + x 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_four, h2, h3]

/-- The flat disc lies in the ball. -/
theorem flatDisc_subset :
    {x : EuclideanSpace ℝ (Fin 4) | x 2 = 0 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} ⊆ closedBall 0 1 :=
  fun x ⟨h2, h3, h⟩ => mem_closedBall_zero_iff.2 (by
    rw [norm_eq h2 h3]
    exact Real.sqrt_le_one.2 h)

/-- **The cone is the image of the flat disc.** -/
theorem image_lift_flatDisc :
    BallLift.lift apex '' {x | x 2 = 0 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} =
      {x | x 2 = (1 - √(x 0 ^ 2 + x 1 ^ 2)) / 2 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} := by
  have hlift : ∀ x : EuclideanSpace ℝ (Fin 4), x 2 = 0 → x 3 = 0 →
      BallLift.lift apex x = !₂[x 0, x 1, (1 - √(x 0 ^ 2 + x 1 ^ 2)) / 2, 0] := fun x h2 h3 => by
    rw [BallLift.lift, norm_eq h2 h3, apex]
    ext i
    fin_cases i <;> simp [h2, h3, div_eq_mul_inv]
  ext y
  constructor
  · rintro ⟨x, ⟨h2, h3, h⟩, rfl⟩
    rw [hlift x h2 h3]
    simpa using h
  · rintro ⟨h2, h3, h⟩
    refine ⟨!₂[y 0, y 1, 0, 0], ⟨by simp, by simp, by simpa using h⟩, ?_⟩
    rw [hlift _ (by simp) (by simp)]
    ext i
    fin_cases i <;> simp [h2, h3]

/-- The cone lies in the ball. -/
theorem cone_subset :
    {x : EuclideanSpace ℝ (Fin 4) |
      x 2 = (1 - √(x 0 ^ 2 + x 1 ^ 2)) / 2 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} ⊆ closedBall 0 1 := by
  rw [← image_lift_flatDisc]
  rintro _ ⟨x, hx, rfl⟩
  exact BallLift.mapsTo_lift (norm_apex.trans_lt one_half_lt_one) (flatDisc_subset hx)

end FurtherNotions.BallCone

end
