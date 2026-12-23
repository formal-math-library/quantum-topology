/-
The first diameter of the unit ball with a framing that turns about it, for the tests about
local moves on framed tangles.
-/
import Canon.Lemmas.Knot.FramedTangleExamples

/-!
# Turned framings of a diameter

* `Knot.FramedExample.turn`: the angle of a full turn made smoothly between the times `0` and `1`.
* `Knot.FramedExample.turnedAxis φ`: the first diameter of the unit ball, framed at the time `t`
  by the second coordinate vector turned by the angle `φ t` about the diameter.
-/

open Set Metric
open scoped ContDiff

namespace Knot.FramedExample

open Knot.BallCurve

/-- The angle of a full turn made smoothly between the times `0` and `1`. -/
noncomputable def turn (t : ℝ) : ℝ := 2 * Real.pi * Real.smoothTransition t

/-- The angle of the turn is a smooth function of the time. -/
theorem contDiff_turn : ContDiff ℝ ∞ turn :=
  contDiff_const.mul Real.smoothTransition.contDiff

/-- Before the time `0` nothing is turned. -/
theorem turn_of_nonpos {t : ℝ} (h : t ≤ 0) : turn t = 0 := by
  rw [turn, Real.smoothTransition.zero_of_nonpos h, mul_zero]

/-- After the time `1` the turn is full. -/
theorem turn_of_one_le {t : ℝ} (h : 1 ≤ t) : turn t = 2 * Real.pi := by
  rw [turn, Real.smoothTransition.one_of_one_le h, mul_one]

/-- At the time `1 / 2` half of the turn is made. -/
theorem turn_half : turn (1 / 2) = Real.pi := by
  have hp : 0 < expNegInvGlue (1 / 2) := expNegInvGlue.pos_of_pos (by norm_num)
  have h : Real.smoothTransition (1 / 2) = 1 / 2 := by
    rw [Real.smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    field_simp
    ring
  rw [turn, h]
  ring

/-- The first diameter of the unit ball framed at the time `t` by the second coordinate vector
turned by the angle `φ t` about the diameter. -/
noncomputable def turnedAxis (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    FramedBallTangle (0 : EuclideanSpace ℝ (Fin 3)) 1 {chord 0 1 (vec 1 0 0) 0}
      {chord 0 1 (vec 1 0 0) 1} :=
  framedAxis (fun t => Real.cos (φ t)) (fun t => Real.sin (φ t)) (Real.contDiff_cos.comp hφ)
    (Real.contDiff_sin.comp hφ) fun t => by
      by_contra h
      rw [not_or, not_not, not_not] at h
      have := Real.sin_sq_add_cos_sq (φ t)
      rw [h.1, h.2] at this
      norm_num at this

/-- The angle of a full turn made between the times `1 / 4` and `3 / 4` is a smooth function. -/
theorem contDiff_turn_comp : ContDiff ℝ ∞ fun σ : ℝ => turn (2 * σ - 1 / 2) :=
  contDiff_turn.comp (by fun_prop)

end Knot.FramedExample
