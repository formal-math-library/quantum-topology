/-
Increasing lifts of the projective maps of the circle.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Turns of the circle

For `a² + b² < c²`, `0 < c`, the map `s ↦ s + 2 arctan (I / R)` with `R = c + a cos s + b sin s`
and `I = d + b cos s - a sin s` is an increasing lift of a projective map of the circle.  It
commutes with the period, is onto, and `1 + cos` of its value is `2 D² / (R² + I²)` for a linear
function `D` of the half angle.

## Main definitions

* `FurtherTheory.Rho.turn`: the lift.

## Main results

* `FurtherTheory.Rho.strictMono_turn`, `FurtherTheory.Rho.turn_surjective`: it is a bijection.
* `FurtherTheory.Rho.one_add_cos_turn`: its cosine.
-/

open Real Set
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Rho

variable {a b c d : ℝ}

/-- The real part `c + a cos s + b sin s` of the correction of a turn. -/
def turnRe (a b c s : ℝ) : ℝ := c + a * cos s + b * sin s

/-- The imaginary part `d + b cos s - a sin s` of the correction of a turn. -/
def turnIm (a b d s : ℝ) : ℝ := d + b * cos s - a * sin s

/-- The lift `s + 2 arctan (I / R)` of a projective map of the circle. -/
def turn (a b c d s : ℝ) : ℝ := s + 2 * arctan (turnIm a b d s / turnRe a b c s)

/-- The real part of the correction is positive. -/
theorem turnRe_pos (hc : 0 < c) (h : a ^ 2 + b ^ 2 < c ^ 2) (s : ℝ) : 0 < turnRe a b c s := by
  have hk : (a * cos s + b * sin s) ^ 2 ≤ a ^ 2 + b ^ 2 := by
    nlinarith [sq_nonneg (a * sin s - b * cos s), sin_sq_add_cos_sq s]
  unfold turnRe
  nlinarith

/-- The turn commutes with the period. -/
theorem turn_add_two_pi (a b c d s : ℝ) : turn a b c d (s + 2 * π) = turn a b c d s + 2 * π := by
  simp only [turn, turnRe, turnIm, cos_add_two_pi, sin_add_two_pi]
  ring

/-- The turn commutes with all periods. -/
theorem turn_add_int (a b c d s : ℝ) (m : ℤ) :
    turn a b c d (s + m * (2 * π)) = turn a b c d s + m * (2 * π) := by
  simp only [turn, turnRe, turnIm, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  ring

/-- The turn moves no point by more than `π`. -/
theorem abs_turn_sub_le (a b c d s : ℝ) : |turn a b c d s - s| ≤ π := by
  have h1 := arctan_lt_pi_div_two (turnIm a b d s / turnRe a b c s)
  have h2 := neg_pi_div_two_lt_arctan (turnIm a b d s / turnRe a b c s)
  rw [turn, abs_le]
  constructor <;> linarith

/-- The derivative of the turn. -/
theorem hasDerivAt_turn (hc : 0 < c) (h : a ^ 2 + b ^ 2 < c ^ 2) (s : ℝ) :
    HasDerivAt (turn a b c d) ((c ^ 2 + d ^ 2 - a ^ 2 - b ^ 2) /
      (turnRe a b c s ^ 2 + turnIm a b d s ^ 2)) s := by
  have hR := (turnRe_pos hc h s).ne'
  have hre : HasDerivAt (turnRe a b c) (-(a * sin s) + b * cos s) s := by
    have := (((hasDerivAt_cos s).const_mul a).const_add c).add ((hasDerivAt_sin s).const_mul b)
    rw [mul_neg] at this
    exact this
  have him : HasDerivAt (turnIm a b d) (-(b * sin s) - a * cos s) s := by
    have := (((hasDerivAt_cos s).const_mul b).const_add d).sub ((hasDerivAt_sin s).const_mul a)
    rw [mul_neg] at this
    exact this
  refine ((hasDerivAt_id s).add ((him.div hre hR).arctan.const_mul 2)).congr_deriv ?_
  have he : turnRe a b c s ^ 2 + turnIm a b d s ^ 2 ≠ 0 :=
    (by positivity : (0 : ℝ) < turnRe a b c s ^ 2 + turnIm a b d s ^ 2).ne'
  simp only [Pi.div_apply]
  field_simp
  simp only [turnRe, turnIm]
  linear_combination (-(a ^ 2 + b ^ 2)) * sin_sq_add_cos_sq s

/-- **The turn increases.** -/
theorem turn_deriv_pos (hc : 0 < c) (h : a ^ 2 + b ^ 2 < c ^ 2) (s : ℝ) :
    0 < (c ^ 2 + d ^ 2 - a ^ 2 - b ^ 2) / (turnRe a b c s ^ 2 + turnIm a b d s ^ 2) := by
  have := turnRe_pos hc h s
  exact div_pos (by nlinarith) (by positivity)

/-- The turn is strictly increasing. -/
theorem strictMono_turn (hc : 0 < c) (h : a ^ 2 + b ^ 2 < c ^ 2) :
    StrictMono (turn a b c d) :=
  strictMono_of_deriv_pos fun s => by
    rw [(hasDerivAt_turn hc h s).deriv]
    exact turn_deriv_pos hc h s

/-- **The turn is onto.** -/
theorem turn_surjective (hc : 0 < c) (h : a ^ 2 + b ^ 2 < c ^ 2) :
    Function.Surjective (turn a b c d) := fun u => by
  have hcont : Continuous (turn a b c d) :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_turn hc h s).continuousAt
  have h1 := abs_le.1 (abs_turn_sub_le a b c d (u - π))
  have h2 := abs_le.1 (abs_turn_sub_le a b c d (u + π))
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (by linarith [pi_pos] : u - π ≤ u + π)
    hcont.continuousOn ⟨(by linarith : turn a b c d (u - π) ≤ u), (by linarith)⟩
  exact ⟨s, hs⟩

/-- **The cosine of the turn**, in the half angle. -/
theorem one_add_cos_turn (hc : 0 < c) (h : a ^ 2 + b ^ 2 < c ^ 2) (s : ℝ) :
    (1 + cos (turn a b c d s)) * (turnRe a b c s ^ 2 + turnIm a b d s ^ 2) =
      2 * ((c + a) * cos (s / 2) + (b - d) * sin (s / 2)) ^ 2 := by
  set R := turnRe a b c s with hRdef
  set I := turnIm a b d s with hIdef
  set θ := arctan (I / R)
  have hR : 0 < R := turnRe_pos hc h s
  have hsin : sin θ * R = cos θ * I := by
    have h1 : sin θ / cos θ = I / R := by rw [← tan_eq_sin_div_cos]; exact tan_arctan _
    rw [div_eq_div_iff (cos_arctan_pos _).ne' hR.ne'] at h1
    linarith
  have hlin : cos (s / 2) * R - sin (s / 2) * I =
      (c + a) * cos (s / 2) + (b - d) * sin (s / 2) := by
    have hC : cos s = cos (s / 2) ^ 2 - sin (s / 2) ^ 2 := by
      rw [← cos_two_mul', mul_div_cancel₀ s two_ne_zero]
    have hS : sin s = 2 * sin (s / 2) * cos (s / 2) := by
      rw [← sin_two_mul, mul_div_cancel₀ s two_ne_zero]
    rw [hRdef, hIdef, turnRe, turnIm, hC, hS]
    linear_combination (a * cos (s / 2) + b * sin (s / 2)) * sin_sq_add_cos_sq (s / 2)
  have hcos : cos θ ^ 2 * (R ^ 2 + I ^ 2) = R ^ 2 := by
    linear_combination R ^ 2 * sin_sq_add_cos_sq θ - (sin θ * R + cos θ * I) * hsin
  have hturn : cos (turn a b c d s / 2) * R =
      cos θ * ((c + a) * cos (s / 2) + (b - d) * sin (s / 2)) := by
    rw [show turn a b c d s / 2 = s / 2 + θ by rw [turn]; ring, cos_add, ← hlin]
    linear_combination (-sin (s / 2)) * hsin
  have h2 : 1 + cos (turn a b c d s) = 2 * cos (turn a b c d s / 2) ^ 2 := by
    rw [cos_sq, mul_div_cancel₀ _ two_ne_zero]
    ring
  rw [h2]
  have hR2 : R ^ 2 ≠ 0 := (pow_pos hR 2).ne'
  refine mul_left_cancel₀ hR2 ?_
  linear_combination (2 * (R ^ 2 + I ^ 2) *
      (cos (turn a b c d s / 2) * R + cos θ * ((c + a) * cos (s / 2) + (b - d) * sin (s / 2)))) *
    hturn + (2 * ((c + a) * cos (s / 2) + (b - d) * sin (s / 2)) ^ 2) * hcos

end FurtherTheory.Rho

end
