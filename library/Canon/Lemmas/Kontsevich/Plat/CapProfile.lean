/-
The profile of the caps and cups of a plat: a smooth odd function that is the identity near zero
and the sign away from zero.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The cap profile

A cap of a plat joins two vertical strands over their midpoint.  At the distance `v ^ 2` below
the tip of the cap the two strands are at the midpoint `∓ capShape v` times half the difference
of the two feet, where `capShape` is a smooth odd function with `capShape v = v` for
`v ^ 2 ≤ 1 / 2` and `capShape v = 1` for `1 ≤ v`, positive for positive `v`.  So the cap is
curved only within the distance `1` below its tip, and `v ↦ ±capShape v` is a smooth chart of the
cap at its tip.  As a function of the distance `s` below the tip the profile is
`capProfile s = capShape (√s)`.

## Main definitions

* `Kontsevich.Plat.capDenom`, `Kontsevich.Plat.capShape`, `Kontsevich.Plat.capProfile`.
-/

open scoped ContDiff

noncomputable section

namespace Kontsevich

namespace Plat

/-- The square of the denominator of the cap profile: `1` for `s ≤ 1 / 2`, `s` for `1 ≤ s`, and a
mean of `1` and `s` in between. -/
def capDenom (s : ℝ) : ℝ :=
  1 - Real.smoothTransition (2 * s - 1) + s * Real.smoothTransition (2 * s - 1)

/-- The shape of a cap at its tip: `capShape v = v / √(capDenom (v ^ 2))`, a smooth odd function
equal to `v` for `v ^ 2 ≤ 1 / 2` and to the sign of `v` for `1 ≤ v ^ 2`. -/
def capShape (v : ℝ) : ℝ := v / Real.sqrt (capDenom (v ^ 2))

/-- The profile of a cap as a function of the distance `s` below its tip: `capShape (√s)`. -/
def capProfile (s : ℝ) : ℝ := capShape (Real.sqrt s)

/-- The denominator is `1` up to `1 / 2`. -/
theorem capDenom_of_le {s : ℝ} (hs : s ≤ 1 / 2) : capDenom s = 1 := by
  unfold capDenom
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The denominator is `s` from `1` on. -/
theorem capDenom_of_ge {s : ℝ} (hs : 1 ≤ s) : capDenom s = s := by
  unfold capDenom
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The denominator is at least `1 / 2`. -/
theorem half_le_capDenom (s : ℝ) : 1 / 2 ≤ capDenom s := by
  rcases le_or_gt s (1 / 2) with hs | hs
  · rw [capDenom_of_le hs]
    norm_num
  · have h0 := Real.smoothTransition.nonneg (2 * s - 1)
    have h1 := Real.smoothTransition.le_one (2 * s - 1)
    unfold capDenom
    rcases le_or_gt 1 s with h | h
    · nlinarith
    · nlinarith

/-- The denominator is positive. -/
theorem capDenom_pos (s : ℝ) : 0 < capDenom s :=
  lt_of_lt_of_le (by norm_num) (half_le_capDenom s)

/-- Between `0` and `1` the denominator is at least its argument. -/
theorem le_capDenom {s : ℝ} (hs : s ≤ 1) : s ≤ capDenom s := by
  have h0 := Real.smoothTransition.nonneg (2 * s - 1)
  have h1 := Real.smoothTransition.le_one (2 * s - 1)
  unfold capDenom
  nlinarith

/-- The denominator is smooth. -/
theorem contDiff_capDenom : ContDiff ℝ ∞ capDenom := by
  have h : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition (2 * s - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact (contDiff_const.sub h).add (contDiff_id.mul h)

/-- The cap shape is smooth. -/
theorem contDiff_capShape : ContDiff ℝ ∞ capShape := by
  have h1 : ContDiff ℝ ∞ fun v : ℝ => capDenom (v ^ 2) :=
    contDiff_capDenom.comp (contDiff_id.pow 2)
  have h2 : ContDiff ℝ ∞ fun v : ℝ => Real.sqrt (capDenom (v ^ 2)) :=
    h1.sqrt fun v => (capDenom_pos _).ne'
  exact contDiff_id.div h2 fun v => (Real.sqrt_pos.2 (capDenom_pos _)).ne'

/-- The cap shape is odd. -/
theorem capShape_neg (v : ℝ) : capShape (-v) = -capShape v := by
  unfold capShape
  rw [neg_sq, neg_div]

/-- The cap shape vanishes at zero. -/
@[simp]
theorem capShape_zero : capShape 0 = 0 := by
  unfold capShape
  rw [zero_div]

/-- Near zero the cap shape is the identity. -/
theorem capShape_of_sq_le {v : ℝ} (hv : v ^ 2 ≤ 1 / 2) : capShape v = v := by
  unfold capShape
  rw [capDenom_of_le hv, Real.sqrt_one, div_one]

/-- From `1` on the cap shape is `1`. -/
theorem capShape_of_one_le {v : ℝ} (hv : 1 ≤ v) : capShape v = 1 := by
  unfold capShape
  have h : (1 : ℝ) ≤ v ^ 2 := by nlinarith
  rw [capDenom_of_ge h, Real.sqrt_sq (by linarith), div_self (by linarith)]

/-- The cap shape is positive at positive arguments. -/
theorem capShape_pos {v : ℝ} (hv : 0 < v) : 0 < capShape v :=
  div_pos hv (Real.sqrt_pos.2 (capDenom_pos _))

/-- The cap shape is at most `1` at non-negative arguments. -/
theorem capShape_le_one {v : ℝ} (hv : 0 ≤ v) : capShape v ≤ 1 := by
  rcases le_or_gt 1 v with h | h
  · exact (capShape_of_one_le h).le
  · unfold capShape
    rw [div_le_one (Real.sqrt_pos.2 (capDenom_pos _))]
    refine Real.le_sqrt_of_sq_le (le_capDenom ?_)
    nlinarith

/-- The derivative of the cap shape at zero is `1`. -/
theorem deriv_capShape_zero : deriv capShape 0 = 1 := by
  have h : capShape =ᶠ[nhds 0] id := by
    have h0 : ∀ᶠ v : ℝ in nhds 0, v ^ 2 < 1 / 2 := by
      have hc : ContinuousAt (fun v : ℝ => v ^ 2) 0 := (continuous_pow 2).continuousAt
      exact hc.eventually_lt continuousAt_const (by norm_num)
    filter_upwards [h0] with v hv
    exact capShape_of_sq_le hv.le
  rw [h.deriv_eq]
  exact deriv_id 0

/-- The profile vanishes at the tip. -/
@[simp]
theorem capProfile_zero : capProfile 0 = 0 := by
  unfold capProfile
  rw [Real.sqrt_zero, capShape_zero]

/-- At the distance `v ^ 2` below the tip the profile is the cap shape at `v`, for `0 ≤ v`. -/
theorem capProfile_sq {v : ℝ} (hv : 0 ≤ v) : capProfile (v ^ 2) = capShape v := by
  unfold capProfile
  rw [Real.sqrt_sq hv]

/-- From the distance `1` on the profile is `1`: the strands are vertical. -/
theorem capProfile_of_one_le {s : ℝ} (hs : 1 ≤ s) : capProfile s = 1 :=
  capShape_of_one_le (Real.one_le_sqrt.2 hs)

/-- The profile is positive below the tip. -/
theorem capProfile_pos {s : ℝ} (hs : 0 < s) : 0 < capProfile s :=
  capShape_pos (Real.sqrt_pos.2 hs)

/-- The profile is non-negative. -/
theorem capProfile_nonneg (s : ℝ) : 0 ≤ capProfile s := by
  rcases le_or_gt s 0 with hs | hs
  · unfold capProfile
    rw [Real.sqrt_eq_zero_of_nonpos hs, capShape_zero]
  · exact (capProfile_pos hs).le

/-- The profile is at most `1`. -/
theorem capProfile_le_one (s : ℝ) : capProfile s ≤ 1 :=
  capShape_le_one (Real.sqrt_nonneg s)

/-- The profile is smooth below the tip. -/
theorem contDiffOn_capProfile : ContDiffOn ℝ ∞ capProfile (Set.Ioi 0) := by
  have h : ContDiffOn ℝ ∞ Real.sqrt (Set.Ioi 0) := fun s hs =>
    (Real.contDiffAt_sqrt (ne_of_gt hs)).contDiffWithinAt
  exact contDiff_capShape.comp_contDiffOn h

end Plat

end Kontsevich

end
