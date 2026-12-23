/-
A smooth closed curve in the plane made of two vertical segments joined by two arches.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The stadium curve

The curve `α ↦ (stadiumX α, stadiumY α)` is a smooth `2π`-periodic simple closed curve in the plane
with nowhere vanishing velocity.  It runs up the segment `{0} × [1, 2]`, crosses to the line
`x = 1` by an arch lying in `(0, 1) × (2, 5/2)`, runs down the segment `{1} × [1, 2]` and crosses
back to the line `x = 0` by an arch lying in `(0, 1) × (0, 1)`.  It coincides with the two
vertical lines on whole intervals of the parameter, which is what makes it useful for writing
down smooth band sums of knots: composing it with a chart of a band gives a knot that follows the
two knots exactly outside the band.

## Main results

* `Kirby.stadiumX_eq_zero_iff`, `Kirby.stadiumX_eq_one_iff`: where the curve lies on the two lines.
* `Kirby.stadium_deriv_ne_zero`: the velocity vanishes nowhere.
* `Kirby.stadium_injective`: the curve is injective modulo `2π`.
* `Kirby.stadiumStep`: the progress of the curve along its upper arches, a smooth function that
  grows by `1` over each period and is constant while the curve runs along its lower half.
-/

open Real
open scoped ContDiff

namespace Kirby

/-- The first coordinate of the stadium curve: it is `0` where `1 ≤ √2 cos α`, it is `1` where
`√2 cos α ≤ -1`, and it lies strictly between `0` and `1` elsewhere. -/
noncomputable def stadiumX (α : ℝ) : ℝ := smoothTransition ((1 - √2 * cos α) / 2)

/-- The second coordinate of the stadium curve. -/
noncomputable def stadiumY (α : ℝ) : ℝ := 3 / 2 + sin α / √2

theorem sqrt_two_sq : √2 * √2 = 2 := mul_self_sqrt (by norm_num)

theorem sqrt_two_pos : 0 < √2 := sqrt_pos.2 (by norm_num)

theorem one_lt_sqrt_two : 1 < √2 := by
  have h := sqrt_two_sq
  have h0 := sqrt_two_pos
  nlinarith

theorem div_sqrt_two (x : ℝ) : x / √2 = √2 * x / 2 := by
  rw [div_eq_div_iff sqrt_two_pos.ne' (by norm_num)]
  linear_combination (-x) * sqrt_two_sq

/-- The first coordinate of the stadium curve is smooth. -/
theorem contDiff_stadiumX : ContDiff ℝ ∞ stadiumX := by
  unfold stadiumX
  exact smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_const.mul contDiff_cos)).div_const 2)

/-- The second coordinate of the stadium curve is smooth. -/
theorem contDiff_stadiumY : ContDiff ℝ ∞ stadiumY := by
  unfold stadiumY
  exact contDiff_const.add (contDiff_sin.div_const _)

theorem stadiumX_add_two_pi (α : ℝ) : stadiumX (α + 2 * π) = stadiumX α := by
  simp [stadiumX]

theorem stadiumY_add_two_pi (α : ℝ) : stadiumY (α + 2 * π) = stadiumY α := by
  simp [stadiumY]

theorem stadiumX_nonneg (α : ℝ) : 0 ≤ stadiumX α := smoothTransition.nonneg _

theorem stadiumX_le_one (α : ℝ) : stadiumX α ≤ 1 := smoothTransition.le_one _

/-- The stadium curve lies on the line `x = 0` exactly where `1 ≤ √2 cos α`. -/
theorem stadiumX_eq_zero_iff {α : ℝ} : stadiumX α = 0 ↔ 1 ≤ √2 * cos α := by
  unfold stadiumX
  rw [smoothTransition.zero_iff_nonpos]
  constructor <;> intro h <;> linarith

/-- The stadium curve lies on the line `x = 1` exactly where `√2 cos α ≤ -1`. -/
theorem stadiumX_eq_one_iff {α : ℝ} : stadiumX α = 1 ↔ √2 * cos α ≤ -1 := by
  unfold stadiumX
  rw [smoothTransition.eq_one_iff_one_le]
  constructor <;> intro h <;> linarith

/-- Off the two lines the first coordinate of the stadium curve is positive. -/
theorem stadiumX_pos {α : ℝ} (h : √2 * cos α < 1) : 0 < stadiumX α :=
  lt_of_le_of_ne (stadiumX_nonneg α) fun h0 => absurd (stadiumX_eq_zero_iff.1 h0.symm) (not_le.2 h)

/-- Off the two lines the first coordinate of the stadium curve is less than one. -/
theorem stadiumX_lt_one {α : ℝ} (h : -1 < √2 * cos α) : stadiumX α < 1 :=
  lt_of_le_of_ne (stadiumX_le_one α) fun h0 => absurd (stadiumX_eq_one_iff.1 h0) (not_le.2 h)

/-- Where `√2 |cos α| ≥ 1`, the sine satisfies `√2 |sin α| ≤ 1`. -/
theorem abs_sqrt_two_mul_sin_le {α : ℝ} (h : 1 ≤ (√2 * cos α) ^ 2) :
    -1 ≤ √2 * sin α ∧ √2 * sin α ≤ 1 := by
  have h1 := sin_sq_add_cos_sq α
  have h2 := sqrt_two_sq
  have h3 : (√2 * sin α) ^ 2 ≤ 1 := by nlinarith
  constructor <;> nlinarith

/-- On the two vertical segments the second coordinate of the stadium curve lies in `[1, 2]`. -/
theorem stadiumY_mem_Icc {α : ℝ} (h : 1 ≤ (√2 * cos α) ^ 2) : stadiumY α ∈ Set.Icc (1 : ℝ) 2 := by
  obtain ⟨h1, h2⟩ := abs_sqrt_two_mul_sin_le h
  unfold stadiumY
  rw [div_sqrt_two]
  constructor <;> linarith

/-- On the closed upper arch the second coordinate of the stadium curve lies in `[2, 5/2)`. -/
theorem stadiumY_upper {α : ℝ} (h : (√2 * cos α) ^ 2 ≤ 1) (hs : 0 < sin α) :
    2 ≤ stadiumY α ∧ stadiumY α < 5 / 2 := by
  have h1 := sin_sq_add_cos_sq α
  have h2 := sqrt_two_sq
  have h0 := sqrt_two_pos
  have h3 : 1 ≤ (√2 * sin α) ^ 2 := by nlinarith
  have h4 : 1 ≤ √2 * sin α := by
    have : 0 < √2 * sin α := mul_pos h0 hs
    nlinarith
  have h6 : √2 * sin α < 2 := by
    have := sin_le_one α
    have := one_lt_sqrt_two
    nlinarith
  unfold stadiumY
  rw [div_sqrt_two]
  constructor <;> linarith

/-- On the closed lower arch the second coordinate of the stadium curve lies in `(1/2, 1]`. -/
theorem stadiumY_lower {α : ℝ} (h : (√2 * cos α) ^ 2 ≤ 1) (hs : sin α < 0) :
    1 / 2 < stadiumY α ∧ stadiumY α ≤ 1 := by
  have h1 := sin_sq_add_cos_sq α
  have h2 := sqrt_two_sq
  have h0 := sqrt_two_pos
  have h3 : 1 ≤ (√2 * sin α) ^ 2 := by nlinarith
  have h4 : √2 * sin α ≤ -1 := by
    have : √2 * sin α < 0 := mul_neg_of_pos_of_neg h0 hs
    nlinarith
  have h6 : -2 < √2 * sin α := by
    have := neg_one_le_sin α
    have := one_lt_sqrt_two
    nlinarith
  unfold stadiumY
  rw [div_sqrt_two]
  constructor <;> linarith

/-- On the closed arches the sine of the parameter does not vanish. -/
theorem sin_ne_zero_of_arch {α : ℝ} (h : (√2 * cos α) ^ 2 ≤ 1) : sin α ≠ 0 := by
  intro h0
  have h1 := sin_sq_add_cos_sq α
  have h2 := sqrt_two_sq
  rw [h0] at h1
  nlinarith

/-- Every height in `[1, 2]` is reached on the segment of the stadium curve on the line `x = 0`. -/
theorem exists_stadium_left {y : ℝ} (hy : y ∈ Set.Icc (1 : ℝ) 2) :
    ∃ α, 1 ≤ √2 * cos α ∧ stadiumY α = y := by
  have h2 := sqrt_two_sq
  have h0 := sqrt_two_pos
  have hlt := one_lt_sqrt_two
  set u : ℝ := √2 * (y - 3 / 2) with hu
  have hu1 : -1 ≤ u := by rw [hu]; nlinarith [hy.1, hy.2]
  have hu2 : u ≤ 1 := by rw [hu]; nlinarith [hy.1, hy.2]
  refine ⟨arcsin u, ?_, ?_⟩
  · rw [cos_arcsin]
    have h3 : √2 * u = 2 * (y - 3 / 2) := by rw [hu]; nlinarith
    have h4 : 2 * u ^ 2 ≤ 1 := by
      have : (√2 * u) ^ 2 ≤ 1 := by rw [h3]; nlinarith [hy.1, hy.2]
      nlinarith
    have h5 : (1 : ℝ) / 2 ≤ 1 - u ^ 2 := by linarith
    have h6 : √(1 / 2) ≤ √(1 - u ^ 2) := sqrt_le_sqrt h5
    have h7 : √2 * √(1 / 2) = 1 := by
      rw [← sqrt_mul (by norm_num)]
      norm_num
    nlinarith
  · unfold stadiumY
    rw [sin_arcsin hu1 hu2, div_sqrt_two, hu]
    linear_combination (y - 3 / 2) / 2 * sqrt_two_sq

/-- Every height in `[1, 2]` is reached on the segment of the stadium curve on the line `x = 1`. -/
theorem exists_stadium_right {y : ℝ} (hy : y ∈ Set.Icc (1 : ℝ) 2) :
    ∃ α, √2 * cos α ≤ -1 ∧ stadiumY α = y := by
  obtain ⟨α, h1, h2⟩ := exists_stadium_left hy
  refine ⟨π - α, ?_, ?_⟩
  · rw [cos_pi_sub]
    linarith
  · unfold stadiumY at h2 ⊢
    rw [sin_pi_sub]
    exact h2

/-- The second coordinate of the stadium curve has derivative `cos α / √2`. -/
theorem hasDerivAt_stadiumY (α : ℝ) : HasDerivAt stadiumY (cos α / √2) α := by
  unfold stadiumY
  simpa using ((hasDerivAt_sin α).div_const (√2)).const_add (3 / 2)

/-- At the top of the two arches the first coordinate of the stadium curve has derivative
`√2 sin α`. -/
theorem hasDerivAt_stadiumX {α : ℝ} (h : cos α = 0) : HasDerivAt stadiumX (√2 * sin α) α := by
  have h1 : HasDerivAt (fun α : ℝ => (1 - √2 * cos α) / 2) (√2 * sin α / 2) α := by
    have := (((hasDerivAt_cos α).const_mul (√2)).const_sub 1).div_const 2
    exact this.congr_deriv (by ring)
  have h2 : HasDerivAt smoothTransition 2 ((1 - √2 * cos α) / 2) := by
    rw [h]
    simpa using Real.smoothTransition_hasDerivAt_half
  have h3 : HasDerivAt stadiumX (2 * (√2 * sin α / 2)) α := h2.comp α h1
  exact h3.congr_deriv (by ring)

/-- The velocity of the stadium curve vanishes nowhere. -/
theorem stadium_deriv_ne_zero (α : ℝ) : deriv stadiumX α ≠ 0 ∨ deriv stadiumY α ≠ 0 := by
  by_cases h : cos α = 0
  · left
    rw [(hasDerivAt_stadiumX h).deriv]
    have h1 := sin_sq_add_cos_sq α
    rw [h] at h1
    have h2 : sin α ≠ 0 := by
      intro h0
      rw [h0] at h1
      norm_num at h1
    exact mul_ne_zero sqrt_two_pos.ne' h2
  · right
    rw [(hasDerivAt_stadiumY α).deriv]
    exact div_ne_zero h sqrt_two_pos.ne'

/-- The stadium curve is injective modulo `2π`. -/
theorem stadium_injective {α β : ℝ} (hx : stadiumX α = stadiumX β) (hy : stadiumY α = stadiumY β) :
    ∃ k : ℤ, α - β = k * (2 * π) := by
  have h0 := sqrt_two_pos
  have hsin : sin α = sin β := by
    unfold stadiumY at hy
    have h1 : sin α / √2 = sin β / √2 := by linarith
    field_simp at h1
    exact h1
  have hcos : cos α = cos β := by
    by_contra hne
    have h1 := sin_sq_add_cos_sq α
    have h2 := sin_sq_add_cos_sq β
    rw [hsin] at h1
    have h3 : cos β = -cos α := by
      have h4 : (cos α - cos β) * (cos α + cos β) = 0 := by nlinarith
      rcases mul_eq_zero.1 h4 with h5 | h5
      · exact absurd (by linarith) hne
      · linarith
    have h6 : cos α ≠ 0 := by
      intro h7
      apply hne
      rw [h3, h7]
      simp
    unfold stadiumX at hx
    rw [h3] at hx
    rcases lt_or_gt_of_ne h6 with h7 | h7
    · have ha : 1 / 2 < (1 - √2 * cos α) / 2 := by nlinarith
      have hb : (1 - √2 * -cos α) / 2 < 1 / 2 := by nlinarith
      have := Real.half_lt_smoothTransition ha
      have := Real.smoothTransition_lt_half hb
      linarith
    · have ha : (1 - √2 * cos α) / 2 < 1 / 2 := by nlinarith
      have hb : 1 / 2 < (1 - √2 * -cos α) / 2 := by nlinarith
      have := Real.smoothTransition_lt_half ha
      have := Real.half_lt_smoothTransition hb
      linarith
  have hang : (α : Real.Angle) = β := Real.Angle.cos_sin_inj (by simpa using hcos) (by simpa using hsin)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  exact ⟨k, by rw [hk]; ring⟩


/-- The derivative of the first coordinate of the stadium curve: the derivative of the smooth
transition function times `√2 sin α / 2`. -/
theorem hasDerivAt_stadiumX' (α : ℝ) :
    HasDerivAt stadiumX (deriv smoothTransition ((1 - √2 * cos α) / 2) * (√2 * sin α / 2)) α := by
  have h1 : HasDerivAt (fun α : ℝ => (1 - √2 * cos α) / 2) (√2 * sin α / 2) α := by
    have := (((hasDerivAt_cos α).const_mul (√2)).const_sub 1).div_const 2
    exact this.congr_deriv (by ring)
  have h2 : HasDerivAt smoothTransition (deriv smoothTransition ((1 - √2 * cos α) / 2))
      ((1 - √2 * cos α) / 2) :=
    ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  exact h2.comp α h1

/-- Where the sine of the parameter is nonnegative the first coordinate of the stadium curve does
not decrease. -/
theorem deriv_stadiumX_nonneg {α : ℝ} (h : 0 ≤ sin α) : 0 ≤ deriv stadiumX α := by
  rw [(hasDerivAt_stadiumX' α).deriv]
  exact mul_nonneg smoothTransition.monotone.deriv_nonneg
    (div_nonneg (mul_nonneg sqrt_two_pos.le h) (by norm_num))

/-- Where the sine of the parameter is nonpositive the first coordinate of the stadium curve does
not increase. -/
theorem deriv_stadiumX_nonpos {α : ℝ} (h : sin α ≤ 0) : deriv stadiumX α ≤ 0 := by
  rw [(hasDerivAt_stadiumX' α).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos smoothTransition.monotone.deriv_nonneg
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos sqrt_two_pos.le h)
      (by norm_num))

/-- The stadium curve lies on the side `x < 1/2` of the line `x = 1/2` where the cosine of the
parameter is positive and on the side `x > 1/2` where it is negative. -/
theorem stadium_mul_cos_pos {α : ℝ} (h : cos α ≠ 0) : 0 < (1 - 2 * stadiumX α) * cos α := by
  have h0 := sqrt_two_pos
  rcases lt_or_gt_of_ne h with hc | hc
  · have ha : 1 / 2 < (1 - √2 * cos α) / 2 := by nlinarith
    have hX : 1 / 2 < stadiumX α := Real.half_lt_smoothTransition ha
    nlinarith
  · have ha : (1 - √2 * cos α) / 2 < 1 / 2 := by nlinarith
    have hX : stadiumX α < 1 / 2 := Real.smoothTransition_lt_half ha
    nlinarith

/-- The second coordinate of the stadium curve lies strictly between `1/2` and `5/2`. -/
theorem stadiumY_mem_Ioo (α : ℝ) : 1 / 2 < stadiumY α ∧ stadiumY α < 5 / 2 := by
  have h1 := neg_one_le_sin α
  have h2 := sin_le_one α
  have h3 := one_lt_sqrt_two
  have h0 := sqrt_two_pos
  have h4 : -1 < sin α / √2 := by rw [lt_div_iff₀ h0]; linarith
  have h5 : sin α / √2 < 1 := by rw [div_lt_iff₀ h0]; linarith
  unfold stadiumY
  constructor <;> linarith

/-! ### The number of turns of the stadium curve -/

/-- The progress of the stadium curve along its upper arches, counted over all periods: the
integer part of `(α + π) / 2π`, plus the first coordinate of the curve where the sine of the
parameter is positive.  It is constant while the curve runs along its lower half and follows the
first coordinate, from one integer to the next, while the curve runs along its upper half. -/
noncomputable def stadiumStep (α : ℝ) : ℝ :=
  ⌊(α + π) / (2 * π)⌋ + if 0 < sin α then stadiumX α else 0

/-- Over a period of the stadium curve the progress along the upper arches grows by `1`. -/
theorem stadiumStep_add_two_pi (α : ℝ) : stadiumStep (α + 2 * π) = stadiumStep α + 1 := by
  unfold stadiumStep
  have h : (α + 2 * π + π) / (2 * π) = (α + π) / (2 * π) + 1 := by
    field_simp
    ring
  rw [h, Int.floor_add_one, sin_add_two_pi, stadiumX_add_two_pi]
  push_cast
  ring

/-- The integer part of `(α + π) / 2π` on the period around `2πn`. -/
theorem floor_add_pi_div (n : ℤ) {α : ℝ} (h1 : 2 * π * n - π ≤ α) (h2 : α < 2 * π * n + π) :
    ⌊(α + π) / (2 * π)⌋ = n := by
  have hpi := pi_pos
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith

/-- Near every parameter the progress along the upper arches is an integer, plus the first
coordinate of the stadium curve if the sine of the parameter is nonnegative; where the sine
vanishes the first coordinate is constant, `0` or `1`, near the parameter. -/
theorem exists_stadiumStep_eventuallyEq (α₀ : ℝ) :
    ∃ n : ℤ, (∀ᶠ α in nhds α₀, stadiumStep α = n + if 0 ≤ sin α₀ then stadiumX α else 0) ∧
      (sin α₀ = 0 → ∃ m : ℤ, ∀ᶠ α in nhds α₀, stadiumX α = m) := by
  have hpi := pi_pos
  have h2 := one_lt_sqrt_two
  set n₀ : ℤ := ⌊(α₀ + π) / (2 * π)⌋ with hn₀
  have hle : 2 * π * n₀ - π ≤ α₀ := by
    have h := Int.floor_le ((α₀ + π) / (2 * π))
    rw [← hn₀, le_div_iff₀ (by positivity)] at h
    linarith
  have hlt : α₀ < 2 * π * n₀ + π := by
    have h := Int.lt_floor_add_one ((α₀ + π) / (2 * π))
    rw [← hn₀, div_lt_iff₀ (by positivity)] at h
    linarith
  have hsin : sin α₀ = sin (α₀ - n₀ * (2 * π)) := (sin_sub_int_mul_two_pi α₀ n₀).symm
  have hcos : cos α₀ = cos (α₀ - n₀ * (2 * π)) := (cos_sub_int_mul_two_pi α₀ n₀).symm
  rcases hle.eq_or_lt with heq | hgt
  · -- the parameter is `2πn₀ - π`: the curve is on the line `x = 1` near it
    have hα : α₀ - n₀ * (2 * π) = -π := by linarith
    have hs0 : sin α₀ = 0 := by rw [hsin, hα, sin_neg, sin_pi, neg_zero]
    have hc0 : cos α₀ = -1 := by rw [hcos, hα, cos_neg, cos_pi]
    have hX : ∀ᶠ α in nhds α₀, stadiumX α = 1 := by
      have hcont : Continuous fun α : ℝ => √2 * cos α := continuous_const.mul continuous_cos
      have h1 : ∀ᶠ α in nhds α₀, √2 * cos α < -1 :=
        hcont.continuousAt.eventually (gt_mem_nhds (by simp only [hc0]; linarith))
      filter_upwards [h1] with α hα
      exact stadiumX_eq_one_iff.2 hα.le
    have hU : ∀ᶠ α in nhds α₀, α ∈ Set.Ioo (2 * π * n₀ - 2 * π) (2 * π * n₀) :=
      Ioo_mem_nhds (by linarith) (by linarith)
    refine ⟨n₀ - 1, ?_, fun _ => ⟨1, by simpa using hX⟩⟩
    filter_upwards [hX, hU] with α hXα hUα
    rw [if_pos hs0.ge, hXα]
    unfold stadiumStep
    rcases lt_or_ge α (2 * π * n₀ - π) with hα1 | hα1
    · have hfl : ⌊(α + π) / (2 * π)⌋ = n₀ - 1 :=
        floor_add_pi_div (n₀ - 1) (by push_cast; linarith [hUα.1]) (by push_cast; linarith)
      have hpos : 0 < sin α := by
        rw [← sin_sub_int_mul_two_pi α (n₀ - 1)]
        exact sin_pos_of_pos_of_lt_pi (by push_cast; linarith [hUα.1]) (by push_cast; linarith)
      rw [hfl, if_pos hpos, hXα]
    · have hfl : ⌊(α + π) / (2 * π)⌋ = n₀ := floor_add_pi_div n₀ hα1 (by linarith [hUα.2])
      have hneg : ¬ 0 < sin α := by
        rw [not_lt, ← sin_sub_int_mul_two_pi α n₀]
        exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hUα.2]) (by linarith)
      rw [hfl, if_neg hneg]
      push_cast
      ring
  · -- the parameter lies inside the period around `2πn₀`
    have hU : ∀ᶠ α in nhds α₀, stadiumStep α = n₀ + if 0 < sin α then stadiumX α else 0 := by
      have h : ∀ᶠ α in nhds α₀, α ∈ Set.Ioo (2 * π * n₀ - π) (2 * π * n₀ + π) :=
        Ioo_mem_nhds hgt hlt
      filter_upwards [h] with α hα
      unfold stadiumStep
      rw [floor_add_pi_div n₀ hα.1.le hα.2]
    rcases lt_trichotomy (sin α₀) 0 with hs | hs | hs
    · refine ⟨n₀, ?_, fun h0 => absurd h0 hs.ne⟩
      have h1 : ∀ᶠ α in nhds α₀, sin α < 0 :=
        continuous_sin.continuousAt.eventually (gt_mem_nhds hs)
      filter_upwards [hU, h1] with α hα hα1
      rw [hα, if_neg (not_lt.2 hα1.le), if_neg (not_le.2 hs)]
    · have hα : α₀ - n₀ * (2 * π) = 0 :=
        (sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 (hsin ▸ hs)
      have hc0 : cos α₀ = 1 := by rw [hcos, hα, cos_zero]
      have hX : ∀ᶠ α in nhds α₀, stadiumX α = 0 := by
        have hcont : Continuous fun α : ℝ => √2 * cos α := continuous_const.mul continuous_cos
        have h1 : ∀ᶠ α in nhds α₀, 1 < √2 * cos α :=
          hcont.continuousAt.eventually (lt_mem_nhds (by simp only [hc0]; linarith))
        filter_upwards [h1] with α hα
        exact stadiumX_eq_zero_iff.2 hα.le
      refine ⟨n₀, ?_, fun _ => ⟨0, by simpa using hX⟩⟩
      filter_upwards [hU, hX] with α hα hXα
      rw [hα, if_pos hs.ge, hXα]
      simp
    · refine ⟨n₀, ?_, fun h0 => absurd h0 hs.ne'⟩
      have h1 : ∀ᶠ α in nhds α₀, 0 < sin α :=
        continuous_sin.continuousAt.eventually (lt_mem_nhds hs)
      filter_upwards [hU, h1] with α hα hα1
      rw [hα, if_pos hα1, if_pos hs.le]

/-- Near a parameter with nonnegative sine the progress along the upper arches is the first
coordinate of the stadium curve plus an integer. -/
theorem exists_stadiumStep_eventuallyEq_of_nonneg {α₀ : ℝ} (h : 0 ≤ sin α₀) :
    ∃ n : ℤ, stadiumStep =ᶠ[nhds α₀] fun α => n + stadiumX α := by
  obtain ⟨n, hn, -⟩ := exists_stadiumStep_eventuallyEq α₀
  refine ⟨n, ?_⟩
  filter_upwards [hn] with α hα
  rw [hα, if_pos h]

/-- Near a parameter with nonpositive sine the progress along the upper arches is a constant
integer. -/
theorem exists_stadiumStep_eventuallyEq_of_nonpos {α₀ : ℝ} (h : sin α₀ ≤ 0) :
    ∃ n : ℤ, stadiumStep =ᶠ[nhds α₀] fun _ => n := by
  obtain ⟨n, hn, hm⟩ := exists_stadiumStep_eventuallyEq α₀
  rcases h.eq_or_lt with h0 | h0
  · obtain ⟨m, hm⟩ := hm h0
    refine ⟨n + m, ?_⟩
    filter_upwards [hn, hm] with α hα hXα
    rw [hα, if_pos h0.ge, hXα]
    push_cast
    ring
  · refine ⟨n, ?_⟩
    filter_upwards [hn] with α hα
    rw [hα, if_neg (not_le.2 h0), add_zero]

/-- The progress of the stadium curve along its upper arches is a smooth function. -/
theorem contDiff_stadiumStep : ContDiff ℝ ∞ stadiumStep := by
  rw [contDiff_iff_contDiffAt]
  intro α₀
  rcases le_total 0 (sin α₀) with h | h
  · obtain ⟨n, hn⟩ := exists_stadiumStep_eventuallyEq_of_nonneg h
    exact (contDiff_const.add contDiff_stadiumX).contDiffAt.congr_of_eventuallyEq hn
  · obtain ⟨n, hn⟩ := exists_stadiumStep_eventuallyEq_of_nonpos h
    exact contDiffAt_const.congr_of_eventuallyEq hn

/-- Where the sine of the parameter is nonnegative the progress along the upper arches has the
derivative of the first coordinate of the stadium curve. -/
theorem hasDerivAt_stadiumStep_of_nonneg {α : ℝ} (h : 0 ≤ sin α) :
    HasDerivAt stadiumStep (deriv stadiumX α) α := by
  obtain ⟨n, hn⟩ := exists_stadiumStep_eventuallyEq_of_nonneg h
  have hX : HasDerivAt stadiumX (deriv stadiumX α) α :=
    (contDiff_stadiumX.differentiable (by simp) α).hasDerivAt
  exact (hX.const_add (n : ℝ)).congr_of_eventuallyEq hn

/-- Where the sine of the parameter is nonpositive the progress along the upper arches has
derivative `0`. -/
theorem hasDerivAt_stadiumStep_of_nonpos {α : ℝ} (h : sin α ≤ 0) :
    HasDerivAt stadiumStep 0 α := by
  obtain ⟨n, hn⟩ := exists_stadiumStep_eventuallyEq_of_nonpos h
  exact (hasDerivAt_const α (n : ℝ)).congr_of_eventuallyEq hn

end Kirby
