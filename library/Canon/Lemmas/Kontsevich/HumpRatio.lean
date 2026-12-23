/-
The cross ratio of the four points of a level of the hump.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Canon.Lemmas.Kontsevich.HumpLevels

/-!
# The cross ratio of a level of the hump

At a height `τ` between `1/2` and `3/4` the hump has four points, of abscissas `A, B, -B, -A`
with `A > B > 0` (`Kontsevich.humpOuter`, `Kontsevich.humpInner`).  Their cross ratio
`U = 4AB / (A + B)²` (`Kontsevich.humpRatio`) increases from `0` at `τ = 1/2` to `1` at
`τ = 3/4`.  The chord forms `(dx - dx') / (x - x')` of the six horizontal chords at this height
are logarithmic derivatives of the differences of the abscissas, and two sums of four of them
are the logarithmic derivatives of `U` and of `1 - U`, up to sign:
`Kontsevich.humpForm_upper_sum` and `Kontsevich.humpForm_lower_sum`.

## Main results

* `Kontsevich.hasDerivAt_humpOuter`, `Kontsevich.hasDerivAt_humpInner`: the abscissas move with
  the slopes `-humpOuterSlope τ` and `humpInnerSlope τ`.
* `Kontsevich.hasDerivAt_humpRatio`, `Kontsevich.humpRatioDeriv_pos`,
  `Kontsevich.continuousOn_humpRatio`, `Kontsevich.humpRatio_half`,
  `Kontsevich.humpRatio_three_quarters`: the cross ratio increases from `0` to `1`.
* `Kontsevich.humpSign_humpPoint`, `Kontsevich.humpSlope_humpPoint`: signs and slopes at the
  four points.
* `Kontsevich.humpForm_upper_sum`, `Kontsevich.humpForm_lower_sum`: the two sums of chord forms.
-/

open Set Real

noncomputable section

namespace Kontsevich

/-! ### The abscissas of the four points and their slopes -/

/-- The abscissa of the outer point on the right at the height `τ`. -/
def humpOuter (τ : ℝ) : ℝ := √(1 - humpSinLow τ ^ 2)

/-- The abscissa of the inner point on the right at the height `τ`. -/
def humpInner (τ : ℝ) : ℝ := √(1 - humpSinHigh τ ^ 2)

/-- The speed at which the outer points move inwards as the height increases. -/
def humpOuterSlope (τ : ℝ) : ℝ := humpSinLow τ / (humpOuter τ * humpDisc τ)

/-- The speed at which the inner points move outwards as the height increases. -/
def humpInnerSlope (τ : ℝ) : ℝ := humpSinHigh τ / (humpInner τ * humpDisc τ)

section Band

variable {τ : ℝ}

/-- The square of the outer abscissa. -/
theorem humpOuter_sq (h1 : 1 / 2 < τ) (h2 : τ < 3 / 4) :
    humpOuter τ ^ 2 = 1 - humpSinLow τ ^ 2 := by
  have hl := humpSinLow_pos h1
  have hl' := humpSinLow_lt_half h2
  exact Real.sq_sqrt (by nlinarith)

/-- The square of the inner abscissa. -/
theorem humpInner_sq (h1 : 1 / 2 < τ) (h2 : τ < 3 / 4) :
    humpInner τ ^ 2 = 1 - humpSinHigh τ ^ 2 := by
  have hh := half_lt_humpSinHigh h2
  have hh' := humpSinHigh_lt_one h1
  exact Real.sq_sqrt (by nlinarith)

/-- The outer abscissa is positive. -/
theorem humpOuter_pos (h1 : 1 / 2 < τ) (h2 : τ < 3 / 4) : 0 < humpOuter τ := by
  have hl := humpSinLow_pos h1
  have hl' := humpSinLow_lt_half h2
  exact Real.sqrt_pos.2 (by nlinarith)

/-- The inner abscissa is positive. -/
theorem humpInner_pos (h1 : 1 / 2 < τ) (h2 : τ < 3 / 4) : 0 < humpInner τ := by
  have hh := half_lt_humpSinHigh h2
  have hh' := humpSinHigh_lt_one h1
  exact Real.sqrt_pos.2 (by nlinarith)

/-- The inner abscissa is smaller than the outer one. -/
theorem humpInner_lt_humpOuter (h1 : 1 / 2 < τ) (h2 : τ < 3 / 4) :
    humpInner τ < humpOuter τ := by
  have hl := humpSinLow_pos h1
  have hlh := humpSinLow_lt_humpSinHigh h2
  have hh' := humpSinHigh_lt_one h1
  exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)

/-- The outer points move inwards with positive speed. -/
theorem humpOuterSlope_pos (h1 : 1 / 2 < τ) (h2 : τ < 3 / 4) : 0 < humpOuterSlope τ :=
  div_pos (humpSinLow_pos h1) (mul_pos (humpOuter_pos h1 h2) (humpDisc_pos h2))

/-- The inner points move outwards with positive speed. -/
theorem humpInnerSlope_pos (h1 : 1 / 2 < τ) (h2 : τ < 3 / 4) : 0 < humpInnerSlope τ :=
  div_pos (by linarith [half_lt_humpSinHigh h2]) (mul_pos (humpInner_pos h1 h2) (humpDisc_pos h2))

/-- The derivative of `√(3 - 4τ)`. -/
theorem hasDerivAt_humpDisc (h2 : τ < 3 / 4) : HasDerivAt humpDisc (-2 / humpDisc τ) τ := by
  have h0 : HasDerivAt (fun τ : ℝ => 3 - 4 * τ) (-4) τ := by
    simpa using ((hasDerivAt_id τ).const_mul 4).const_sub 3
  have hd : √(3 - 4 * τ) ≠ 0 := (humpDisc_pos h2).ne'
  refine (h0.sqrt (by linarith)).congr_deriv ?_
  rw [humpDisc]
  field_simp
  ring

/-- The derivative of the smaller value of `sin s` on the level `τ`. -/
theorem hasDerivAt_humpSinLow (h2 : τ < 3 / 4) : HasDerivAt humpSinLow (1 / humpDisc τ) τ := by
  have hd := (humpDisc_pos h2).ne'
  refine (((hasDerivAt_humpDisc h2).const_sub 1).div_const 2).congr_deriv ?_
  field_simp

/-- The derivative of the larger value of `sin s` on the level `τ`. -/
theorem hasDerivAt_humpSinHigh (h2 : τ < 3 / 4) :
    HasDerivAt humpSinHigh (-1 / humpDisc τ) τ := by
  have hd := (humpDisc_pos h2).ne'
  refine (((hasDerivAt_humpDisc h2).const_add 1).div_const 2).congr_deriv ?_
  field_simp

/-- The derivative of the outer abscissa with respect to the height. -/
theorem hasDerivAt_humpOuter (h1 : 1 / 2 < τ) (h2 : τ < 3 / 4) :
    HasDerivAt humpOuter (-humpOuterSlope τ) τ := by
  have hA := humpOuter_pos h1 h2
  have hd := (humpDisc_pos h2).ne'
  have h0 : HasDerivAt (fun τ : ℝ => 1 - humpSinLow τ ^ 2)
      (-(2 * humpSinLow τ ^ (2 - 1) * (1 / humpDisc τ))) τ :=
    ((hasDerivAt_humpSinLow h2).pow 2).const_sub 1
  refine (h0.sqrt (by rw [← humpOuter_sq h1 h2]; positivity)).congr_deriv ?_
  rw [humpOuterSlope]
  change _ / (2 * humpOuter τ) = _
  field_simp
  simp

/-- The derivative of the inner abscissa with respect to the height. -/
theorem hasDerivAt_humpInner (h1 : 1 / 2 < τ) (h2 : τ < 3 / 4) :
    HasDerivAt humpInner (humpInnerSlope τ) τ := by
  have hB := humpInner_pos h1 h2
  have hd := (humpDisc_pos h2).ne'
  have h0 : HasDerivAt (fun τ : ℝ => 1 - humpSinHigh τ ^ 2)
      (-(2 * humpSinHigh τ ^ (2 - 1) * (-1 / humpDisc τ))) τ :=
    ((hasDerivAt_humpSinHigh h2).pow 2).const_sub 1
  refine (h0.sqrt (by rw [← humpInner_sq h1 h2]; positivity)).congr_deriv ?_
  rw [humpInnerSlope]
  change _ / (2 * humpInner τ) = _
  field_simp
  simp

end Band

/-! ### The cross ratio of the four points -/

/-- The cross ratio `4AB / (A + B)²` of the abscissas `A, B, -B, -A` of the four points of the
hump at the height `τ`. -/
def humpRatio (τ : ℝ) : ℝ :=
  4 * humpOuter τ * humpInner τ / (humpOuter τ + humpInner τ) ^ 2

/-- The derivative of the cross ratio of the four points with respect to the height. -/
def humpRatioDeriv (τ : ℝ) : ℝ :=
  4 * (humpOuter τ - humpInner τ) *
    (humpInnerSlope τ * humpOuter τ + humpOuterSlope τ * humpInner τ) /
      (humpOuter τ + humpInner τ) ^ 3

section Ratio

variable {τ : ℝ}

/-- The derivative of the cross ratio with respect to the height. -/
theorem hasDerivAt_humpRatio (h1 : 1 / 2 < τ) (h2 : τ < 3 / 4) :
    HasDerivAt humpRatio (humpRatioDeriv τ) τ := by
  have hA := humpOuter_pos h1 h2
  have hB := humpInner_pos h1 h2
  have hAB : humpOuter τ + humpInner τ ≠ 0 := by positivity
  have hA' := hasDerivAt_humpOuter h1 h2
  have hB' := hasDerivAt_humpInner h1 h2
  have hnum : HasDerivAt (fun τ => 4 * humpOuter τ * humpInner τ)
      (4 * -humpOuterSlope τ * humpInner τ + 4 * humpOuter τ * humpInnerSlope τ) τ :=
    (hA'.const_mul 4).mul hB'
  have hden : HasDerivAt (fun τ => (humpOuter τ + humpInner τ) ^ 2)
      (2 * (humpOuter τ + humpInner τ) ^ (2 - 1) * (-humpOuterSlope τ + humpInnerSlope τ)) τ :=
    (hA'.add hB').pow 2
  refine (hnum.fun_div hden (by positivity)).congr_deriv ?_
  rw [humpRatioDeriv]
  field_simp
  ring

/-- The cross ratio increases with the height. -/
theorem humpRatioDeriv_pos (h1 : 1 / 2 < τ) (h2 : τ < 3 / 4) : 0 < humpRatioDeriv τ := by
  have hA := humpOuter_pos h1 h2
  have hB := humpInner_pos h1 h2
  have ha := humpOuterSlope_pos h1 h2
  have hb := humpInnerSlope_pos h1 h2
  have hAB := sub_pos.2 (humpInner_lt_humpOuter h1 h2)
  rw [humpRatioDeriv]
  positivity

/-- At the height `1/2` of the local minimum the cross ratio vanishes: the inner points meet. -/
theorem humpRatio_half : humpRatio (1 / 2) = 0 := by
  rw [humpRatio, humpInner, humpSinHigh, humpDisc_half]
  norm_num

/-- At the height `3/4` of the maxima the cross ratio is one: inner and outer points meet. -/
theorem humpRatio_three_quarters : humpRatio (3 / 4) = 1 := by
  have h : humpInner (3 / 4) = humpOuter (3 / 4) := by
    simp [humpInner, humpOuter, humpSinHigh, humpSinLow, humpDisc_three_quarters]
  have hpos : 0 < humpOuter (3 / 4) := by
    rw [humpOuter, humpSinLow, humpDisc_three_quarters]
    exact Real.sqrt_pos.2 (by norm_num)
  rw [humpRatio, h]
  field_simp
  ring

/-- The outer abscissa is a continuous function of the height. -/
theorem continuous_humpOuter : Continuous humpOuter := by
  unfold humpOuter humpSinLow humpDisc
  fun_prop

/-- The inner abscissa is a continuous function of the height. -/
theorem continuous_humpInner : Continuous humpInner := by
  unfold humpInner humpSinHigh humpDisc
  fun_prop

/-- The cross ratio is continuous on the closed interval of heights from `1/2` to `3/4`. -/
theorem continuousOn_humpRatio : ContinuousOn humpRatio (Icc (1 / 2) (3 / 4)) := by
  unfold humpRatio
  refine ContinuousOn.div ?_ ?_ ?_
  · exact ((continuous_const.mul continuous_humpOuter).mul continuous_humpInner).continuousOn
  · exact ((continuous_humpOuter.add continuous_humpInner).pow 2).continuousOn
  · intro τ hτ
    have hd0 := humpDisc_nonneg τ
    have hd1 : humpDisc τ ≤ 1 := by
      rw [humpDisc]
      exact Real.sqrt_le_one.2 (by linarith [hτ.1])
    have hA : 0 < humpOuter τ := by
      rw [humpOuter, humpSinLow]
      exact Real.sqrt_pos.2 (by nlinarith)
    have hB : 0 ≤ humpInner τ := Real.sqrt_nonneg _
    positivity

/-- The cross ratio is a measurable function of the height. -/
theorem measurable_humpRatio : Measurable humpRatio := by
  unfold humpRatio
  exact ((measurable_const.mul continuous_humpOuter.measurable).mul
    continuous_humpInner.measurable).div
      ((continuous_humpOuter.measurable.add continuous_humpInner.measurable).pow_const 2)

/-- The derivative of the cross ratio is a measurable function of the height. -/
theorem measurable_humpRatioDeriv : Measurable humpRatioDeriv := by
  have hA := continuous_humpOuter.measurable
  have hB := continuous_humpInner.measurable
  have hd : Measurable humpDisc := by
    unfold humpDisc
    fun_prop
  have hl : Measurable humpSinLow := by
    unfold humpSinLow
    fun_prop
  have hh : Measurable humpSinHigh := by
    unfold humpSinHigh
    fun_prop
  have ha : Measurable humpOuterSlope := hl.div (hA.mul hd)
  have hb : Measurable humpInnerSlope := hh.div (hB.mul hd)
  unfold humpRatioDeriv
  exact ((measurable_const.mul (hA.sub hB)).mul ((hb.mul hA).add (ha.mul hB))).div
    ((hA.add hB).pow_const 3)

end Ratio

/-! ### The chord forms at the four points -/

/-- The sign of a point of the hump: `-1` where the height decreases along the hump, and `1`
elsewhere. -/
def humpSign (s : ℝ) : ℝ := if deriv humpHeight s < 0 then -1 else 1

/-- The derivative of the abscissa `cos s` with respect to the height along the hump. -/
def humpSlope (s : ℝ) : ℝ := -Real.sin s / deriv humpHeight s

/-- The coefficient of `dt` in `(dx - dx') / (x - x')` for the horizontal chord of the hump
joining the points of parameters `s` and `s'`, times the signs of these two points. -/
def humpForm (s s' : ℝ) : ℝ :=
  humpSign s * humpSign s' * ((humpSlope s - humpSlope s') / (Real.cos s - Real.cos s'))

section Forms

variable {τ : ℝ}

/-- The abscissas of the four points. -/
theorem cos_humpPoint' (τ : ℝ) (i : Fin 4) :
    Real.cos (humpPoint i τ) = ![humpOuter τ, humpInner τ, -humpInner τ, -humpOuter τ] i :=
  cos_humpPoint τ i

/-- The derivative of the height along the hump at the four points. -/
theorem deriv_humpHeight_humpPoint (h1 : 1 / 2 < τ) (h2 : τ < 3 / 4) (i : Fin 4) :
    deriv humpHeight (humpPoint i τ) =
      ![humpOuter τ * humpDisc τ, -(humpInner τ * humpDisc τ), humpInner τ * humpDisc τ,
        -(humpOuter τ * humpDisc τ)] i := by
  have e0 : 1 - 2 * humpSinLow τ = humpDisc τ := by
    rw [humpSinLow]
    ring
  have e1 : 1 - 2 * humpSinHigh τ = -humpDisc τ := by
    rw [humpSinHigh]
    ring
  rw [deriv_humpHeight]
  simp only [cos_humpPoint', sin_humpPoint h1 h2]
  fin_cases i <;> simp [e0, e1]

/-- The signs of the four points: the hump goes up, down, up, down. -/
theorem humpSign_humpPoint (h1 : 1 / 2 < τ) (h2 : τ < 3 / 4) (i : Fin 4) :
    humpSign (humpPoint i τ) = ![1, -1, 1, -1] i := by
  have hA := mul_pos (humpOuter_pos h1 h2) (humpDisc_pos h2)
  have hB := mul_pos (humpInner_pos h1 h2) (humpDisc_pos h2)
  rw [humpSign, deriv_humpHeight_humpPoint h1 h2]
  fin_cases i
  · simp [not_lt.2 hA.le]
  · simp [hB]
  · simp [not_lt.2 hB.le]
  · simp [hA]

/-- The slopes `dx/dt` at the four points. -/
theorem humpSlope_humpPoint (h1 : 1 / 2 < τ) (h2 : τ < 3 / 4) (i : Fin 4) :
    humpSlope (humpPoint i τ) =
      ![-humpOuterSlope τ, humpInnerSlope τ, -humpInnerSlope τ, humpOuterSlope τ] i := by
  rw [humpSlope, deriv_humpHeight_humpPoint h1 h2, sin_humpPoint h1 h2]
  fin_cases i <;> simp [humpOuterSlope, humpInnerSlope, neg_div, div_neg]

/-- The sum of the chord forms of the four chords at the height `τ` that can cross a chord at a
lower height between `1/2` and `3/4`. -/
theorem humpForm_upper_sum (h1 : 1 / 2 < τ) (h2 : τ < 3 / 4) :
    humpForm (humpPoint 0 τ) (humpPoint 2 τ) + humpForm (humpPoint 0 τ) (humpPoint 3 τ) +
        humpForm (humpPoint 1 τ) (humpPoint 2 τ) + humpForm (humpPoint 1 τ) (humpPoint 3 τ) =
      -(humpRatioDeriv τ / humpRatio τ) := by
  have hA := humpOuter_pos h1 h2
  have hB := humpInner_pos h1 h2
  have hAB : humpOuter τ + humpInner τ ≠ 0 := by positivity
  have hBA : humpInner τ + humpOuter τ ≠ 0 := by positivity
  simp only [humpForm, humpSign_humpPoint h1 h2, humpSlope_humpPoint h1 h2, cos_humpPoint',
    humpRatioDeriv, humpRatio]
  simp
  field_simp
  ring

/-- The sum of the chord forms of the four chords at the height `τ` that can cross a chord at a
higher height between `1/2` and `3/4`. -/
theorem humpForm_lower_sum (h1 : 1 / 2 < τ) (h2 : τ < 3 / 4) :
    humpForm (humpPoint 0 τ) (humpPoint 1 τ) + humpForm (humpPoint 0 τ) (humpPoint 2 τ) +
        humpForm (humpPoint 1 τ) (humpPoint 3 τ) + humpForm (humpPoint 2 τ) (humpPoint 3 τ) =
      humpRatioDeriv τ / (1 - humpRatio τ) := by
  have hA := humpOuter_pos h1 h2
  have hB := humpInner_pos h1 h2
  have hAB : humpOuter τ + humpInner τ ≠ 0 := by positivity
  have hBA : humpInner τ + humpOuter τ ≠ 0 := by positivity
  have hd : humpOuter τ - humpInner τ ≠ 0 := (sub_pos.2 (humpInner_lt_humpOuter h1 h2)).ne'
  have hd' : -humpInner τ + humpOuter τ ≠ 0 := by
    rw [neg_add_eq_sub]
    exact hd
  have h1U : 1 - humpRatio τ =
      (humpOuter τ - humpInner τ) ^ 2 / (humpOuter τ + humpInner τ) ^ 2 := by
    rw [humpRatio]
    field_simp
    ring
  simp only [humpForm, humpSign_humpPoint h1 h2, humpSlope_humpPoint h1 h2, cos_humpPoint',
    humpRatioDeriv, h1U]
  simp
  field_simp
  ring

end Forms

end Kontsevich
