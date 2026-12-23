/-
The solid angle of a straight line seen from a pushed straight line.
-/
import Canon.Lemmas.Jacobi.Invariance.Closed
import Canon.Lemmas.Jacobi.Universality.Setup
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The chord between two crossing lines, one of them pushed off

For independent vectors `A`, `B`, `E` of three-space and a function `β ≥ 0` that vanishes at
`± 3` and not at `0`, the solid angle form integrated over the chords from `x A + β x E`,
`|x| ≤ 3`, to the line `y B` is half the sign of the determinant of `A, B, E`.  The integral over
the line is elementary and the remaining one is the winding of `(x, β x)` about the origin.

## Main results

* `Jacobi.Universality.integral_inv_sqrt_quadratic_pow_three`
* `Jacobi.Universality.integral_winding`
* `Jacobi.Universality.integral_modelDensity`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Manifold Filter Set
open Jacobi.Convergence (tripleDet)
open scoped Topology RealInnerProductSpace

noncomputable section

namespace Jacobi.Universality

/-- The integral over the line of the inverse cube of the square root of a positive quadratic. -/
theorem integral_inv_sqrt_quadratic_pow_three {a b c : ℝ} (ha : 0 < a) (hD : 0 < a * c - b ^ 2) :
    ∫ y : ℝ, ((Real.sqrt (a * y ^ 2 + 2 * b * y + c)) ^ 3)⁻¹ =
      2 * Real.sqrt a / (a * c - b ^ 2) := by
  have hc : 0 < c := by nlinarith [sq_nonneg b]
  set m : ℝ := (a * c - b ^ 2) / (a + c) with hm_def
  have hm : 0 < m := div_pos hD (by positivity)
  have hlow : ∀ y : ℝ, m * (1 + y ^ 2) ≤ a * y ^ 2 + 2 * b * y + c := fun y => by
    rw [hm_def, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (a * y + b), sq_nonneg (b * y + c)]
  have hpos : ∀ y : ℝ, 0 < a * y ^ 2 + 2 * b * y + c := fun y =>
    lt_of_lt_of_le (by positivity) (hlow y)
  set F : ℝ → ℝ := fun y =>
    (a * y + b) / ((a * c - b ^ 2) * Real.sqrt (a * y ^ 2 + 2 * b * y + c)) with hF
  have hderiv : ∀ y, HasDerivAt F ((Real.sqrt (a * y ^ 2 + 2 * b * y + c) ^ 3)⁻¹) y := fun y => by
    have hq : HasDerivAt (fun y => a * y ^ 2 + 2 * b * y + c) (2 * (a * y + b)) y := by
      refine ((((hasDerivAt_pow 2 y).const_mul a).add
        ((hasDerivAt_id y).const_mul (2 * b))).add_const c).congr_deriv ?_
      simp
      ring
    have hs : 0 < Real.sqrt (a * y ^ 2 + 2 * b * y + c) := Real.sqrt_pos.2 (hpos y)
    refine ((((hasDerivAt_id y).const_mul a).add_const b).div
      ((hq.sqrt (hpos y).ne').const_mul (a * c - b ^ 2)) (by positivity)).congr_deriv ?_
    have hsq : Real.sqrt (a * y ^ 2 + 2 * b * y + c) ^ 2 = a * y ^ 2 + 2 * b * y + c :=
      Real.sq_sqrt (hpos y).le
    simp only [id_eq]
    generalize Real.sqrt (a * y ^ 2 + 2 * b * y + c) = s at hs hsq ⊢
    field_simp
    linear_combination a * hsq
  have hint : Integrable fun y : ℝ => ((Real.sqrt (a * y ^ 2 + 2 * b * y + c)) ^ 3)⁻¹ := by
    refine (integrable_inv_one_add_sq.const_mul ((Real.sqrt m ^ 3)⁻¹)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (by positivity), ← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    have h1 : 1 ≤ Real.sqrt (1 + y ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg y])
    calc Real.sqrt m ^ 3 * (1 + y ^ 2)
        = Real.sqrt m ^ 3 * Real.sqrt (1 + y ^ 2) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
      _ ≤ Real.sqrt m ^ 3 * Real.sqrt (1 + y ^ 2) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by norm_num)) (by positivity)
      _ = Real.sqrt (m * (1 + y ^ 2)) ^ 3 := by rw [Real.sqrt_mul hm.le, mul_pow]
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (hlow y)) 3
  have hlim : ∀ b' : ℝ, Tendsto (fun y : ℝ =>
      (a * y + b') / ((a * c - b ^ 2) * Real.sqrt (a * y ^ 2 + 2 * b' * y + c))) atTop
      (𝓝 (Real.sqrt a / (a * c - b ^ 2))) := fun b' => by
    have hz : Tendsto (fun y : ℝ => y⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hcont : ContinuousAt (fun z : ℝ =>
        (a + b' * z) / ((a * c - b ^ 2) * Real.sqrt (a + 2 * b' * z + c * z ^ 2))) 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      simp only [mul_zero, add_zero, zero_pow two_ne_zero]
      positivity
    have hval : (a + b' * 0) / ((a * c - b ^ 2) * Real.sqrt (a + 2 * b' * 0 + c * 0 ^ 2)) =
        Real.sqrt a / (a * c - b ^ 2) := by
      simp only [mul_zero, add_zero, zero_pow two_ne_zero]
      have hs : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
      have hsq := Real.mul_self_sqrt ha.le
      generalize Real.sqrt a = s at hs hsq ⊢
      field_simp
      linear_combination -hsq
    have h := hcont.tendsto.comp hz
    rw [hval] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have e : a * y ^ 2 + 2 * b' * y + c = y ^ 2 * (a + 2 * b' * y⁻¹ + c * y⁻¹ ^ 2) := by
      field_simp
    simp only [Function.comp_apply]
    rw [e, Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy.le,
      show a * y + b' = y * (a + b' * y⁻¹) by field_simp,
      show (a * c - b ^ 2) * (y * Real.sqrt (a + 2 * b' * y⁻¹ + c * y⁻¹ ^ 2)) =
        y * ((a * c - b ^ 2) * Real.sqrt (a + 2 * b' * y⁻¹ + c * y⁻¹ ^ 2)) by ring,
      mul_div_mul_left _ _ hy.ne']
  have htop : Tendsto F atTop (𝓝 (Real.sqrt a / (a * c - b ^ 2))) := hlim b
  have hbot : Tendsto F atBot (𝓝 (-(Real.sqrt a / (a * c - b ^ 2)))) := by
    refine (((hlim (-b)).comp tendsto_neg_atBot_atTop).neg).congr fun y => ?_
    simp only [hF, Function.comp_apply]
    rw [← neg_div, show a * (-y) ^ 2 + 2 * -b * -y + c = a * y ^ 2 + 2 * b * y + c by ring]
    ring
  rw [integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop]
  ring

/-- The winding about the origin of a graph over `[-3, 3]` from one side of it to the other. -/
theorem integral_winding {β : ℝ → ℝ} (hd : Differentiable ℝ β) (hdc : Continuous (deriv β))
    (h0 : ∀ x, 0 ≤ β x) (hends : β (-3) = 0 ∧ β 3 = 0) (hzero : β 0 ≠ 0) {P Q R : ℝ}
    (hP : 0 < P) (hD : 0 < P * R - Q ^ 2) :
    ∫ x in (-3 : ℝ)..3, (β x - x * deriv β x) / (P * x ^ 2 + 2 * Q * x * β x + R * β x ^ 2) =
      Real.pi / Real.sqrt (P * R - Q ^ 2) := by
  set s := Real.sqrt (P * R - Q ^ 2) with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 hD
  have hssq : s ^ 2 = P * R - Q ^ 2 := Real.sq_sqrt hD.le
  set V : ℝ → ℂ := fun x => ((s * β x : ℝ) : ℂ) - ((P * x + Q * β x : ℝ) : ℂ) * Complex.I with hV
  have hVre : ∀ x, (V x).re = s * β x := fun x => by simp [hV]
  have hVim : ∀ x, (V x).im = -(P * x + Q * β x) := fun x => by simp [hV]
  have hV0 : ∀ x, V x ∈ Complex.slitPlane := fun x => by
    rcases (h0 x).eq_or_lt with h | h
    · refine Or.inr ?_
      have hx : x ≠ 0 := fun hx => hzero (by rw [hx] at h; exact h.symm)
      rw [hVim, ← h]
      simpa using mul_ne_zero hP.ne' hx
    · exact Or.inl (by rw [hVre]; positivity)
  have hq : ∀ x, 0 < P * x ^ 2 + 2 * Q * x * β x + R * β x ^ 2 := fun x => by
    have h : 0 < P * (P * x ^ 2 + 2 * Q * x * β x + R * β x ^ 2) := by
      rw [show P * (P * x ^ 2 + 2 * Q * x * β x + R * β x ^ 2) =
        (P * x + Q * β x) ^ 2 + (P * R - Q ^ 2) * β x ^ 2 by ring]
      rcases (h0 x).eq_or_lt with h | h
      · have hx : x ≠ 0 := fun hx => hzero (by rw [hx] at h; exact h.symm)
        rw [← h]
        simpa using sq_pos_of_ne_zero (mul_ne_zero hP.ne' hx)
      · positivity
    exact pos_of_mul_pos_right h hP.le
  have hderiv : ∀ x, HasDerivAt (fun x => (Complex.log (V x)).im)
      (-(s * (β x - x * deriv β x) / (P * x ^ 2 + 2 * Q * x * β x + R * β x ^ 2))) x := fun x => by
    have hb : HasDerivAt β (deriv β x) x := (hd x).hasDerivAt
    have h1 : HasDerivAt V (((s * deriv β x : ℝ) : ℂ) -
        ((P + Q * deriv β x : ℝ) : ℂ) * Complex.I) x :=
      (hb.const_mul s).ofReal_comp.sub
        ((((((hasDerivAt_id x).const_mul P).congr_deriv (mul_one P)).add
          (hb.const_mul Q))).ofReal_comp.mul_const Complex.I)
    refine ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (h1.clog_real (hV0 x)))).congr_deriv ?_
    have hn : Complex.normSq (V x) = P * (P * x ^ 2 + 2 * Q * x * β x + R * β x ^ 2) := by
      rw [Complex.normSq_apply, hVre, hVim]
      linear_combination β x ^ 2 * hssq
    show ((((s * deriv β x : ℝ) : ℂ) - ((P + Q * deriv β x : ℝ) : ℂ) * Complex.I) / V x).im = _
    have hV' : (((s * deriv β x : ℝ) : ℂ) - ((P + Q * deriv β x : ℝ) : ℂ) * Complex.I).re =
        s * deriv β x ∧ (((s * deriv β x : ℝ) : ℂ) - ((P + Q * deriv β x : ℝ) : ℂ) *
          Complex.I).im = -(P + Q * deriv β x) := by
      constructor <;> simp
    rw [Complex.div_im, hV'.1, hV'.2, hVre, hVim, hn]
    field_simp [(hq x).ne']
    ring
  have hcont : Continuous fun x =>
      -(s * (β x - x * deriv β x) / (P * x ^ 2 + 2 * Q * x * β x + R * β x ^ 2)) := by
    have hβ := hd.continuous
    refine (Continuous.div (by fun_prop) (by fun_prop) fun x => (hq x).ne').neg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (hcont.intervalIntegrable (-3) 3)
  have he : (Complex.log (V 3)).im - (Complex.log (V (-3))).im = -Real.pi := by
    rw [Complex.log_im, Complex.log_im]
    have h3 : V 3 = ((P * 3 : ℝ) : ℂ) * -Complex.I := by simp [hV, hends.2]
    have h3' : V (-3) = ((P * 3 : ℝ) : ℂ) * Complex.I := by simp [hV, hends.1]
    rw [h3, h3', Complex.arg_real_mul _ (by positivity), Complex.arg_real_mul _ (by positivity),
      Complex.arg_neg_I, Complex.arg_I]
    ring
  rw [he, intervalIntegral.integral_neg, neg_inj] at h
  rw [eq_div_iff hs.ne', ← intervalIntegral.integral_mul_const, ← h]
  congr 1
  funext x
  ring

/-- The density of the chord from the pushed line `x A + β x E` to the line `y B`. -/
def modelDensity (A B E : Space) (β : ℝ → ℝ) (x y : ℝ) : ℝ :=
  solidAngleForm (y • B - x • A - β x • E) ![B, A + deriv β x • E]

/-- The determinant on the vectors of the model. -/
theorem tripleDet_model (A B E : Space) (β β' x y : ℝ) :
    tripleDet (y • B - x • A - β • E) B (A + β' • E) =
      (β - x * β') * tripleDet A B E := by
  simp only [tripleDet, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The identity of Gram. -/
theorem gram_tripleDet (A B E : Space) :
    (⟪B, B⟫ * ⟪A, A⟫ - ⟪A, B⟫ ^ 2) * (⟪B, B⟫ * ⟪E, E⟫ - ⟪E, B⟫ ^ 2) -
        (⟪B, B⟫ * ⟪A, E⟫ - ⟪A, B⟫ * ⟪E, B⟫) ^ 2 =
      ⟪B, B⟫ * tripleDet A B E ^ 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, tripleDet]
  ring

theorem norm_model_sq (A B E : Space) (β x y : ℝ) :
    ‖y • B - x • A - β • E‖ ^ 2 = ⟪B, B⟫ * y ^ 2 + 2 * (-(x * ⟪A, B⟫ + β * ⟪E, B⟫)) * y +
      (x ^ 2 * ⟪A, A⟫ + 2 * x * β * ⟪A, E⟫ + β ^ 2 * ⟪E, E⟫) := by
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three,
    RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The integral of the model over a strip. -/
theorem integral_modelDensity {A B E : Space} (hτ : tripleDet A B E ≠ 0) {β : ℝ → ℝ}
    (hd : Differentiable ℝ β) (hdc : Continuous (deriv β)) (h0 : ∀ x, 0 ≤ β x)
    (hends : β (-3) = 0 ∧ β 3 = 0) (hzero : β 0 ≠ 0) :
    ∫ x in (-3 : ℝ)..3, ∫ y : ℝ, modelDensity A B E β x y =
      tripleDet A B E / (2 * |tripleDet A B E|) := by
  set τ := tripleDet A B E
  set P := ⟪B, B⟫ * ⟪A, A⟫ - ⟪A, B⟫ ^ 2 with hPdef
  set Q := ⟪B, B⟫ * ⟪A, E⟫ - ⟪A, B⟫ * ⟪E, B⟫ with hQdef
  set R := ⟪B, B⟫ * ⟪E, E⟫ - ⟪E, B⟫ ^ 2 with hRdef
  have hB : B ≠ 0 := fun h => hτ (by simp [τ, tripleDet, h])
  have hBB : 0 < ⟪B, B⟫ := real_inner_self_pos.2 hB
  have hgram : P * R - Q ^ 2 = ⟪B, B⟫ * τ ^ 2 := gram_tripleDet A B E
  have hD : 0 < P * R - Q ^ 2 := by rw [hgram]; positivity
  have hR0 : 0 ≤ R := by
    rw [hRdef]
    nlinarith [real_inner_mul_inner_self_le E B]
  have hP0 : 0 ≤ P := by
    rw [hPdef]
    nlinarith [real_inner_mul_inner_self_le A B]
  have hP : 0 < P := hP0.lt_of_ne fun h => by
    rw [← h] at hD
    nlinarith [sq_nonneg Q]
  have hinner : ∀ x, ∫ y : ℝ, modelDensity A B E β x y =
      τ * Real.sqrt ⟪B, B⟫ / (2 * Real.pi) *
        ((β x - x * deriv β x) / (P * x ^ 2 + 2 * Q * x * β x + R * β x ^ 2)) := fun x => by
    by_cases hx : x = 0 ∧ β x = 0
    · exact absurd (hx.1 ▸ hx.2) hzero
    have hid : ⟪B, B⟫ * (x ^ 2 * ⟪A, A⟫ + 2 * x * β x * ⟪A, E⟫ + β x ^ 2 * ⟪E, E⟫) -
        (-(x * ⟪A, B⟫ + β x * ⟪E, B⟫)) ^ 2 = P * x ^ 2 + 2 * Q * x * β x + R * β x ^ 2 := by
      rw [hPdef, hQdef, hRdef]
      ring
    have hq : 0 < P * x ^ 2 + 2 * Q * x * β x + R * β x ^ 2 := by
      refine pos_of_mul_pos_right ?_ hP.le
      rw [show P * (P * x ^ 2 + 2 * Q * x * β x + R * β x ^ 2) =
        (P * x + Q * β x) ^ 2 + (P * R - Q ^ 2) * β x ^ 2 by ring]
      rcases eq_or_ne (β x) 0 with h | h
      · have hx' : x ≠ 0 := fun h' => hx ⟨h', h⟩
        rw [h]
        simpa using sq_pos_of_ne_zero (mul_ne_zero hP.ne' hx')
      · positivity
    have hf : ∀ y, modelDensity A B E β x y = τ * (β x - x * deriv β x) / (4 * Real.pi) *
        (Real.sqrt (⟪B, B⟫ * y ^ 2 + 2 * (-(x * ⟪A, B⟫ + β x * ⟪E, B⟫)) * y +
          (x ^ 2 * ⟪A, A⟫ + 2 * x * β x * ⟪A, E⟫ + β x ^ 2 * ⟪E, E⟫)) ^ 3)⁻¹ := fun y => by
      rw [modelDensity, Convergence.solidAngleForm_eq, tripleDet_model, ← norm_model_sq,
        Real.sqrt_sq (norm_nonneg _)]
      ring
    simp only [hf]
    rw [integral_const_mul, integral_inv_sqrt_quadratic_pow_three hBB (by rw [hid]; exact hq), hid]
    field_simp
    ring
  simp only [hinner]
  rw [intervalIntegral.integral_const_mul,
    integral_winding hd hdc h0 hends hzero hP hD, hgram, Real.sqrt_mul hBB.le, Real.sqrt_sq_eq_abs]
  have hsB : Real.sqrt ⟪B, B⟫ ≠ 0 := (Real.sqrt_pos.2 hBB).ne'
  field_simp

end Jacobi.Universality
