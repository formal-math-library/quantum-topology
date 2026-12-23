/-
State integrals in one variable: the lines with turned up ends over which they converge absolutely.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.ContourChange
import Canon.Lemmas.FurtherTheorems.StateIntegral.SectorBound
import Canon.Lemmas.FurtherNotions.Agreement.FaddeevEquations
import Mathlib.Data.Real.Sign
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Absolute convergence over lines with turned up ends

## Main result

* `Supplements.StateIntegral.integrable_turnedIntegrand_iff`: the state integral in one variable
  converges absolutely over a line with turned up ends exactly if its exponent, a quadratic
  polynomial at each end, tends to `-∞` at both ends.
-/

noncomputable section

open Complex MeasureTheory Set

open scoped Real Topology

namespace Supplements.StateIntegral

/-- The exponential of a quadratic polynomial is integrable at infinity exactly if the polynomial
tends to `-∞`. -/
theorem integrableOn_exp_quadratic_iff {a b : ℝ} :
    IntegrableOn (fun t => Real.exp (a * t ^ 2 + b * t)) (Ioi 0) ↔ a < 0 ∨ a = 0 ∧ b < 0 := by
  constructor
  · intro h
    by_contra! h'
    obtain ⟨T, hT₀, hT⟩ : ∃ T : ℝ, 0 ≤ T ∧ ∀ t ≥ T, 0 ≤ a * t ^ 2 + b * t := by
      rcases h'.1.eq_or_lt with h0 | h0
      · refine ⟨0, le_rfl, fun t ht => ?_⟩
        rw [← h0, zero_mul, zero_add]
        exact mul_nonneg (h'.2 h0.symm) ht
      · refine ⟨max 0 (-b / a), le_max_left _ _, fun t ht => ?_⟩
        have h1 := (div_le_iff₀ h0).1 ((le_max_right _ _).trans ht)
        rw [pow_two, ← mul_assoc, ← add_mul]
        exact mul_nonneg (by linarith) ((le_max_left _ _).trans ht)
    have h1 : IntegrableOn (fun _ => (1 : ℝ)) (Ioi T) := by
      refine (h.mono_set (Ioi_subset_Ioi hT₀)).mono' (by fun_prop) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_)
      rw [norm_one]
      exact Real.one_le_exp (hT t (le_of_lt ht))
    simp [integrableOn_const_iff] at h1
  · rintro (h | ⟨rfl, h⟩)
    · refine ((exp_neg_integrableOn_Ioi 0 one_pos).const_mul
        (Real.exp ((b + 1) ^ 2 / (4 * -a)))).mono' (by fun_prop) (.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : a * t ^ 2 + (b + 1) * t ≤ (b + 1) ^ 2 / (4 * -a) := by
        rw [le_div_iff₀ (by linarith)]
        linarith [sq_nonneg (2 * a * t + (b + 1))]
      linarith
    · simpa using exp_neg_integrableOn_Ioi 0 (neg_pos.2 h)

/-- The integrand of a state integral in one variable along a line with turned up ends. -/
def turnedIntegrand (A : ℝ) (B : ℕ) (b ω : ℂ) (ε δ t : ℝ) : ℂ :=
  let x : ℂ := t + (ε + δ * |t|) * I
  faddeevPhiC b x ^ B * (1 + δ * t.sign * I) * exp (-(π * I * A * x ^ 2) + 2 * π * ω * x)

variable {A : ℝ} {B : ℕ} {b ω : ℂ} {ε δ : ℝ}

/-- The quantum dilogarithm is continuous along the line. -/
theorem continuous_faddeevPhiC_turned (hb : 0 < b.re) (hδ : 0 ≤ δ) (h : δ * |b.im| < b.re)
    (h' : ε + δ * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2) :
    Continuous fun t : ℝ => faddeevPhiC b (t + (ε + δ * |t|) * I) := by
  refine continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (g := faddeevPhiC b)
    (f := fun t : ℝ => (t : ℂ) + (ε + δ * |t|) * I)
    (FurtherNotions.differentiableAt_faddeevPhiC_right hb
      (ne_pole hb hδ h h' (by simp))).continuousAt (by fun_prop)

theorem aestronglyMeasurable_turnedIntegrand (hb : 0 < b.re) (hδ : 0 ≤ δ) (h : δ * |b.im| < b.re)
    (h' : ε + δ * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2) :
    AEStronglyMeasurable (turnedIntegrand A B b ω ε δ) := by
  have h1 := (continuous_faddeevPhiC_turned hb hδ h h').measurable
  have h2 : Measurable fun t : ℝ => 1 + δ * (t.sign : ℂ) * I := measurable_const.add
    ((measurable_const.mul (measurable_ofReal.comp measurable_sign)).mul_const I)
  exact (((h1.pow_const B).mul h2).mul (by fun_prop)).aestronglyMeasurable

/-- The exponent of the integrand, up to a bounded function. -/
def exponent (A : ℝ) (B : ℕ) (ω : ℂ) (ε δ t : ℝ) : ℝ :=
  (A * t - B * max t 0) * (ε + δ * |t|) + ω.re * t - ω.im * (ε + δ * |t|)

/-- A line that passes below the poles does so for all parameters near a given one. -/
theorem eventually_below_poles (hb : 0 < b.re) (h : δ * |b.im| < b.re)
    (h' : ε + δ * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2) : ∀ᶠ b in 𝓝 b, 0 < b.re ∧
      δ * |b.im| < b.re ∧ ε + δ * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2 := by
  have hc : ContinuousAt (fun b : ℂ => b + b⁻¹) b :=
    continuousAt_id.add (continuousAt_inv₀ (ne_zero_of_re_pos hb))
  have hre := continuous_re.continuousAt.comp hc
  have him := continuous_im.continuousAt.comp hc
  exact (continuousAt_const.eventually_lt (by fun_prop) hb).and
    ((ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) h).and
      (ContinuousAt.eventually_lt (continuousAt_const.add
        (continuousAt_const.mul (him.div_const 2).abs)) (hre.div_const 2) h'))

/-- The absolute value of the integrand is the exponential of its exponent, up to bounded factors,
with the same bounds for all parameters near a given one. -/
theorem exists_norm_turnedIntegrand (hb : 0 < b.re) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (h : δ * |b.im| < b.re) (h' : ε + δ * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2) (A : ℝ) (B : ℕ) :
    ∃ C : ℝ, ∀ᶠ b in 𝓝 b, ∀ (ω : ℂ) (t : ℝ),
      Real.exp (2 * π * exponent A B ω ε δ t) ≤ Real.exp C * ‖turnedIntegrand A B b ω ε δ t‖ ∧
      ‖turnedIntegrand A B b ω ε δ t‖ ≤ Real.exp C * Real.exp (2 * π * exponent A B ω ε δ t) := by
  obtain ⟨C, hC⟩ := exists_abs_log_norm_faddeevPhiC_le hb hδ h h'
  refine ⟨B * C + δ, (hC.and (eventually_below_poles hb h h')).mono
    fun b ⟨hC, hb, h, h'⟩ ω t => ?_⟩
  set x : ℂ := t + (ε + δ * |t|) * I with hx
  have hre : x.re = t := by simp [hx]
  have him : x.im = ε + δ * |t| := by simp [hx]
  have h0 : 0 ≤ x.im := by
    rw [him]
    positivity
  have h1 : x.im ≤ ε + δ * |x.re| := by rw [him, hre]
  have h2 := norm_pos_iff.2 (faddeevPhiC_ne_zero hb hδ h h' h0 h1)
  have h3 := abs_le.1 (hC x h0 h1)
  have h4 : ‖faddeevPhiC b x ^ B‖ = Real.exp (B * Real.log ‖faddeevPhiC b x‖) := by
    rw [norm_pow, mul_comm, Real.exp_mul, Real.exp_log h2, Real.rpow_natCast]
  have h5 : 1 ≤ ‖1 + δ * (t.sign : ℂ) * I‖ ∧ ‖1 + δ * (t.sign : ℂ) * I‖ ≤ Real.exp δ := by
    constructor
    · refine le_trans ?_ (abs_re_le_norm _)
      simp
    · refine (norm_add_le _ _).trans (le_trans ?_ (Real.add_one_le_exp δ))
      have : |t.sign| ≤ 1 := by rcases Real.sign_apply_eq t with h | h | h <;> rw [h] <;> norm_num
      rw [norm_mul, norm_mul, norm_I, norm_one, norm_real, norm_real, Real.norm_of_nonneg hδ,
        mul_one, Real.norm_eq_abs, add_comm]
      exact add_le_add (mul_le_of_le_one_right hδ this) le_rfl
  have h6 : (-(π * I * A * x ^ 2) + 2 * π * ω * x).re =
      2 * π * (A * t * x.im + ω.re * t - ω.im * x.im) := by
    rw [show -(π * I * A * x ^ 2) + 2 * π * ω * x =
      ((-(π * A) : ℝ) : ℂ) * (I * (x * x)) + ((2 * π : ℝ) : ℂ) * (ω * x) by push_cast; ring, add_re,
      re_ofReal_mul, re_ofReal_mul, I_mul_re, mul_im, mul_re, hre]
    ring
  have h7 : ‖turnedIntegrand A B b ω ε δ t‖ = Real.exp (B * Real.log ‖faddeevPhiC b x‖) *
      ‖1 + δ * (t.sign : ℂ) * I‖ *
        Real.exp (2 * π * (A * t * x.im + ω.re * t - ω.im * x.im)) := by
    rw [← h4, ← h6, ← norm_exp, ← norm_mul, ← norm_mul]
    rfl
  have h8 : 2 * π * exponent A B ω ε δ t =
      2 * π * (A * t * x.im + ω.re * t - ω.im * x.im) - B * (2 * π * max t 0 * x.im) := by
    rw [exponent, him]
    ring
  rw [hre] at h3
  have hB : (0 : ℝ) ≤ B := B.cast_nonneg
  have h9 := mul_le_mul_of_nonneg_left h3.1 hB
  have h10 := mul_le_mul_of_nonneg_left h3.2 hB
  rw [h7, h8]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (Real.exp_pos _).le h5.1) (Real.exp_pos _).le) (Real.exp_pos _).le)
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5.2 (Real.exp_pos _).le)
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)

/-- **Absolute convergence over a line with turned up ends**: the exponent, a quadratic polynomial
at each end, tends to `-∞` at both ends. -/
theorem integrable_turnedIntegrand_iff (hb : 0 < b.re) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (h : δ * |b.im| < b.re) (h' : ε + δ * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2) :
    Integrable (turnedIntegrand A B b ω ε δ) ↔
      ((A - B) * δ < 0 ∨ (A - B) * δ = 0 ∧ (A - B) * ε + ω.re - δ * ω.im < 0) ∧
      (0 < A * δ ∨ A * δ = 0 ∧ 0 < A * ε + ω.re + δ * ω.im) := by
  obtain ⟨C, hC⟩ := exists_norm_turnedIntegrand hb hε hδ h h' A B
  replace hC := hC.self_of_nhds ω
  have hm := aestronglyMeasurable_turnedIntegrand (A := A) (B := B) (ω := ω) hb hδ h h'
  have hc : Continuous fun t => Real.exp (2 * π * exponent A B ω ε δ t) := by
    unfold exponent
    fun_prop
  have e₁ : Integrable (turnedIntegrand A B b ω ε δ) ↔
      Integrable fun t => Real.exp (2 * π * exponent A B ω ε δ t) := by
    refine ⟨fun hi => (hi.norm.const_mul (Real.exp C)).mono' hc.aestronglyMeasurable
      (.of_forall fun t => ?_), fun hi => (hi.const_mul (Real.exp C)).mono' hm
        (.of_forall fun t => (hC t).2)⟩
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (hC t).1
  have hneg (x : ℝ) : 2 * π * x < 0 ↔ x < 0 := smul_neg_iff_of_pos_left Real.two_pi_pos
  have e₂ : IntegrableOn (fun t => Real.exp (2 * π * exponent A B ω ε δ t)) (Ioi 0) ↔
      (A - B) * δ < 0 ∨ (A - B) * δ = 0 ∧ (A - B) * ε + ω.re - δ * ω.im < 0 := by
    have e : EqOn (fun t => Real.exp (2 * π * exponent A B ω ε δ t)) (fun t =>
        Real.exp (-(2 * π * (ω.im * ε))) * Real.exp (2 * π * ((A - B) * δ) * t ^ 2 +
          2 * π * ((A - B) * ε + ω.re - δ * ω.im) * t)) (Ioi 0) := fun t ht => by
      have ht : 0 < t := ht
      simp only [exponent, max_eq_left ht.le, abs_of_pos ht, ← Real.exp_add]
      ring_nf
    rw [integrableOn_congr_fun e measurableSet_Ioi, IntegrableOn,
      integrable_const_mul_iff (Real.exp_ne_zero _).isUnit, ← IntegrableOn,
      integrableOn_exp_quadratic_iff, hneg, hneg, mul_eq_zero_iff_left Real.two_pi_pos.ne']
  have e₃ : IntegrableOn (fun t => Real.exp (2 * π * exponent A B ω ε δ t)) (Iio 0) ↔
      0 < A * δ ∨ A * δ = 0 ∧ 0 < A * ε + ω.re + δ * ω.im := by
    have e : EqOn ((fun t => Real.exp (2 * π * exponent A B ω ε δ t)) ∘ Neg.neg) (fun t =>
        Real.exp (-(2 * π * (ω.im * ε))) * Real.exp (2 * π * -(A * δ) * t ^ 2 +
          2 * π * -(A * ε + ω.re + δ * ω.im) * t)) (Ioi 0) := fun t ht => by
      have ht : 0 < t := ht
      simp only [Function.comp_apply, exponent, max_eq_right (neg_nonpos.2 ht.le), abs_neg,
        abs_of_pos ht, ← Real.exp_add]
      ring_nf
    have hn := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (f := fun t => Real.exp (2 * π * exponent A B ω ε δ t)) (s := Iio 0)
    rw [neg_preimage, neg_Iio, neg_zero] at hn
    rw [← hn, integrableOn_congr_fun e measurableSet_Ioi, IntegrableOn,
      integrable_const_mul_iff (Real.exp_ne_zero _).isUnit, ← IntegrableOn,
      integrableOn_exp_quadratic_iff, hneg, hneg, mul_eq_zero_iff_left Real.two_pi_pos.ne',
      neg_lt_zero, neg_lt_zero, neg_eq_zero]
  rw [e₁, ← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi, e₂, e₃, and_comm]

end Supplements.StateIntegral

end
