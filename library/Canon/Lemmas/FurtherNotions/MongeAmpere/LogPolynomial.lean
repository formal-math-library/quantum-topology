/-
The logarithm of a polynomial is integrable for measures that fall off at infinity.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.PolynomialGrowth
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.MeanValue
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The logarithm of a polynomial

The mean of the logarithm of a polynomial over a circle is at least its value at the centre.  So the
logarithm of a polynomial in several variables is integrable for a density that is invariant under
rotations and falls off at infinity.

## Main results

* `FurtherNotions.MongeAmpere.log_norm_eval_le_integral`: the mean over a circle.
* `FurtherNotions.MongeAmpere.integrable_log_norm_eval_mul`
* `FurtherNotions.MongeAmpere.volume_eval_eq_zero`: the zeros have measure zero.
-/

open Complex FurtherTheory.Faithful Filter MeasureTheory Set
open scoped Real

noncomputable section

namespace FurtherNotions.MongeAmpere

variable {n : ℕ} {P : MvPolynomial (Fin n) ℂ}

/-- A polynomial grows at most like a power of the norm. -/
theorem exists_norm_eval_le (P : MvPolynomial (Fin n) ℂ) : ∃ M : ℝ, 1 ≤ M ∧
    ∀ z, ‖MvPolynomial.eval z P‖ ≤ M * (1 + ‖z‖) ^ P.totalDegree := by
  refine ⟨1 + ∑ e ∈ P.support, ‖P.coeff e‖,
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _), fun z => ?_⟩
  have h1 : 1 ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg _)
  rw [MvPolynomial.eval_eq]
  refine (norm_sum_le _ _).trans ?_
  rw [add_mul, Finset.sum_mul]
  refine le_add_of_nonneg_of_le (by positivity) (Finset.sum_le_sum fun e he => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i ∈ e.support, ‖z i ^ e i‖ ≤ ∏ i ∈ e.support, (1 + ‖z‖) ^ e i :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => by
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((norm_le_pi_norm z i).trans (le_add_of_nonneg_left zero_le_one)) _
    _ = (1 + ‖z‖) ^ (e.sum fun _ k => k) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := pow_le_pow_right₀ h1 (MvPolynomial.le_totalDegree he)

/-- **The mean over a circle** of the logarithm of a polynomial is at least the value at the
centre. -/
theorem log_norm_eval_le_integral {a : Fin n → ℂ} (ha : MvPolynomial.eval a P ≠ 0)
    (y : Fin n → ℂ) :
    IntervalIntegrable (fun θ => Real.log ‖MvPolynomial.eval (a + circleMap 0 1 θ • y) P‖) volume
      0 (2 * π) ∧ 2 * π * Real.log ‖MvPolynomial.eval a P‖ ≤
        ∫ θ in (0 : ℝ)..(2 * π), Real.log ‖MvPolynomial.eval (a + circleMap 0 1 θ • y) P‖ := by
  obtain ⟨q, hq⟩ := exists_polynomial_on_line P a y
  have h0 : q.coeff 0 = MvPolynomial.eval a P := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hq, zero_smul, add_zero]
  have h1 := Polynomial.norm_coeff_le_choose_mul_mahlerMeasure 0 q
  rw [Nat.choose_zero_right, Nat.cast_one, one_mul, h0] at h1
  have h2 := Real.log_le_log (norm_pos_iff.2 ha) h1
  rw [← Polynomial.logMahlerMeasure_eq_log_MahlerMeasure, Polynomial.logMahlerMeasure_def,
    Real.circleAverage_def, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ Real.two_pi_pos] at h2
  have h3 := q.intervalIntegrable_mahlerMeasure
  simp only [hq] at h2 h3
  exact ⟨h3, by rwa [mul_comm]⟩

/-- **The logarithm of a polynomial is integrable** for a density that is invariant under rotations
and falls off at infinity. -/
theorem integrable_log_norm_eval_mul {a : Fin n → ℂ} (ha : MvPolynomial.eval a P ≠ 0)
    {w : (Fin n → ℂ) → ℝ} (hwm : Measurable w) (hw0 : ∀ y, 0 ≤ w y)
    (hw : ∀ c : ℂ, ‖c‖ = 1 → ∀ y, w (c • y) = w y) (hwi : Integrable w)
    (hi : Integrable fun y => Real.log (1 + ‖y‖) * w y) :
    Integrable fun y => Real.log ‖MvPolynomial.eval (a + y) P‖ * w y := by
  obtain ⟨M, hM, hMP⟩ := exists_norm_eval_le P
  set d := P.totalDegree
  let f (y : Fin n → ℂ) : ℝ := Real.log ‖MvPolynomial.eval (a + y) P‖
  have hfm : Measurable f := Real.measurable_log.comp
    (((MvPolynomial.continuous_eval P).comp (continuous_const.add continuous_id)).norm.measurable)
  let A (y : Fin n → ℂ) : ℝ := Real.log (M * (1 + ‖a‖) ^ d) + d * Real.log (1 + ‖y‖)
  have hAm : Measurable A := by fun_prop
  have ha1 : 1 ≤ 1 + ‖a‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hM1 : 1 ≤ M * (1 + ‖a‖) ^ d := one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ ha1)
  have hfA : ∀ y, f y ≤ A y := fun y => by
    have hy1 : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg _)
    have h1 : A y = Real.log (M * (1 + ‖a‖) ^ d * (1 + ‖y‖) ^ d) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    rw [h1]
    rcases (norm_nonneg (MvPolynomial.eval (a + y) P)).eq_or_lt with h2 | h2
    · simp only [f, ← h2, Real.log_zero]
      exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ hy1))
    · refine Real.log_le_log h2 ((hMP _).trans ?_)
      rw [mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by linarith)
      nlinarith [norm_add_le a y, mul_nonneg (norm_nonneg a) (norm_nonneg y)]
  have hAi : Integrable fun y => A y * w y := by
    refine ((hwi.const_mul (Real.log (M * (1 + ‖a‖) ^ d))).add (hi.const_mul d)).congr
      (Eventually.of_forall fun y => ?_)
    simp only [A, Pi.add_apply]
    ring
  let F (y : Fin n → ℂ) : ℝ := (A y - f y) * w y
  have hFm : Measurable F := (hAm.sub hfm).mul hwm
  have hF0 : ∀ y, 0 ≤ F y := fun y => mul_nonneg (sub_nonneg.2 (hfA y)) (hw0 y)
  have hc : ∀ θ, ‖circleMap 0 1 θ‖ = 1 := fun θ => by simp
  have hrot : ∀ θ, ∫⁻ y, ENNReal.ofReal (F (circleMap 0 1 θ • y)) = ∫⁻ y, ENNReal.ofReal (F y) :=
    fun θ => (measurePreserving_smul_of_norm_eq_one volume (hc θ)).lintegral_comp
      hFm.ennreal_ofReal
  have hFc : ∀ θ y, F (circleMap 0 1 θ • y) = (A y - f (circleMap 0 1 θ • y)) * w y := fun θ y => by
    simp only [F, A, norm_smul, hc, one_mul, hw _ (hc θ)]
  have hin : ∀ y, ∫⁻ θ in Ioc 0 (2 * π), ENNReal.ofReal (F (circleMap 0 1 θ • y)) ≤
      ENNReal.ofReal (2 * π * ((A y - f 0) * w y)) := fun y => by
    obtain ⟨h1, h2⟩ := log_norm_eval_le_integral ha y
    have h3 : IntervalIntegrable (fun θ => F (circleMap 0 1 θ • y)) volume 0 (2 * π) := by
      simp only [hFc]
      exact (intervalIntegrable_const.sub h1).mul_const _
    rw [← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      Real.two_pi_pos.le).1 h3) (Eventually.of_forall fun θ => hF0 _),
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [hFc]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub intervalIntegrable_const
      h1, intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hw0 y)
    have h4 : f 0 = Real.log ‖MvPolynomial.eval a P‖ := by simp only [f, add_zero]
    rw [h4, mul_sub]
    exact sub_le_sub_left h2 _
  have hfin : ∫⁻ y, ENNReal.ofReal (F y) ≠ ⊤ := by
    have h1 : ∫⁻ θ in Ioc 0 (2 * π), ∫⁻ y, ENNReal.ofReal (F (circleMap 0 1 θ • y)) =
        (∫⁻ y, ENNReal.ofReal (F y)) * ENNReal.ofReal (2 * π) := by
      simp only [hrot]
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
    have h2 : Integrable fun y => 2 * π * ((A y - f 0) * w y) := by
      refine ((hAi.sub (hwi.const_mul (f 0))).const_mul (2 * π)).congr
        (Eventually.of_forall fun y => ?_)
      simp only [Pi.sub_apply]
      ring
    have h3 : ∫⁻ y, ∫⁻ θ in Ioc 0 (2 * π), ENNReal.ofReal (F (circleMap 0 1 θ • y)) < ⊤ :=
      (lintegral_mono hin).trans_lt h2.lintegral_lt_top
    rw [lintegral_lintegral_swap] at h1
    · rw [h1] at h3
      exact fun h4 => h3.ne (by rw [h4, ENNReal.top_mul (by simp [Real.pi_pos])])
    · refine ((hFm.comp ?_).ennreal_ofReal).aemeasurable
      exact ((continuous_circleMap 0 1).comp continuous_fst).smul continuous_snd |>.measurable
  have hFi : Integrable F := ⟨hFm.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hF0)]
    exact hfin.lt_top⟩
  refine (hAi.sub hFi).congr (Eventually.of_forall fun y => ?_)
  simp only [F, Pi.sub_apply, f]
  ring

/-- **The zeros of a polynomial** have measure zero. -/
theorem volume_eval_eq_zero (hP : P ≠ 0) : volume {z | MvPolynomial.eval z P = 0} = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, MvPolynomial.eval a P ≠ 0 := by
    by_contra h
    push Not at h
    exact hP (MvPolynomial.funext fun z => by rw [h z, map_zero])
  let S := {y | MvPolynomial.eval (a + y) P = 0}
  have hS : MeasurableSet S := (isClosed_singleton.preimage ((MvPolynomial.continuous_eval P).comp
    (continuous_const.add continuous_id))).measurableSet
  have hf : Measurable (S.indicator (1 : (Fin n → ℂ) → ENNReal)) := measurable_one.indicator hS
  have h1 : ∀ y, ∫⁻ θ in Ioc 0 (2 * π), S.indicator 1 (circleMap 0 1 θ • y) = 0 := fun y => by
    obtain ⟨q, hq⟩ := exists_polynomial_on_line P a y
    have hq0 : q ≠ 0 := fun h0 => ha (by simpa [h0] using (hq 0).symm)
    have h2 : {θ | θ ∈ Ioc 0 (2 * π) ∧ circleMap 0 1 θ • y ∈ S}.Finite := by
      refine Set.Finite.of_finite_image (f := circleMap 0 1) (q.roots.finite_toSet.subset ?_)
        ((injOn_circleMap_of_abs_sub_le (a := 0) (b := 2 * π) one_ne_zero (by
          rw [zero_sub, abs_neg, abs_of_pos Real.two_pi_pos])).mono fun θ hθ => by
            rw [uIoc_of_le Real.two_pi_pos.le]
            exact hθ.1)
      rintro _ ⟨θ, ⟨-, hθ⟩, rfl⟩
      exact (Polynomial.mem_roots hq0).2 ((hq _).trans hθ)
    refine (lintegral_eq_zero_iff (hf.comp (((continuous_circleMap 0 1).smul
      continuous_const).measurable (f := fun θ => circleMap 0 1 θ • y)))).2
        ((ae_restrict_iff' measurableSet_Ioc).2 ?_)
    filter_upwards [h2.countable.ae_notMem volume] with θ hθ hθI
    exact indicator_of_notMem (fun h => hθ ⟨hθI, h⟩) _
  have h2 : ∫⁻ θ in Ioc 0 (2 * π), ∫⁻ y, S.indicator 1 (circleMap 0 1 θ • y) = 0 := by
    rw [lintegral_lintegral_swap]
    · simp only [h1, lintegral_zero]
    · exact (hf.comp (((continuous_circleMap 0 1).comp continuous_fst).smul
        continuous_snd).measurable).aemeasurable
  have h3 : ∀ θ, ∫⁻ y, S.indicator 1 (circleMap 0 1 θ • y) = volume S := fun θ => by
    rw [(measurePreserving_smul_of_norm_eq_one volume (by simp)).lintegral_comp hf,
      lintegral_indicator_one hS]
  simp only [h3, setLIntegral_const, Real.volume_Ioc, sub_zero, mul_eq_zero,
    ENNReal.ofReal_eq_zero, not_le.2 Real.two_pi_pos, or_false] at h2
  rw [← measure_preimage_add volume a]
  exact h2

end FurtherNotions.MongeAmpere

end
