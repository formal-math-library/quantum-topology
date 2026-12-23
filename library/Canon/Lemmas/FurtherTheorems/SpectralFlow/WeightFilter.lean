/-
Weights of stretched exponential decay and their tail functions.
-/
import Canon.Lemmas.Analysis.StretchedExpWeight
import Canon.Lemmas.FurtherTheorems.SpectralFlow.ExplicitDecay
import Canon.Lemmas.FurtherTheorems.SpectralFlow.PairSums
import Canon.Quantum.Lattice.SpectralFlow

/-!
# Weights and their tail functions

* `FurtherTheorems.SpectralFlow.exists_isWeight_le_mul_exp`: weights of the source's decay exist.
* `FurtherTheorems.SpectralFlow.exists_le_exp_of_le_mul_exp`: their decay in terms of the exponent
  `u r = r / log (e + r) ^ 2`.
* `FurtherTheorems.SpectralFlow.integrable_filter`: the tail function of a weight whose decay at large
  times is a stretched exponential, not necessarily even, is integrable and decays alike at every
  smaller rate.
-/

open MeasureTheory Set Real LatticeDynamics
open Quantum.SpectralFlow (filter IsWeight)

namespace FurtherTheorems.SpectralFlow

/-- Weights of the decay `|t| exp (-c x / log x ^ 2)` at `x = γ |t|` exist at every gap `γ`. -/
theorem exists_isWeight_le_mul_exp {γ : ℝ} (hγ : 0 < γ) {c : ℝ} (hc : 0 < c) :
    ∃ w, IsWeight γ w ∧ ∃ K T, ∀ t, T ≤ |t| →
      |w t| ≤ K * |t| * exp (-c * (γ * |t|) / log (γ * |t|) ^ 2) := by
  have hl : 0 < min 1 γ⁻¹ := by positivity
  obtain ⟨w, -, hint, hone, hzero, K, hK, hdec⟩ := exists_weight_rate hγ (div_pos hc hl)
  have hw : IsWeight γ w := ⟨hint, hone, fun ω hω => by
    rw [← hzero (-ω) (by rwa [abs_neg])]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [Complex.ofReal_mul, Complex.ofReal_neg]
    ring_nf⟩
  refine ⟨w, hw, K * exp c, max 1 (exp 2 / γ), fun t ht => (hdec t).trans ?_⟩
  have h1 : 1 ≤ |t| := (le_max_left _ _).trans ht
  have h2 : exp 2 ≤ γ * |t| := (div_le_iff₀' hγ).1 ((le_max_right _ _).trans ht)
  have h3 := logDampedExponent_mul_ge (inv_pos.2 hγ).le (show 0 ≤ γ * |t| by positivity)
  rw [inv_mul_cancel_left₀ hγ.ne', mul_comm, ← le_div_iff₀ hl] at h3
  have h4 := mul_le_mul_of_nonneg_left ((div_log_sq_le h2).trans (add_le_add_left h3 1)) hc.le
  calc K * exp (-(c / min 1 γ⁻¹ * logDampedExponent |t|))
      ≤ K * (exp c * exp (-c * (γ * |t|) / log (γ * |t|) ^ 2)) := by
        rw [← exp_add]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hK.le
        rw [neg_mul, neg_div, mul_div_assoc, div_mul_eq_mul_div, mul_div_assoc]
        linarith
    _ ≤ K * exp c * |t| * exp (-c * (γ * |t|) / log (γ * |t|) ^ 2) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h1) (exp_pos _).le

/-- Such weights decay at every smaller rate in the exponent `x / log (e + x) ^ 2`. -/
theorem exists_le_exp_of_le_mul_exp {w : ℝ → ℝ} {γ c η : ℝ} (hγ : 0 < γ) (hc : 0 ≤ c) (hη : η < c)
    (h : ∃ K T, ∀ t, T ≤ |t| → |w t| ≤ K * |t| * exp (-c * (γ * |t|) / log (γ * |t|) ^ 2)) :
    ∃ K T, ∀ t, T ≤ |t| → |w t| ≤ K * exp (-(η * logDampedExponent (γ * |t|))) := by
  obtain ⟨K, T, hK⟩ := h
  obtain ⟨D, hD, hpow⟩ := exists_one_add_pow_mul_exp_neg_le 1
    (show 0 < (c - η) * min 1 γ from mul_pos (sub_pos.2 hη) (lt_min one_pos hγ))
  refine ⟨|K| * D, max T (exp 1 / γ), fun t ht => (hK t ((le_max_left _ _).trans ht)).trans ?_⟩
  have h1 : exp 1 ≤ γ * |t| := (div_le_iff₀' hγ).1 ((le_max_right _ _).trans ht)
  have h2 : 0 < γ * |t| := (exp_pos 1).trans_le h1
  have h3 : logDampedExponent (γ * |t|) ≤ γ * |t| / log (γ * |t|) ^ 2 := by
    have h4 : 1 ≤ log (γ * |t|) := (le_log_iff_exp_le h2).2 h1
    exact div_le_div_of_nonneg_left h2.le (by positivity) (pow_le_pow_left₀ (by linarith)
      (log_le_log h2 (le_add_of_nonneg_left (exp_pos 1).le)) 2)
  have h4 : |t| * exp (-((c - η) * min 1 γ * logDampedExponent |t|)) ≤ D :=
    (mul_le_mul_of_nonneg_right (by rw [pow_one]; linarith) (exp_pos _).le).trans
      (hpow |t| (abs_nonneg t))
  calc K * |t| * exp (-c * (γ * |t|) / log (γ * |t|) ^ 2)
      ≤ |K| * |t| * (exp (-((c - η) * min 1 γ * logDampedExponent |t|)) *
          exp (-(η * logDampedExponent (γ * |t|)))) := by
        rw [← exp_add]
        refine mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self K) (abs_nonneg t))
          (exp_le_exp.2 ?_) (exp_pos _).le (by positivity)
        rw [neg_mul, neg_div, mul_div_assoc, mul_assoc (c - η)]
        linarith [mul_le_mul_of_nonneg_left h3 hc, mul_le_mul_of_nonneg_left
          (logDampedExponent_mul_ge hγ.le (abs_nonneg t)) (sub_pos.2 hη).le]
    _ = |K| * (|t| * exp (-((c - η) * min 1 γ * logDampedExponent |t|))) *
          exp (-(η * logDampedExponent (γ * |t|))) := by ring
    _ ≤ _ := by gcongr

/-- The tail function of an integrable function is measurable. -/
theorem aestronglyMeasurable_filter {w : ℝ → ℝ} (hw : Integrable w) :
    AEStronglyMeasurable (filter w) := by
  have hc : Continuous fun t => ∫ u in (0 : ℝ)..t, w u :=
    intervalIntegral.continuous_primitive (fun a b => hw.intervalIntegrable) 0
  have htail : (fun t => ∫ u in Ioi t, w u) =
      fun t => (∫ u in Ioi 0, w u) - ∫ u in (0 : ℝ)..t, w u := funext fun t =>
    eq_sub_of_add_eq' (intervalIntegral.integral_interval_add_Ioi hw.integrableOn hw.integrableOn)
  have hhead : (fun t => ∫ u in Iic t, w u) = fun t => (∫ u, w u) - ∫ u in Ioi t, w u :=
    funext fun t => eq_sub_of_add_eq
      (intervalIntegral.integral_Iic_add_Ioi hw.integrableOn hw.integrableOn)
  have h1 : Continuous fun t => ∫ u in Ioi t, w u := htail ▸ continuous_const.sub hc
  have h2 : Continuous fun t => ∫ u in Iic t, w u := hhead ▸ continuous_const.sub h1
  exact (Measurable.ite measurableSet_Ici h1.measurable h2.neg.measurable).aestronglyMeasurable

/-- The tail function is at most the integral of the modulus outside `[-|t|, |t|]`. -/
theorem abs_filter_le {w : ℝ → ℝ} (hw : Integrable w) (t : ℝ) :
    |filter w t| ≤ ∫ u in {u | |t| < |u|}, |w u| := by
  have key : ∀ s, s ⊆ {u | |t| < |u|} → |∫ u in s, w u| ≤ ∫ u in {u | |t| < |u|}, |w u| :=
    fun s hs => abs_integral_le_integral_abs.trans (setIntegral_mono_set hw.abs.integrableOn
      (.of_forall fun _ => abs_nonneg _) (.of_forall hs))
  rcases le_or_gt 0 t with h | h
  · rw [filter, if_pos h]
    exact key _ fun u hu => show |t| < |u| by
      rw [abs_of_nonneg h]
      exact (mem_Ioi.1 hu).trans_le (le_abs_self u)
  · rw [filter, if_neg h.not_ge, abs_neg, integral_Iic_eq_integral_Iio]
    exact key _ fun u hu => show |t| < |u| by
      rw [abs_of_neg h, abs_of_neg ((mem_Iio.1 hu).trans h)]
      exact neg_lt_neg (mem_Iio.1 hu)

/-- **The decay of the tail function** of an integrable function that decays at large times like
a stretched exponential. -/
theorem integrable_filter {w : ℝ → ℝ} (hw : Integrable w) {γ η₀ : ℝ} (hγ : 0 < γ) (hη₀ : 0 < η₀)
    (hdec : ∀ η < η₀, ∃ K T, ∀ t, T ≤ |t| →
      |w t| ≤ K * exp (-(η * logDampedExponent (γ * |t|)))) :
    Integrable (filter w) ∧
      ∀ η < η₀, ∃ K, ∀ t, |filter w t| ≤ K * exp (-(η * logDampedExponent (γ * |t|))) := by
  have hle : ∀ η < η₀, ∃ K, ∀ t, |filter w t| ≤ K * exp (-(η * logDampedExponent (γ * |t|))) := by
    intro η hη
    set μ := max η 0
    obtain ⟨η', hμ, hη'⟩ := exists_between (max_lt hη hη₀)
    obtain ⟨K, T, hK⟩ := hdec η' hη'
    set T' := max T 0
    set s := {u : ℝ | T' ≤ |u|}
    have hs : MeasurableSet s := measurableSet_le measurable_const measurable_norm
    obtain ⟨C, hC, hC'⟩ := exists_setIntegral_abs_gt_le (hw.indicator hs) hγ (le_max_right η 0) hμ
      (K := max K 0) fun t => by
        by_cases ht : t ∈ s
        · rw [indicator_of_mem ht]
          exact (hK t ((le_max_left T 0).trans ht)).trans
            (mul_le_mul_of_nonneg_right (le_max_left K 0) (exp_pos _).le)
        · rw [indicator_of_notMem ht, abs_zero]
          positivity
    set I := ∫ u, |w u|
    have hI : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
    set E := exp (μ * logDampedExponent (γ * T'))
    refine ⟨C + I * E, fun t => (abs_filter_le hw t).trans (le_trans (b := (C + I * E) *
      exp (-(μ * logDampedExponent (γ * |t|)))) ?_ (mul_le_mul_of_nonneg_left (exp_le_exp.2
        (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left η 0) (logDampedExponent_nonneg
          (by positivity))))) (by positivity)))⟩
    rw [add_mul]
    rcases le_or_gt T' |t| with ht | ht
    · refine le_add_of_le_of_nonneg (le_of_eq_of_le (setIntegral_congr_fun
        (measurableSet_lt measurable_const measurable_norm) fun u hu => ?_)
          (hC' |t| (abs_nonneg t))) (by positivity)
      rw [indicator_of_mem (show u ∈ s from ht.trans (le_of_lt hu))]
    · refine le_add_of_nonneg_of_le (by positivity) ((setIntegral_le_integral hw.abs
        (.of_forall fun _ => abs_nonneg _)).trans ?_)
      rw [mul_assoc, ← exp_add]
      refine le_mul_of_one_le_right hI (one_le_exp ?_)
      have := mul_le_mul_of_nonneg_left (logDampedExponent_le_logDampedExponent
        (show 0 ≤ γ * |t| by positivity) (mul_le_mul_of_nonneg_left ht.le hγ.le)) (le_max_right η 0)
      linarith
  obtain ⟨K, hK⟩ := hle (η₀ / 2) (half_lt_self hη₀)
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hK 0)) (exp_pos _)
  have h := integrable_pow_mul_of_abs_le_exp (η := η₀ / 2 * min 1 γ) (by positivity)
    (aestronglyMeasurable_filter hw) (fun t => (hK t).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.2 (neg_le_neg (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (logDampedExponent_mul_ge hγ.le (abs_nonneg t))
          (by positivity)))) hK0)) 0
  exact ⟨(integrable_norm_iff (aestronglyMeasurable_filter hw)).1
    (by simpa [Real.norm_eq_abs] using h), hle⟩

end FurtherTheorems.SpectralFlow
