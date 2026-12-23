/-
Decay of the filters of the spectral flow.
-/
import Canon.Lemmas.LatticeDynamics.StretchedExp

/-!
# Filters with stretched exponential decay

The filter `W t = ∫ u in (t, ∞), w u`, extended oddly, inherits stretched exponential decay from
`w` at half the rate, and a function with stretched exponential decay is integrable with tails
decaying at half the rate.

## Main results

* `exists_abs_le_exp_of_tail_integral`
* `integrable_pow_mul_of_abs_le_exp`
* `exists_setIntegral_abs_gt_le_exp`
-/

open MeasureTheory Set Real

namespace LatticeDynamics

variable {W w : ℝ → ℝ} {K η : ℝ}

/-- An even extension of a function integrable on the half-line is integrable. -/
theorem integrable_comp_abs_of_integrableOn_Ioi {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Integrable fun x => f |x| := by
  have h : IntegrableOn (fun x => f |x|) (Ioi 0) :=
    hf.congr_fun (fun x hx => by simp only [abs_of_pos (mem_Ioi.1 hx)]) measurableSet_Ioi
  have h' : IntegrableOn (fun x => f |x|) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simpa [Function.comp_def] using (integrableOn_Ici_iff_integrableOn_Ioi (μ := volume)).2 h
  simpa using h'.union h

/-- An odd function equal on `(0, ∞)` to the tail integral of a function with stretched exponential
decay has such decay at half the rate. -/
theorem exists_abs_le_exp_of_tail_integral (hη : 0 < η)
    (hw : ∀ t, 0 < t → |w t| ≤ K * exp (-(η * logDampedExponent t)))
    (hodd : ∀ t, W (-t) = -W t) (hW : ∀ t, 0 < t → W t = ∫ u in Ioi t, w u) :
    ∃ K', 0 < K' ∧ ∀ t, |W t| ≤ K' * exp (-(η / 2 * logDampedExponent |t|)) := by
  obtain ⟨C, hC, htail⟩ := exists_integral_Ioi_exp_neg_le hη
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (hw 1 one_pos)) (exp_pos _)
  have hpos : ∀ t, 0 < t → |W t| ≤ (K * C + 1) * exp (-(η / 2 * logDampedExponent |t|)) := by
    intro t ht
    rw [hW t ht, abs_of_pos ht]
    have hint : IntegrableOn (fun u => K * exp (-(η * logDampedExponent u))) (Ioi t) := by
      have h := integrableOn_pow_mul_exp_neg 0 hη
      simp only [pow_zero, one_mul] at h
      exact (h.mono_set (Ioi_subset_Ioi ht.le)).const_mul K
    have h : |∫ u in Ioi t, w u| ≤ ∫ u in Ioi t, K * exp (-(η * logDampedExponent u)) := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le hint
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
      exact hw u (ht.trans (mem_Ioi.1 hu))
    refine h.trans ?_
    rw [integral_const_mul, add_mul, one_mul, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (htail t ht.le) hK).trans
      (le_add_of_nonneg_right (exp_pos _).le)
  refine ⟨K * C + 1, by positivity, fun t => ?_⟩
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h := hpos (-t) (neg_pos.2 ht)
    rwa [hodd, abs_neg, abs_neg] at h
  · have h0 : W 0 = 0 := by
      have h := hodd 0
      rw [neg_zero] at h
      linarith
    rw [h0, abs_zero]
    positivity
  · exact hpos t ht

/-- A measurable function with stretched exponential decay is integrable against every power. -/
theorem integrable_pow_mul_of_abs_le_exp (hη : 0 < η) (hWm : AEStronglyMeasurable W volume)
    (hW : ∀ t, |W t| ≤ K * exp (-(η * logDampedExponent |t|))) (k : ℕ) :
    Integrable fun t => |t| ^ k * |W t| := by
  refine ((integrable_comp_abs_of_integrableOn_Ioi
    (integrableOn_pow_mul_exp_neg k hη)).const_mul K).mono'
    (((continuous_abs.pow k).aestronglyMeasurable).mul hWm.norm)
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (hW t) (by positivity)

/-- The mass outside `[-T, T]` of a function with stretched exponential decay decays so at half
the rate. -/
theorem exists_setIntegral_abs_gt_le_exp (hη : 0 < η) (hWm : AEStronglyMeasurable W volume)
    (hW : ∀ t, |W t| ≤ K * exp (-(η * logDampedExponent |t|))) :
    ∃ C, 0 < C ∧ ∀ T, 0 ≤ T →
      ∫ t in {t | T < |t|}, |W t| ≤ C * exp (-(η / 2 * logDampedExponent T)) := by
  obtain ⟨C, hC, htail⟩ := exists_integral_Ioi_exp_neg_le hη
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (hW 0)) (exp_pos _)
  refine ⟨2 * (K * C) + 1, by positivity, fun T hT => ?_⟩
  have hint : IntegrableOn (fun r => exp (-(η * logDampedExponent r))) (Ioi 0) := by
    simpa using integrableOn_pow_mul_exp_neg 0 hη
  have hWint : Integrable fun t => |W t| := by
    simpa using integrable_pow_mul_of_abs_le_exp hη hWm hW 0
  calc ∫ t in {t | T < |t|}, |W t|
      ≤ ∫ t in {t | T < |t|}, K * exp (-(η * logDampedExponent |t|)) :=
        setIntegral_mono_on hWint.integrableOn
          ((integrable_comp_abs_of_integrableOn_Ioi hint).const_mul K).integrableOn
          (measurableSet_lt measurable_const continuous_abs.measurable) fun t _ => hW t
    _ = 2 * (K * ∫ r in Ioi T, exp (-(η * logDampedExponent r))) := by
        rw [← integral_indicator (measurableSet_lt measurable_const continuous_abs.measurable)]
        rw [show ({t : ℝ | T < |t|}.indicator fun t => K * exp (-(η * logDampedExponent |t|))) =
          fun t => (Ioi T).indicator (fun r => K * exp (-(η * logDampedExponent r))) |t| from
            funext fun t => rfl]
        rw [integral_comp_abs (f := (Ioi T).indicator fun r =>
          K * exp (-(η * logDampedExponent r))), setIntegral_indicator measurableSet_Ioi,
          Ioi_inter_Ioi, max_eq_right hT, integral_const_mul]
    _ ≤ _ := by
        nlinarith [mul_le_mul_of_nonneg_left (htail T hT) hK,
          exp_pos (-(η / 2 * logDampedExponent T))]

end LatticeDynamics
