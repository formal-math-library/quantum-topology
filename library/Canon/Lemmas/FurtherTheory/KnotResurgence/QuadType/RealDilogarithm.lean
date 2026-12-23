/-
The Bloch–Wigner function on the real line.
-/
import Canon.Lemmas.Dilogarithm.Deriv
import Canon.Skein.Cluster.FockGoncharov.Polygon
import Mathlib.Analysis.SpecialFunctions.Integrability.LogMeromorphic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Bloch–Wigner function on the real line

It vanishes there, on the cut of the dilogarithm too.

## Main result

* `FurtherTheory.QuadType.blochWigner_ofReal`
-/

noncomputable section

open MeasureTheory
open scoped Real

namespace FurtherTheory.QuadType

/-- The integrand of the dilogarithm is integrable at the points of the cut. -/
theorem intervalIntegrable_cut {x : ℝ} (hx : 1 < x) :
    IntervalIntegrable (fun t : ℝ => Complex.log (1 - t * x) / t) volume 0 1 := by
  have hx0 : 0 < x := one_pos.trans hx
  have hc : (0 : ℝ) < 1 / (2 * x) := by positivity
  have hc1 : 1 / (2 * x) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  refine IntervalIntegrable.trans (b := 1 / (2 * x)) ?_ ?_
  · have h := ((Complex.intervalIntegrable_dilog_integrand (z := 1 / 2)
      (by norm_num [Complex.mem_slitPlane_iff])).comp_mul_left (c := 2 * x)).const_mul (2 * x : ℂ)
    rw [zero_div] at h
    refine h.congr fun t _ => ?_
    have h1 : (2 * x : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 * x ≠ 0)
    push_cast
    rw [← mul_div_assoc, mul_div_mul_left _ _ h1]
    ring_nf
  · have hl : IntervalIntegrable (fun t : ℝ => Complex.log (1 - t * x)) volume (1 / (2 * x)) 1 := by
      have h1 : IntervalIntegrable (fun t : ℝ => Real.log ‖1 - t * x‖) volume (1 / (2 * x)) 1 :=
        MeromorphicOn.intervalIntegrable_log_norm fun t _ => by fun_prop
      have h2 : IntervalIntegrable (fun t : ℝ => (1 - t * x : ℂ).arg) volume (1 / (2 * x)) 1 :=
        (intervalIntegrable_const (c := π)).mono_fun'
          (by fun_prop : Measurable fun t : ℝ => (1 - t * x : ℂ).arg).aestronglyMeasurable
          (.of_forall fun t => Complex.abs_arg_le_pi _)
      refine (IntervalIntegrable.add (f := fun t : ℝ => (Real.log ‖1 - t * x‖ : ℂ))
        ⟨h1.1.ofReal, h1.2.ofReal⟩ (IntervalIntegrable.mul_const
          (f := fun t : ℝ => ((1 - t * x : ℂ).arg : ℂ)) ⟨h2.1.ofReal, h2.2.ofReal⟩
            Complex.I)).congr fun t _ => ?_
      rw [Complex.log]
      norm_cast
    simp only [div_eq_mul_inv]
    refine hl.mul_continuousOn (continuousOn_of_forall_continuousAt fun t ht => ?_)
    rw [Set.uIcc_of_le hc1] at ht
    exact Complex.continuous_ofReal.continuousAt.inv₀ (by exact_mod_cast (hc.trans_le ht.1).ne')

/-- **The Bloch–Wigner function vanishes on the real line.** -/
theorem blochWigner_ofReal (x : ℝ) : Complex.blochWigner x = 0 := by
  have e (t : ℝ) : (1 - t * x : ℂ) = ((1 - t * x : ℝ) : ℂ) := by push_cast; rfl
  rcases le_or_gt x 1 with hx | hx
  · have hc : ∫ t in (0 : ℝ)..1, Complex.log (1 - t * x) / t =
        ∫ t in (0 : ℝ)..1, ((Real.log (1 - t * x) / t : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      show _ / _ = _
      rw [Complex.ofReal_div, e, Complex.ofReal_log]
      nlinarith [mul_nonneg ht.1 (sub_nonneg.2 hx), ht.2]
    rw [Complex.blochWigner, Complex.dilog, hc, intervalIntegral.integral_ofReal,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.arg_ofReal_of_nonneg (sub_nonneg.2 hx)]
    simp
  · have hx0 : 0 < x := one_pos.trans hx
    have hi := intervalIntegrable_cut hx
    have h := Complex.imCLM.intervalIntegral_comp_comm hi
    have hi' : IntervalIntegrable (fun t : ℝ => (1 - t * x : ℂ).arg / t) volume 0 1 :=
      ⟨by simpa [IntegrableOn, Complex.log_im] using hi.1.im, by simp⟩
    simp only [Complex.imCLM_apply, Complex.div_ofReal_im, Complex.log_im] at h
    have hx1 : 1 / x ≤ 1 := (div_le_one hx0).2 hx.le
    have hm : 1 / x ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le zero_le_one]
      exact ⟨by positivity, hx1⟩
    have h0 : ∫ t in (0 : ℝ)..(1 / x), (1 - t * x : ℂ).arg / t = 0 := by
      refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le (by positivity)] at ht
      show _ / _ = _
      rw [e, Complex.arg_ofReal_of_nonneg (sub_nonneg.2 ((le_div_iff₀ hx0).1 ht.2)), zero_div]
    have h1 : ∫ t in (1 / x)..1, (1 - t * x : ℂ).arg / t = ∫ t in (1 / x)..1, π * (1 / t) := by
      refine intervalIntegral.integral_congr_ae (.of_forall fun t ht => ?_)
      rw [Set.uIoc_of_le hx1] at ht
      rw [e, Complex.arg_ofReal_of_neg (sub_neg.2 ((div_lt_iff₀ hx0).1 ht.1)), mul_one_div]
    rw [Complex.blochWigner, Complex.dilog, Complex.neg_im, ← h,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hi'.mono_set (Set.uIcc_subset_uIcc_left hm)) (hi'.mono_set (Set.uIcc_subset_uIcc_right hm)),
      h0, h1, intervalIntegral.integral_const_mul, integral_one_div_of_pos (by positivity) one_pos,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.arg_ofReal_of_neg (sub_neg.2 hx),
      Complex.norm_real, Real.norm_of_nonneg hx0.le, one_div_one_div]
    ring

end FurtherTheory.QuadType

end
