/-
The equation `k' + a k = h` for smooth functions with compact support on the line.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The equation `k' + a k = h` on the line

For a number `a` that is not zero the equation `k' + a k = h` has a smooth solution with compact
support for each smooth function `h` with compact support, up to an error that is small in `L²`.

## Main results

* `SingularInstanton.TrivialConnection.exists_hasDerivAt_sub`: the solutions.
-/

open scoped ContDiff Topology
open MeasureTheory Filter

noncomputable section

namespace SingularInstanton.TrivialConnection

/-- The smooth functions on the line with compact support as a vector space. -/
def lineTest : Submodule ℝ (ℝ → ℝ) where
  carrier := {h | ContDiff ℝ ∞ h ∧ HasCompactSupport h}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' c _ hf := ⟨contDiff_const.smul hf.1, hf.2.smul_left (f := fun _ => c)⟩

/-- A smooth function with compact support and integral zero is the derivative of one. -/
theorem exists_hasDerivAt_of_integral_eq_zero {F : ℝ → ℝ} (hF : F ∈ lineTest)
    (h0 : ∫ t, F t = 0) : ∃ Φ ∈ lineTest, ∀ t, HasDerivAt Φ (F t) t := by
  obtain ⟨R, hR⟩ := hF.2.isCompact.isBounded.subset_closedBall 0
  have hz : ∀ t, R < |t| → F t = 0 := fun t ht => image_eq_zero_of_notMem_tsupport fun h => by
    have h1 := mem_closedBall_zero_iff.1 (hR h)
    rw [Real.norm_eq_abs] at h1
    exact absurd h1 (not_le.2 ht)
  have hd : ∀ t, HasDerivAt (fun t => ∫ s in (-(|R| + 1))..t, F s) (F t) t := fun t =>
    (hF.1.continuous.integral_hasStrictDerivAt _ t).hasDerivAt
  refine ⟨_, ⟨contDiff_infty_iff_deriv.2 ⟨fun t => (hd t).differentiableAt, ?_⟩,
    HasCompactSupport.intro (isCompact_Icc (a := -(|R| + 1)) (b := |R| + 1)) fun t ht => ?_⟩, hd⟩
  · rw [show deriv (fun t => ∫ s in (-(|R| + 1))..t, F s) = F from funext fun t => (hd t).deriv]
    exact hF.1
  · have hR1 := le_abs_self R
    have hR2 := abs_nonneg R
    rcases lt_or_ge t (-(|R| + 1)) with h | h
    · refine (intervalIntegral.integral_congr fun s hs => ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_ge h.le] at hs
      exact hz s (by rw [abs_of_nonpos (by linarith [hs.2])]; linarith [hs.2])
    · have h1 : |R| + 1 < t := not_le.1 fun h2 => ht ⟨h, h2⟩
      refine (intervalIntegral.integral_eq_integral_of_support_subset fun s hs => ?_).trans h0
      have h2 : |s| ≤ R := not_lt.1 fun h => hs (hz s h)
      exact ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩

/-- There are smooth functions with compact support and a given integral against `exp(a t)` that are
small in `L²`. -/
theorem exists_integral_exp_mul_eq {a : ℝ} (ha : a ≠ 0) (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η ∈ lineTest, ∫ t, Real.exp (a * t) * η t = c ∧ ∫ t, η t ^ 2 < δ := by
  let β : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hc : Continuous fun t => Real.exp (a * t) * β t :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul β.continuous
  have hB : 0 < ∫ t, Real.exp (a * t) * β t :=
    hc.integral_pos_of_hasCompactSupport_nonneg_nonzero β.hasCompactSupport.mul_left
      (fun t => mul_nonneg (Real.exp_pos _).le β.nonneg) (x := 0)
      (mul_pos (Real.exp_pos _) (β.pos_of_mem_ball (by simp [β]))).ne'
  set B := ∫ t, Real.exp (a * t) * β t
  set K := (c / B) ^ 2 * ∫ t, β t ^ 2
  have hK : 0 ≤ K := mul_nonneg (sq_nonneg _) (integral_nonneg fun t => sq_nonneg _)
  set T := Real.log ((K + 1) / δ) / (2 * a)
  have hT : Real.exp (-(a * T)) ^ 2 = δ / (K + 1) := by
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -(a * T) = -Real.log ((K + 1) / δ) by
      simp only [T]; push_cast; field_simp, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  refine ⟨fun t => c / B * Real.exp (-(a * T)) * β (t - T), ⟨contDiff_const.mul
    (β.contDiff.comp (contDiff_id.sub contDiff_const)), ?_⟩, ?_, ?_⟩
  · exact (β.hasCompactSupport.comp_homeomorph (Homeomorph.subRight T)).mul_left
  · have h1 := (integral_sub_right_eq_self (μ := volume)
      (fun t => c / B * (Real.exp (a * t) * β t)) T).trans (integral_const_mul _ _)
    rw [div_mul_cancel₀ c hB.ne'] at h1
    refine Eq.trans ?_ h1
    refine integral_congr_ae (.of_forall fun t => ?_)
    show Real.exp (a * t) * (c / B * Real.exp (-(a * T)) * β (t - T)) =
      c / B * (Real.exp (a * (t - T)) * β (t - T))
    rw [show a * (t - T) = a * t + -(a * T) by ring, Real.exp_add]
    ring
  · have h1 := (integral_sub_right_eq_self (μ := volume) (fun t => (c / B) ^ 2 * β t ^ 2) T).trans
      (integral_const_mul _ _)
    calc ∫ t, (c / B * Real.exp (-(a * T)) * β (t - T)) ^ 2
        = Real.exp (-(a * T)) ^ 2 * K := by
          rw [show K = _ from h1.symm, ← integral_const_mul]
          exact integral_congr_ae (.of_forall fun t => by ring)
      _ < δ := by
          rw [hT, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith

/-- The equation `k' + a k = h` has solutions with compact support up to small errors. -/
theorem exists_hasDerivAt_sub {a : ℝ} (ha : a ≠ 0) {h : ℝ → ℝ} (hh : h ∈ lineTest) {δ : ℝ}
    (hδ : 0 < δ) : ∃ k ∈ lineTest, ∃ η ∈ lineTest, (∀ t, HasDerivAt k (h t - η t - a * k t) t) ∧
      ∫ t, η t ^ 2 < δ := by
  obtain ⟨η, hη, h1, h2⟩ := exists_integral_exp_mul_eq ha (∫ t, Real.exp (a * t) * h t) hδ
  have hm : ∀ (b : ℝ) {f : ℝ → ℝ}, f ∈ lineTest → (fun t => Real.exp (b * t) * f t) ∈ lineTest :=
    fun b f hf => ⟨(Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul hf.1,
      hf.2.mul_left⟩
  have hi : ∀ {f : ℝ → ℝ}, f ∈ lineTest → Integrable f := fun hf =>
    hf.1.continuous.integrable_of_hasCompactSupport hf.2
  obtain ⟨Φ, hΦ, h3⟩ := exists_hasDerivAt_of_integral_eq_zero
    (lineTest.sub_mem (hm a hh) (hm a hη)) (by
      refine (integral_sub (hi (hm a hh)) (hi (hm a hη))).trans ?_
      rw [h1, sub_self])
  refine ⟨_, hm (-a) hΦ, η, hη, fun t => ?_, h2⟩
  have h4 : HasDerivAt (fun t => Real.exp (-a * t)) (Real.exp (-a * t) * -a) t := by
    simpa using ((hasDerivAt_id t).const_mul (-a)).exp
  refine (h4.mul (h3 t)).congr_deriv ?_
  have h5 : Real.exp (-a * t) * Real.exp (a * t) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  simp only [Pi.sub_apply]
  linear_combination (h t - η t) * h5

end SingularInstanton.TrivialConnection
