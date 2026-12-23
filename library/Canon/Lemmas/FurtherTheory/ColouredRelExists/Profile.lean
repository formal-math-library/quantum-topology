/-
A change of parameter that squares a function at two of its simple zeros.
-/
import Canon.Lemmas.Analysis.ArcInverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Squaring a function at two simple zeros

An interval between two simple zeros of a smooth function has an increasing change of parameter
onto `[0, 1]` which is a multiple of the square of the function near one end and one less that
multiple near the other.

## Main results

* `FurtherTheory.ColouredRelExists.exists_square_profile`: the change of parameter.
* `FurtherTheory.ColouredRelExists.exists_contDiffOn_inverse`: its smooth inverse.
-/

open scoped ContDiff Topology
open Set Filter MeasureTheory

noncomputable section

namespace FurtherTheory.ColouredRelExists

/-- **The profile.**  Between two simple zeros `a < b` of a smooth function `h`, positive just
after `a` and just before `b`, there is a smooth function with positive derivative on `(a, b)`
which is `c h ^ 2` near `a` and `1 - c h ^ 2` near `b`. -/
theorem exists_square_profile {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {a b : ℝ} (hab : a < b)
    (ha : h a = 0) (hb : h b = 0) (ha' : 0 < deriv h a) (hb' : deriv h b < 0) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) :
    ∃ (φ : ℝ → ℝ) (c ε : ℝ), 0 < c ∧ 0 < ε ∧ ε ≤ ε₀ ∧ a + ε < b - ε ∧ ContDiff ℝ ∞ φ ∧
      (∀ t ∈ Ioo a b, 0 < deriv φ t) ∧ (∀ t ∈ Icc a (a + ε), φ t = c * h t ^ 2) ∧
      ∀ t ∈ Icc (b - ε) b, φ t = 1 - c * h t ^ 2 := by
  have hd : Differentiable ℝ h := hh.differentiable (by simp)
  have hdc : ContDiff ℝ ∞ (deriv h) := (contDiff_infty_iff_deriv.1 hh).2
  obtain ⟨r, hr, hra, hrb, hrab, hrε⟩ : ∃ r > 0,
      (∀ t ∈ Icc (a - r) (a + r), 0 < deriv h t) ∧
      (∀ t ∈ Icc (b - r) (b + r), deriv h t < 0) ∧ 4 * r ≤ b - a ∧ r ≤ ε₀ := by
    obtain ⟨r₁, hr₁, h₁⟩ := Metric.mem_nhds_iff.1
      ((hdc.continuous.tendsto a).eventually (eventually_gt_nhds ha'))
    obtain ⟨r₂, hr₂, h₂⟩ := Metric.mem_nhds_iff.1
      ((hdc.continuous.tendsto b).eventually (eventually_lt_nhds hb'))
    set r := min (min (r₁ / 2) (r₂ / 2)) (min ((b - a) / 4) ε₀)
    have h3 : r ≤ r₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have h4 : r ≤ r₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have h5 : r ≤ (b - a) / 4 := (min_le_right _ _).trans (min_le_left _ _)
    refine ⟨r, lt_min (lt_min (half_pos hr₁) (half_pos hr₂)) (lt_min (by linarith) hε₀),
      fun t ht => h₁ ?_, fun t ht => h₂ ?_, by linarith,
      (min_le_right _ _).trans (min_le_right _ _)⟩ <;>
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] <;> constructor <;> linarith [ht.1, ht.2]
  set u : ℝ → ℝ := fun t => 2 * h t * deriv h t with hu
  have hu' : ∀ t, HasDerivAt (fun t => h t ^ 2) (u t) t := fun t =>
    ((hd t).hasDerivAt.pow 2).congr_deriv (by simp [hu])
  have hhpos_a : ∀ t ∈ Ioc a (a + r), 0 < u t := fun t ht => by
    have hm : StrictMonoOn h (Icc a (a + r)) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
      hh.continuous.continuousOn fun s hs => hra s (by
        rw [interior_Icc] at hs
        exact ⟨by linarith [hs.1], hs.2.le⟩)
    have := hm (left_mem_Icc.2 (by linarith)) (Ioc_subset_Icc_self ht) ht.1
    exact mul_pos (mul_pos two_pos (ha ▸ this)) (hra t ⟨by linarith [ht.1], ht.2⟩)
  have hhpos_b : ∀ t ∈ Ico (b - r) b, u t < 0 := fun t ht => by
    have hm : StrictAntiOn h (Icc (b - r) b) := strictAntiOn_of_deriv_neg (convex_Icc _ _)
      hh.continuous.continuousOn fun s hs => hrb s (by
        rw [interior_Icc] at hs
        exact ⟨hs.1.le, by linarith [hs.2]⟩)
    have := hm (Ico_subset_Icc_self ht) (right_mem_Icc.2 (by linarith)) ht.2
    exact mul_neg_of_pos_of_neg (mul_pos two_pos (hb ▸ this))
      (hrb t ⟨ht.1, by linarith [ht.2]⟩)
  -- the derivative
  set st := Real.smoothTransition
  set χa : ℝ → ℝ := fun t => 1 - st ((t - (a + r / 2)) / (r / 2)) with hχa
  set χb : ℝ → ℝ := fun t => st ((t - (b - r)) / (r / 2)) with hχb
  set χm : ℝ → ℝ := fun t => st (t - (a + r / 2)) * st (b - r / 2 - t) with hχm
  set q : ℝ → ℝ := fun t => χa t * u t + χb t * -u t + χm t with hq
  have hstc : ContDiff ℝ ∞ st := Real.smoothTransition.contDiff
  have huc : ContDiff ℝ ∞ u := (contDiff_const.mul hh).mul hdc
  have hqc : ContDiff ℝ ∞ q :=
    (((contDiff_const.sub (hstc.comp (by fun_prop))).mul huc).add
      ((hstc.comp (by fun_prop)).mul huc.neg)).add
        ((hstc.comp (by fun_prop)).mul (hstc.comp (by fun_prop)))
  have hχa0 : ∀ t, a + r ≤ t → χa t = 0 := fun t ht => by
    simp only [hχa, st]
    rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (half_pos hr)]; linarith),
      sub_self]
  have hχa1 : ∀ t, t ≤ a + r / 2 → χa t = 1 := fun t ht => by
    simp only [hχa, st]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (half_pos hr).le), sub_zero]
  have hχb0 : ∀ t, t ≤ b - r → χb t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (half_pos hr).le)
  have hχb1 : ∀ t, b - r / 2 ≤ t → χb t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (half_pos hr)]; linarith)
  have hqa : ∀ t ≤ a + r / 2, q t = u t := fun t ht => by
    simp only [hq, hχm, hχa1 t ht, hχb0 t (by linarith), st]
    rw [Real.smoothTransition.zero_of_nonpos (x := t - (a + r / 2)) (by linarith)]
    ring
  have hqb : ∀ t, b - r / 2 ≤ t → q t = -u t := fun t ht => by
    simp only [hq, hχm, hχa0 t (by linarith), hχb1 t ht, st]
    rw [Real.smoothTransition.zero_of_nonpos (x := b - r / 2 - t) (by linarith)]
    ring
  have hqpos : ∀ t ∈ Ioo a b, 0 < q t := fun t ht => by
    have h1 : 0 ≤ χa t * u t := by
      rcases le_or_gt (a + r) t with h1 | h1
      · simp [hχa0 t h1]
      · refine mul_nonneg ?_ (hhpos_a t ⟨ht.1, h1.le⟩).le
        simp only [hχa, st]
        linarith [Real.smoothTransition.le_one ((t - (a + r / 2)) / (r / 2))]
    have h2 : 0 ≤ χb t * -u t := by
      rcases le_or_gt t (b - r) with h2 | h2
      · simp [hχb0 t h2]
      · exact mul_nonneg (Real.smoothTransition.nonneg _)
          (neg_nonneg.2 (hhpos_b t ⟨h2.le, ht.2⟩).le)
    have h3 : 0 ≤ χm t := mul_nonneg (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.nonneg _)
    rcases le_or_gt t (a + r / 2) with h4 | h4
    · rw [hqa t h4]
      exact hhpos_a t ⟨ht.1, by linarith⟩
    rcases le_or_gt (b - r / 2) t with h5 | h5
    · rw [hqb t h5]
      exact neg_pos.2 (hhpos_b t ⟨by linarith, ht.2⟩)
    have h6 : 0 < χm t := mul_pos (Real.smoothTransition.pos_of_pos (by linarith))
      (Real.smoothTransition.pos_of_pos (by linarith))
    simp only [hq]
    linarith
  -- its integral
  set Φ : ℝ → ℝ := fun t => ∫ s in a..t, q s with hΦ
  have hΦd : ∀ t, HasDerivAt Φ (q t) t := fun t =>
    (hqc.continuous.integral_hasStrictDerivAt a t).hasDerivAt
  have hΦc : ContDiff ℝ ∞ Φ := contDiff_infty_iff_deriv.2
    ⟨fun t => (hΦd t).differentiableAt, by
      rwa [show deriv Φ = q from funext fun t => (hΦd t).deriv]⟩
  have hL : 0 < Φ b := by
    have hm : StrictMonoOn Φ (Icc a b) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
      hΦc.continuous.continuousOn fun t ht => by
        rw [interior_Icc] at ht
        rw [(hΦd t).deriv]
        exact hqpos t ht
    have := hm (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
    simpa [hΦ] using this
  refine ⟨fun t => Φ t / Φ b, (Φ b)⁻¹, r / 2, inv_pos.2 hL, half_pos hr, by linarith,
    by linarith, hΦc.div_const _, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [((hΦd t).div_const _).deriv]
    exact div_pos (hqpos t ht) hL
  · have h1 : Φ t = h t ^ 2 := by
      have h2 : Φ t = ∫ s in a..t, u s := intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le ht.1] at hs
        exact hqa s (hs.2.trans ht.2)
      rw [h2, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hu' s)
        (huc.continuous.intervalIntegrable _ _), ha]
      ring
    simp only [h1, div_eq_inv_mul]
  · have h1 : Φ b - Φ t = h t ^ 2 := by
      rw [hΦ, intervalIntegral.integral_interval_sub_left (hqc.continuous.intervalIntegrable _ _)
        (hqc.continuous.intervalIntegrable _ _),
        intervalIntegral.integral_congr (g := fun s => -u s) fun s hs => by
          rw [uIcc_of_le ht.2] at hs
          exact hqb s (ht.1.trans hs.1),
        intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hu' s) (huc.continuous.intervalIntegrable _ _), hb]
      ring
    simp only [show Φ t = Φ b - h t ^ 2 by linarith]
    field_simp

/-- A smooth function with positive derivative between `a` and `b` and the values `0` and `1`
there has a smooth inverse on `(0, 1)`. -/
theorem exists_contDiffOn_inverse {φ : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hφ : ContDiff ℝ ∞ φ)
    (hpos : ∀ t ∈ Ioo a b, 0 < deriv φ t) (ha : φ a = 0) (hb : φ b = 1) :
    ∃ ψ : ℝ → ℝ, ContDiffOn ℝ ∞ ψ (Ioo 0 1) ∧ (∀ s ∈ Ioo (0 : ℝ) 1, ψ s ∈ Ioo a b ∧ φ (ψ s) = s) ∧
      ∀ t ∈ Ioo a b, φ t ∈ Ioo (0 : ℝ) 1 ∧ ψ (φ t) = t := by
  have hmono : StrictMonoOn φ (Icc a b) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    hφ.continuous.continuousOn (by rwa [interior_Icc])
  have hmem : ∀ t ∈ Ioo a b, φ t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨ha ▸ hmono (left_mem_Icc.2 hab.le) (Ioo_subset_Icc_self ht) ht.1,
      hb ▸ hmono (Ioo_subset_Icc_self ht) (right_mem_Icc.2 hab.le) ht.2⟩
  have himg : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo a b, φ t = s := fun s hs =>
    intermediate_value_Ioo hab.le hφ.continuous.continuousOn (ha.symm ▸ hb.symm ▸ hs)
  choose! ψ hψm hψe using himg
  have hinv : ∀ t ∈ Ioo a b, ψ (φ t) = t := fun t ht =>
    hmono.injOn (Ioo_subset_Icc_self (hψm _ (hmem t ht))) (Ioo_subset_Icc_self ht)
      (hψe _ (hmem t ht))
  refine ⟨ψ, fun s hs => ?_, fun s hs => ⟨hψm s hs, hψe s hs⟩, fun t ht => ⟨hmem t ht, hinv t ht⟩⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ioo a b, φ t = s := ⟨_, hψm s hs, hψe s hs⟩
  obtain ⟨ε, hε, V, hV, χ, hχ, hχinv⟩ :=
    IsotopyExtension.exists_local_inverse_of_deriv_ne_zero hφ (hpos t ht).ne'
  obtain ⟨ε', hε', hsub⟩ := Metric.mem_nhds_iff.1
    (inter_mem (Ioo_mem_nhds ht.1 ht.2) (Metric.ball_mem_nhds t hε))
  have hlo : t - ε' / 2 ∈ Metric.ball t ε' := by
    simp [abs_of_pos hε', half_lt_self hε']
  have hhi : t + ε' / 2 ∈ Metric.ball t ε' := by
    simp [abs_of_pos hε', half_lt_self hε']
  have hnhds : Ioo (φ (t - ε' / 2)) (φ (t + ε' / 2)) ∈ 𝓝 (φ t) := by
    refine Ioo_mem_nhds (hmono (Ioo_subset_Icc_self (hsub hlo).1) (Ioo_subset_Icc_self ht)
      (by linarith)) (hmono (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self (hsub hhi).1)
      (by linarith))
  have hev : ψ =ᶠ[𝓝 (φ t)] χ := by
    filter_upwards [hnhds] with s hs'
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Ioo (by linarith) hφ.continuous.continuousOn hs'
    have hxb : x ∈ Metric.ball t ε' := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    obtain ⟨hxI, hxε⟩ := hsub hxb
    rw [Metric.mem_ball, Real.dist_eq] at hxε
    rw [hinv x hxI, (hχinv x hxε).2]
  have hχt : ContDiffAt ℝ ∞ χ (φ t) :=
    hχ.contDiffAt (hV.mem_nhds (hχinv t (by simpa using hε)).1)
  exact (hχt.congr_of_eventuallyEq hev).contDiffWithinAt

end FurtherTheory.ColouredRelExists
