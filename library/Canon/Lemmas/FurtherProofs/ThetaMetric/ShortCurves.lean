/-
Derivatives at a point from derivatives along short curves to it.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Derivatives from short curves

A continuous function on a subspace `R` of a normed space is known to have derivatives along smooth
curves in a dense part of `R`, and the points of this part near `a` are joined to `a` by curves
whose speed is bounded by the distance.  Then the function is differentiable at `a` within `R`.

## Main results

* `ThetaMetric.isLittleO_of_shortCurves`: the derivative within `R`.
* `ThetaMetric.hasFDerivAt_comp_of_isLittleO`: the derivative along families in `R`.
-/

open Filter Topology Set Asymptotics
open scoped ContDiff

namespace ThetaMetric

variable {R E : Type*} [TopologicalSpace R] [NormedAddCommGroup E] [NormedSpace ℝ E] {v : R → E}
  {U : R → ℝ} {θ : R → E →L[ℝ] ℝ} {a : R} {I : Set R} {C : ℝ}

/-- **Derivatives from short curves.** -/
theorem isLittleO_of_shortCurves (hv : IsInducing v) (hU : ∀ᶠ b in 𝓝 a, ContinuousAt U b)
    (hθ : ContinuousAt θ a) (hI : Dense I)
    (hc : ∀ᶠ b in 𝓝 a, b ∈ I → ∃ c : ℝ → R, c 0 = a ∧ c 1 = b ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      (t ≠ 0 → c t ∈ I) ∧ ContDiffAt ℝ ∞ (v ∘ c) t ∧ ‖deriv (v ∘ c) t‖ ≤ C * ‖v b - v a‖)
    (hd : ∀ᶠ b in 𝓝 a, ∀ (c : ℝ → R) t, c t = b → (∀ᶠ s in 𝓝 t, c s ∈ I) →
      ContDiffAt ℝ ∞ (v ∘ c) t → HasDerivAt (U ∘ c) (θ b (deriv (v ∘ c) t)) t) :
    (fun b => U b - U a - θ a (v b - v a)) =o[𝓝 a] fun b => v b - v a := by
  refine isLittleO_iff.2 fun ε hε => ?_
  have hC : 0 < |C| + 1 := by positivity
  have hθ' : ∀ᶠ b in 𝓝 a, ‖θ b - θ a‖ < ε / (|C| + 1) :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hθ.tendsto).eventually_lt_const (by positivity)
  have h0 := (hU.and hd).and hθ'
  rw [hv.nhds_eq_comap, Metric.nhds_basis_ball.comap _ |>.eventually_iff] at h0
  obtain ⟨δ, hδ, hS⟩ := h0
  have hva : ∀ r > 0, ∀ᶠ b in 𝓝 a, ‖v b - v a‖ < r := fun r hr =>
    (tendsto_iff_norm_sub_tendsto_zero.1 (hv.continuous.tendsto a)).eventually_lt_const hr
  have key : ∀ᶠ b in 𝓝 a, b ∈ I → ‖U b - U a - θ a (v b - v a)‖ ≤ ε * ‖v b - v a‖ := by
    filter_upwards [hc, hva (δ / (|C| + 1)) (by positivity)] with b h1 h2 hb
    obtain ⟨c, hc0, hc1, hc⟩ := h1 hb
    have h3 : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv (v ∘ c) t‖ ≤ |C| * ‖v b - v a‖ := fun t ht =>
      (hc t ht).2.2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
    have h4 : ∀ t ∈ Icc (0 : ℝ) 1, v (c t) ∈ Metric.ball (v a) δ := fun t ht => by
      have h5 : ‖v (c t) - v (c 0)‖ ≤ |C| * ‖v b - v a‖ * (t - 0) :=
        norm_image_sub_le_of_norm_deriv_le_segment' (f := v ∘ c) (fun t ht =>
          ((hc t ht).2.1.differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt)
          (fun t ht => h3 t (Ico_subset_Icc_self ht)) t ht
      rw [sub_zero, hc0] at h5
      rw [lt_div_iff₀' hC] at h2
      rw [mem_ball_iff_norm]
      nlinarith [mul_le_of_le_one_right (mul_nonneg (abs_nonneg C) (norm_nonneg (v b - v a))) ht.2,
        norm_nonneg (v b - v a)]
    have h5 : ContinuousOn (fun t => U (c t) - θ a (v (c t))) (Icc 0 1) := fun t ht => by
      have h6 : ContinuousAt c t := hv.continuousAt_iff.2 (hc t ht).2.1.continuousAt
      exact (((hS (h4 t ht)).1.1.comp h6).sub ((θ a).continuous.continuousAt.comp
        (hc t ht).2.1.continuousAt)).continuousWithinAt
    have h6 : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t => U (c t) - θ a (v (c t)))
        (θ (c t) (deriv (v ∘ c) t) - θ a (deriv (v ∘ c) t)) t := fun t ht => by
      have ht' := Ioo_subset_Icc_self ht
      refine ((hS (h4 t ht')).1.2 c t rfl ?_ (hc t ht').2.1).sub
        ((θ a).hasFDerivAt.comp_hasDerivAt t
          ((hc t ht').2.1.differentiableAt (by simp)).hasDerivAt)
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        using (hc s (Ioo_subset_Icc_self hs)).1 hs.1.ne'
    obtain ⟨t, ht, h7⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one h5 h6
    have ht' := Ioo_subset_Icc_self ht
    have h8 : U b - U a - θ a (v b - v a) = (θ (c t) - θ a) (deriv (v ∘ c) t) := by
      rw [_root_.sub_apply, h7, hc0, hc1, map_sub]
      ring
    rw [h8]
    refine ((θ (c t) - θ a).le_opNorm _).trans ((mul_le_mul (hS (h4 t ht')).2.le (h3 t ht')
      (norm_nonneg _) (by positivity)).trans ?_)
    rw [← mul_assoc, div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (div_le_of_le_mul₀ hC.le hε.le
      (mul_le_mul_of_nonneg_left (by linarith) hε.le)) (norm_nonneg _)
  filter_upwards [key.eventually_nhds, hU] with b h1 h2
  by_contra h3
  rw [not_le] at h3
  have h4 : ∀ᶠ b in 𝓝 b, ε * ‖v b - v a‖ < ‖U b - U a - θ a (v b - v a)‖ :=
    (continuousAt_const.mul (hv.continuous.continuousAt.sub continuousAt_const).norm).eventually_lt
      ((h2.sub continuousAt_const).sub ((θ a).continuous.continuousAt.comp
        (hv.continuous.continuousAt.sub continuousAt_const))).norm h3
  obtain ⟨b', hb', h5, h6⟩ :=
    ((mem_closure_iff_frequently.1 (hI b)).and_eventually (h1.and h4)).exists
  exact absurd (h5 hb') (not_le.2 h6)

/-- The derivative along a family of points. -/
theorem hasFDerivAt_comp_of_isLittleO {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (hv : IsInducing v) {A : E →L[ℝ] ℝ}
    (h : (fun b => U b - U a - A (v b - v a)) =o[𝓝 a] fun b => v b - v a) {f : T → R} {t : T}
    (ht : f t = a) {f' : T →L[ℝ] E} (hf : HasFDerivAt (v ∘ f) f' t) :
    HasFDerivAt (U ∘ f) (A ∘L f') t := by
  subst ht
  have h1 := h.comp_tendsto (hv.continuousAt_iff.2 hf.continuousAt).tendsto
  have h2 := (A.isBigO_comp _ _).trans_isLittleO (hasFDerivAt_iff_isLittleO.1 hf)
  refine hasFDerivAt_iff_isLittleO.2 (((h1.trans_isBigO hf.isBigO_sub).add h2).congr_left
    fun s => ?_)
  simp only [Function.comp_apply, map_sub, ContinuousLinearMap.comp_apply]
  ring

end ThetaMetric
