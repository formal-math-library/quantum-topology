/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ConformalNet.Axioms
import Canon.Lemmas.FurtherNotions.FockNet.HalfDensity
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Half-densities depend continuously on the embedding

When embeddings of intervals converge with their derivatives, the adjoints of the isometries of
half-densities converge at every half-density.

## Main results

* `FurtherNotions.FockNet.tendsto_adjoint_halfDensity`: continuity in the embedding.
-/

open ConformalNet Filter MeasureTheory Topology
open scoped InnerProductSpace

noncomputable section

namespace FurtherNotions.FockNet

variable {I J : Interval}

/-- Along a convergent sequence of embeddings the points and the derivatives converge, and the
derivatives are bounded. -/
theorem tendsto_line {f : ℕ → Interval.Emb I J} {g : Interval.Emb I J}
    (h : Interval.Emb.TendstoSmooth f g) :
    (∀ x ∈ I.carrier, Tendsto (fun n => line (f n) x) atTop (𝓝 (line g x))) ∧
      (∀ x ∈ I.carrier, Tendsto (fun n => slope (f n) x) atTop (𝓝 (slope g x))) ∧
        ∃ M, (∀ x ∈ I.carrier, |slope g x| ≤ M) ∧
          ∀ᶠ n in atTop, ∀ x ∈ I.carrier, |slope (f n) x| ≤ M := by
  obtain ⟨F, G, hF, hG, hFf, hGg, hu⟩ := h
  have h0 := hu 0
  have h1 := hu 1
  simp only [iteratedDeriv_zero, iteratedDeriv_one] at h0 h1
  have hs : ∀ n, ∀ x ∈ I.carrier, slope (f n) x = deriv (F n) x := fun n x hx =>
    (slope_eq (hF n) (hFf n) hx).2
  have hsg : ∀ x ∈ I.carrier, slope g x = deriv G x := fun x hx => (slope_eq hG hGg hx).2
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have := h0.tendsto_at hx
    rw [hGg ⟨x, hx⟩, ← line_apply] at this
    exact this.congr fun n => (hFf n ⟨x, hx⟩).trans (line_apply (f n) ⟨x, hx⟩).symm
  · rw [hsg x hx]
    exact (h1.tendsto_at hx).congr fun n => (hs n x hx).symm
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_slope g)
    refine ⟨M + 1, fun x hx => (hM x hx).trans (le_add_of_nonneg_right zero_le_one), ?_⟩
    refine (Metric.tendstoUniformlyOn_iff.1 h1 1 one_pos).mono fun n hn x hx => ?_
    have h2 := hn x hx
    rw [← hsg x hx, ← hs n x hx, Real.dist_eq, abs_sub_comm] at h2
    have h3 := abs_sub_abs_le_abs_sub (slope (f n) x) (slope g x)
    have h4 : |slope g x| ≤ M := hM x hx
    linarith

/-- The restrictions of a bounded continuous function converge. -/
theorem tendsto_pull_toLp {f : ℕ → Interval.Emb I J} {g : Interval.Emb I J}
    (h : Interval.Emb.TendstoSmooth f g) (c : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n => pull (f n) (c.toLp 2 (volume.restrict (Set.Ioo J.lo J.hi)) ℝ)) atTop
      (𝓝 (pull g (c.toLp 2 (volume.restrict (Set.Ioo J.lo J.hi)) ℝ))) := by
  obtain ⟨h0, h1, M, hMg, hMf⟩ := tendsto_line h
  set k : Square J := c.toLp 2 (volume.restrict (Set.Ioo J.lo J.hi)) ℝ with hk
  have hp : ∀ φ : Interval.Emb I J, pull φ k =ᵐ[volume.restrict (Set.Ioo I.lo I.hi)]
      pullFun φ c := fun φ =>
    (coeFn_pull φ k).trans (pullFun_congr φ (BoundedContinuousFunction.coeFn_toLp 2 _ ℝ c))
  have hu : ∀ᵐ x ∂volume.restrict (Set.Ioo I.lo I.hi), ∀ n,
      (pull (f n) k - pull g k) x = pullFun (f n) c x - pullFun g c x := ae_all_iff.2 fun n => by
    filter_upwards [Lp.coeFn_sub (pull (f n) k) (pull g k), hp (f n), hp g] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hb : ∀ (φ : Interval.Emb I J) (x : ℝ), |slope φ x| ≤ M → |pullFun φ c x| ≤ √M * ‖c‖ :=
    fun φ x hx => by
      rw [pullFun, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul (Real.sqrt_le_sqrt hx) (c.norm_coe_le_norm _) (abs_nonneg _)
        (Real.sqrt_nonneg _)
  have hlim : Tendsto (fun n => ⟪pull (f n) k - pull g k, pull (f n) k - pull g k⟫_ℝ) atTop
      (𝓝 0) := by
    simp only [L2.inner_def]
    rw [← integral_zero ℝ ℝ (μ := volume.restrict (Set.Ioo I.lo I.hi))]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => (√M * ‖c‖ + √M * ‖c‖) * (√M * ‖c‖ + √M * ‖c‖))
      (Eventually.of_forall fun n => ?_) ?_ (integrable_const _) ?_
    · exact (Lp.aestronglyMeasurable _).inner (Lp.aestronglyMeasurable _)
    · refine hMf.mono fun n hn => ?_
      filter_upwards [hu, (ae_Ioo_iff I).2 (Eventually.of_forall fun x hx => hx)] with x hx hxI
      rw [hx n]
      exact (norm_inner_le_norm _ _).trans (mul_self_le_mul_self (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add (hb (f n) x (hn x hxI)) (hb g x (hMg x hxI)))))
    · filter_upwards [hu, (ae_Ioo_iff I).2 (Eventually.of_forall fun x hx => hx)] with x hx hxI
      have ht : Tendsto (fun n => pullFun (f n) c x) atTop (𝓝 (pullFun g c x)) :=
        (h1 x hxI).abs.sqrt.mul ((c.continuous.tendsto _).comp (h0 x hxI))
      have h2 := ht.sub_const (pullFun g c x)
      simpa only [hx, sub_self, inner_zero_left] using h2.inner h2
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have := hlim.sqrt
  simpa [real_inner_self_eq_norm_sq] using this

/-- **Half-densities depend continuously on the embedding.** -/
theorem tendsto_adjoint_halfDensity {f : ℕ → Interval.Emb I J} {g : Interval.Emb I J}
    (h : Interval.Emb.TendstoSmooth f g) (k : Square J) :
    Tendsto (fun n => ContinuousLinearMap.adjoint (halfDensity (f n)).toContinuousLinearMap k)
      atTop (𝓝 (ContinuousLinearMap.adjoint (halfDensity g).toContinuousLinearMap k)) := by
  simp only [adjoint_halfDensity]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨c, hc⟩ := (BoundedContinuousFunction.toLp_denseRange ℝ
    (volume.restrict (Set.Ioo J.lo J.hi)) ℝ (p := 2) (by norm_num)).exists_dist_lt k
      (div_pos hε zero_lt_three)
  refine (Metric.tendsto_nhds.1 (tendsto_pull_toLp h c) _ (div_pos hε zero_lt_three)).mono
    fun n hn => ?_
  have hle : ∀ (φ : Interval.Emb I J) (u v : Square J), dist (pull φ u) (pull φ v) ≤ dist u v :=
    fun φ u v => by rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact norm_pull_le φ _
  have h4 := dist_triangle4 (pull (f n) k) (pull (f n) (c.toLp 2 _ ℝ)) (pull g (c.toLp 2 _ ℝ))
    (pull g k)
  have h5 := hle (f n) k (c.toLp 2 _ ℝ)
  have h6 := hle g (c.toLp 2 _ ℝ) k
  rw [dist_comm _ k] at h6
  linarith

end FurtherNotions.FockNet
