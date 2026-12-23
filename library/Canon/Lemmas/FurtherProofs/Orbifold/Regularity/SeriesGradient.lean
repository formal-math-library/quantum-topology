/-
First derivatives of series of smooth sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.FormOrder
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.LocalSeries
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.OrderSize

/-!
# First derivatives term by term

A series of smooth sections is differentiated term by term if the sections and their first
derivatives have summable bounds near the point.

## Main results

* `FurtherProofs.InstantonKnot.exists_contMDiff_mem`: the inverse of a chart as a map of the whole
  space.
* `FurtherProofs.Orbifold.MetricBundle.hasSum_gradient`: derivatives term by term.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold Filter

noncomputable section

namespace FurtherProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

namespace InstantonKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I) in
/-- A smooth map of the model space to an open set which is near a point the inverse of the
chart. -/
theorem exists_contMDiff_mem {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) :
    ∃ θ : E → M, ContMDiff 𝓘(ℝ, E) I ∞ θ ∧ (∀ y, θ y ∈ U) ∧
      ∀ᶠ y in 𝓝 x, θ (extChartAt I x y) = y := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 ((continuousOn_extChartAt_symm (I := I)
    x).isOpen_inter_preimage (isOpen_extChartAt_target x) hU) (extChartAt I x x)
      ⟨mem_extChartAt_target x, by rwa [mem_preimage, extChartAt_to_inv]⟩
  obtain ⟨κ, hκ, hκr, hκ0, -⟩ := exists_contDiff_mem_ball (extChartAt I x x) hr
  refine ⟨fun y => (extChartAt I x).symm (κ y), fun y => ((contMDiffOn_extChartAt_symm
    x).contMDiffAt ((isOpen_extChartAt_target x).mem_nhds (hrU (hκr y)).1)).comp y
      hκ.contMDiff.contMDiffAt, fun y => (hrU (hκr y)).2, ?_⟩
  filter_upwards [(continuousAt_extChartAt (I := I) x).eventually hκ0,
    extChartAt_source_mem_nhds (I := I) x] with y hy hy'
  rw [hy, id, (extChartAt I x).left_inv hy']

variable {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V}

/-- **First derivatives term by term** over a manifold. -/
theorem MetricBundle.hasSum_gradient {u : ℕ → M → V} (hu : ∀ i, F.IsSmooth (u i)) {x : M}
    {c : ℕ → ℝ≥0∞} (hc : ∑' i, c i ≠ ⊤) (h : ∀ᶠ y in 𝓝 x, ∀ i, F.orderSize 1 (u i) y ≤ c i) :
    HasSum (fun i => F.gradient (u i) x) (F.gradient (fun y => ∑' i, u i y) x) := by
  set k := T.index x
  obtain ⟨θ, hθ, hθk, hθx⟩ := exists_contMDiff_mem I (T.isOpen_source k) (T.mem_source_index x)
  set φ := extChartAt I x
  set G : ℕ → E → V := fun i y => F.read k (u i) (θ y)
  have hG (i : ℕ) : ContDiff ℝ ∞ (G i) := contMDiff_iff_contDiff.1 fun y =>
    ((hu i k).contMDiffAt ((T.isOpen_source k).mem_nhds (hθk y))).comp y hθ.contMDiffAt
  -- the derivatives in the chart
  obtain ⟨C, hC⟩ := F.exists_enorm_iteratedFDeriv_read_comp_le (k := k) hθ
    (isCompact_closedBall (φ x) 1) (fun y _ => hθk y) 1
  obtain ⟨ρ, hρ, hρθ⟩ := Metric.eventually_nhds_iff_ball.1
    ((hθ.continuous.tendsto' (φ x) x hθx.self_of_nhds).eventually h)
  have hle (i : ℕ) (y : E) (hy : y ∈ Metric.ball (φ x) (min 1 ρ)) :
      ‖fderiv ℝ (G i) y‖ ≤ C * (c i).toReal := by
    have h1 := (hC _ (hu i) y (Metric.ball_subset_closedBall (Metric.ball_subset_ball
      (min_le_left _ _) hy)) 1 le_rfl).trans (mul_le_mul' le_rfl
        (hρθ y (Metric.ball_subset_ball (min_le_right _ _) hy) i))
    rw [← ENNReal.coe_toNNReal (ENNReal.ne_top_of_tsum_ne_top hc i), ← ENNReal.coe_mul,
      enorm_le_coe] at h1
    exact (norm_iteratedFDeriv_one (𝕜 := ℝ) (f := G i)).symm.trans_le h1
  have hs : Summable fun i => C * (c i).toReal := (ENNReal.summable_toReal hc).mul_left _
  have h0 : φ x ∈ Metric.ball (φ x) (min 1 ρ) := Metric.mem_ball_self (lt_min one_pos hρ)
  have hu0 : Summable fun i => u i x := .of_norm_bounded (ENNReal.summable_toReal hc) fun i => by
    have h2 := (F.enorm_le_orderSize 1 (u i) x).trans (h.self_of_nhds i)
    rw [← ENNReal.coe_toNNReal (ENNReal.ne_top_of_tsum_ne_top hc i), enorm_le_coe] at h2
    exact h2
  have hr0 : HasSum (fun i => F.read k (u i) x) (F.read k (fun y => ∑' i, u i y) x) :=
    hu0.hasSum.mapL (F.turn k x).toContinuousLinearEquiv.toContinuousLinearMap
  have h1 : Summable fun i => G i (φ x) := by
    simp only [G, hθx.self_of_nhds]
    exact hr0.summable
  have h2 := hasFDerivAt_tsum_of_isPreconnected hs Metric.isOpen_ball
    (convex_ball _ _).isPreconnected (fun i y _ => ((hG i).differentiable (by simp) y).hasFDerivAt)
      hle h0 h1 h0
  have h3 : Summable fun i => fderiv ℝ (G i) (φ x) := .of_norm_bounded hs fun i => hle i _ h0
  -- the derivatives on the manifold
  have h4 (g : E → V) (L : E →L[ℝ] V) (hg : HasFDerivAt g L (φ x)) :
      HasMFDerivAt I 𝓘(ℝ, V) (g ∘ φ) x (L.comp (mfderiv I 𝓘(ℝ, E) φ x)) :=
    hg.hasMFDerivAt.comp x (mdifferentiableAt_extChartAt (mem_chart_source H x)).hasMFDerivAt
  have h5 (i : ℕ) : mfderiv I 𝓘(ℝ, V) (F.read k (u i)) x =
      (fderiv ℝ (G i) (φ x)).comp (mfderiv I 𝓘(ℝ, E) φ x) := by
    refine HasMFDerivAt.mfderiv (HasMFDerivAt.congr_of_eventuallyEq (h4 (G i) _
      ((hG i).differentiable (by simp) (φ x)).hasFDerivAt) ?_)
    filter_upwards [hθx] with y hy
    simp only [Function.comp_apply, G, hy]
  have h6 : mfderiv I 𝓘(ℝ, V) (F.read k fun y => ∑' i, u i y) x =
      (∑' i, fderiv ℝ (G i) (φ x)).comp (mfderiv I 𝓘(ℝ, E) φ x) := by
    refine HasMFDerivAt.mfderiv (HasMFDerivAt.congr_of_eventuallyEq (h4 _ _ h2) ?_)
    filter_upwards [hθx] with y hy
    simp only [Function.comp_apply, G, hy]
    exact (F.turn k y).toContinuousLinearEquiv.map_tsum
  have h7 (j : Fin n) : HasSum (fun i => frameDeriv T.frame j (F.read k (u i)) x)
      (frameDeriv T.frame j (F.read k fun y => ∑' i, u i y) x) := by
    have h8 (w : E) := h3.hasSum.mapL (ContinuousLinearMap.apply ℝ V w)
    simp only [frameDeriv, h5, h6]
    exact h8 _
  have h9 (j : Fin n) : HasSum (fun i => F.deriv j (u i) x)
      (F.deriv j (fun y => ∑' i, u i y) x) :=
    ((h7 j).add (hr0.mapL (LinearMap.toContinuousLinearMap (F.form k j x)))).mapL
      (F.turn k x).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact (Pi.hasSum.2 h9).mapL
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => V).symm.toContinuousLinearMap

end InstantonKnot

namespace Orbifold

open OrbifoldSpace

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V}

/-- **First derivatives term by term.** -/
theorem MetricBundle.hasSum_gradient {u : ℕ → X → V} (hu : ∀ i, F.IsSmooth (u i)) {x : X}
    {c : ℕ → ℝ≥0∞} (hc : ∑' i, c i ≠ ⊤) (h : ∀ᶠ y in 𝓝 x, ∀ i, F.orderSize 1 (u i) y ≤ c i) :
    HasSum (fun i => F.gradient (u i) x) (F.gradient (fun y => ∑' i, u i y) x) := by
  refine InstantonKnot.MetricBundle.hasSum_gradient hu hc ?_
  filter_upwards [(continuous_proj.tendsto' (lift x) x (proj_lift x)).eventually h] with y hy i
  exact ((hu i).orderSize_proj 1 y).symm.trans_le (hy i)

end Orbifold

end FurtherProofs
