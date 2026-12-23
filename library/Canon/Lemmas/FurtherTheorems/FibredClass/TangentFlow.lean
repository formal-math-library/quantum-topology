/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Geometry/Manifold/IntegralCurve/Basic.lean
  Copyright (c) 2023 Winston Yin. Authors: Winston Yin
-/
/-
The flow of a smooth field tangent to the boundary is smooth.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.Manifold.BoundaryTangentFlow

/-!
# Smooth flows of fields tangent to the boundary

The continuous flow of a smooth field tangent to the boundary of a compact manifold is smooth in
time and initial point together.  At a boundary point the field, read in a chart, extends across
the boundary of the half-space by Seeley's theorem, and the orbits are orbits of the extension.

## Main result

* `FurtherTheorems.FibredClass.exists_contMDiff_flow_of_tangent`: the smooth flow.
-/

open Set Filter Topology Manifold
open scoped ContDiff

noncomputable section

namespace FurtherTheorems.FibredClass

variable {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W]
  {v : (x : W) → TangentSpace (𝓡∂ n) x}

/-- The chart reading of a smooth field is smooth on the target of the chart. -/
theorem contDiffWithinAt_chartField
    (hv : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ n) W)))
    (x₀ : W) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ (extChartAt (𝓡∂ n) x₀).target) :
    ContDiffWithinAt ℝ ∞ (chartField v x₀) (range (𝓡∂ n)) y := by
  have hsrc : (extChartAt (𝓡∂ n) x₀).symm y ∈ (chartAt (EuclideanHalfSpace n) x₀).source := by
    rw [← extChartAt_source (𝓡∂ n)]
    exact (extChartAt (𝓡∂ n) x₀).map_target hy
  have h := hv ((extChartAt (𝓡∂ n) x₀).symm y)
  rw [contMDiffAt_iff_of_mem_source (x := x₀) (y := (⟨x₀, 0⟩ : TangentBundle (𝓡∂ n) W)) hsrc
    (by rw [TangentBundle.mem_chart_source_iff]; exact hsrc)] at h
  have h2 := h.2
  rw [(extChartAt (𝓡∂ n) x₀).right_inv hy] at h2
  exact h2.snd

set_option backward.isDefEq.respectTransparency false in
/-- An integral curve, read in a chart, solves the chart reading of the field. -/
theorem hasDerivAt_extChartAt_comp {γ : ℝ → W} (hγ : IsMIntegralCurve γ v) (x₀ : W) {t : ℝ}
    (ht : γ t ∈ (extChartAt (𝓡∂ n) x₀).source) :
    HasDerivAt (extChartAt (𝓡∂ n) x₀ ∘ γ) (chartField v x₀ (extChartAt (𝓡∂ n) x₀ (γ t))) t := by
  have hsrc := extChartAt_source (𝓡∂ n) x₀ ▸ ht
  rw [hasDerivAt_iff_hasFDerivAt, ← hasMFDerivAt_iff_hasFDerivAt, chartField,
    (extChartAt (𝓡∂ n) x₀).left_inv ht]
  apply (HasMFDerivAt.comp t (hasMFDerivAt_extChartAt (I := 𝓡∂ n) hsrc) (hγ t)).congr_mfderiv
  rw [ContinuousLinearMap.ext_iff]
  intro a
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, map_smul,
    ← one_apply_eq_self (F := TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) t) a,
    ← ContinuousLinearMap.smulRight_apply,
    mfderiv_chartAt_eq_tangentCoordChange hsrc]
  rfl

/-- Near any point the chart reading of a smooth field is that of a smooth field on the whole vector
space with compact support. -/
theorem exists_contDiff_eq_chartField
    (hv : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ n) W)))
    (x₀ : W) : ∃ w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ w ∧
      HasCompactSupport w ∧ ∃ r > (0 : ℝ), ∀ y ∈ Metric.ball (extChartAt (𝓡∂ n) x₀ x₀) r,
        y ∈ range (𝓡∂ n) → w y = chartField v x₀ y := by
  set c := extChartAt (𝓡∂ n) x₀ x₀ with hc
  have hrange : ∀ y : EuclideanSpace ℝ (Fin n), y ∈ range (𝓡∂ n) ↔ 0 ≤ y 0 := fun y => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    rfl
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhdsWithin_iff.1
    (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ n) x₀)
  obtain ⟨G, O, hO, hcO, hG, hGeq⟩ := SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds
    (EuclideanSpace.proj (0 : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (e := EuclideanSpace.single 0 1) (by simp) (a := 0) (f := chartField v x₀)
    (U := Metric.ball c r) (fun y hy => (contDiffWithinAt_chartField hv x₀
      (hrt ⟨hy.1, (hrange y).2 hy.2⟩)).mono fun z hz => (hrange z).2 hz.2)
    (Metric.ball_mem_nhds c hr)
  obtain ⟨s, hs, hsO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hcO)
  let χ : ContDiffBump c := ⟨s / 2, s, half_pos hs, half_lt_self hs⟩
  refine ⟨fun y => χ y • G y, contDiff_iff_contDiffAt.2 fun y => ?_, χ.hasCompactSupport.smul_right,
    s / 2, half_pos hs, fun y hy hy' => ?_⟩
  · by_cases hy : y ∈ Metric.closedBall c s
    · exact χ.contDiffAt.smul ((hG y (hsO hy)).contDiffAt (hO.mem_nhds (hsO hy)))
    · have hy' : y ∉ tsupport χ := by rwa [χ.tsupport_eq]
      refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy'] with z hz
      simp [hz]
  · show χ y • G y = _
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_smul]
    exact hGeq y (hsO (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hy)))
      ((hrange y).1 hy')

/-- **The flow of a smooth field tangent to the boundary.**  A smooth vector field on a compact
manifold with boundary whose coordinate `0` vanishes at the boundary points has a flow for all times
that is smooth in time and initial point together. -/
theorem exists_contMDiff_flow_of_tangent [T2Space W] [CompactSpace W]
    (hv : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ n) W)))
    (htan : ∀ x, (𝓡∂ n).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin n)) (v x) 0 = 0) :
    ∃ Θ : ℝ → W → W,
      ContMDiff (𝓘(ℝ).prod (𝓡∂ n)) (𝓡∂ n) ∞ (fun p : ℝ × W => Θ p.1 p.2) ∧ (∀ x, Θ 0 x = x) ∧
      (∀ x, IsMIntegralCurve (fun t => Θ t x) v) ∧ ∀ s t x, Θ (s + t) x = Θ s (Θ t x) := by
  obtain ⟨Θ, hΘc, hΘ0, hΘ, hΘadd⟩ :=
    exists_continuous_flow_of_tangent (hv.of_le (by simp)) htan
  -- smoothness for small times
  have h0 : ∀ x₀ : W, ∀ᶠ p : ℝ × W in 𝓝 (0, x₀),
      ContMDiffAt (𝓘(ℝ).prod (𝓡∂ n)) (𝓡∂ n) ∞ (fun p : ℝ × W => Θ p.1 p.2) p := fun x₀ => by
    set φ := extChartAt (𝓡∂ n) x₀ with hφ
    obtain ⟨w, hw, hws, r, hr, hwr⟩ := exists_contDiff_eq_chartField hv x₀
    obtain ⟨Φ, hΦc, hΦ0, hΦd, -, -⟩ := SmoothFlow.exists_contDiff_flow hw hws
    obtain ⟨K, -, hK, -⟩ := SmoothFlow.exists_lipschitzWith_bound (hw.of_le (by simp)) hws
    have hnear : ∀ᶠ p : ℝ × W in 𝓝 0 ×ˢ 𝓝 x₀, Θ p.1 p.2 ∈ φ.source ∧
        φ (Θ p.1 p.2) ∈ Metric.ball (φ x₀) r := by
      rw [← nhds_prod_eq]
      have h1 : Tendsto (fun p : ℝ × W => Θ p.1 p.2) (𝓝 (0, x₀)) (𝓝 x₀) := by
        have := hΘc.tendsto (0, x₀)
        rwa [show Θ (0, x₀).1 (0, x₀).2 = x₀ from hΘ0 x₀] at this
      exact (h1.eventually (extChartAt_source_mem_nhds x₀)).and (h1.eventually
        ((continuousAt_extChartAt x₀).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)))
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 hnear
    obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff_ball.1 hP
    rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hδP
    have heq : ∀ t ∈ Ioo (-δ) δ, ∀ x, Q x → φ (Θ t x) = Φ t (φ x) := fun t ht x hx => by
      refine ODE_solution_unique_of_mem_Ioo (v := fun _ => w) (s := fun _ => univ)
        (fun _ _ => hK.lipschitzOnWith) (f := φ ∘ fun s => Θ s x) (g := fun s => Φ s (φ x))
        (t₀ := 0) ⟨by linarith, hδ⟩
        (fun s hs => ⟨?_, mem_univ _⟩) (fun s hs => ⟨hΦd s _, mem_univ _⟩) ?_ ht
      · obtain ⟨h1, h2⟩ := hPQ (hδP s hs) hx
        refine (hasDerivAt_extChartAt_comp (hΘ x) x₀ h1).congr_deriv (hwr _ h2 ?_).symm
        exact extChartAt_target_subset_range x₀ (φ.map_source h1)
      · simp [hΘ0, hΦ0]
    have hδ0 : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (-δ) δ := Ioo_mem_nhds (by linarith) hδ
    have hgood := (hδ0.prod_mk (hQ.and (extChartAt_source_mem_nhds (I := 𝓡∂ n) x₀)))
    rw [← nhds_prod_eq] at hgood
    filter_upwards [hgood.eventually_nhds] with p hp
    obtain ⟨hpt, hpx, hps⟩ := hp.self_of_nhds
    refine (contMDiffAt_iff_target_of_mem_source (y := x₀) ?_).2 ⟨hΘc.continuousAt, ?_⟩
    · rw [← extChartAt_source (𝓡∂ n)]
      exact (hPQ (hδP _ hpt) hpx).1
    have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓡∂ n)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ∞
        (fun p : ℝ × W => (p.1, φ p.2)) p :=
      contMDiffAt_fst.prodMk_space ((contMDiffAt_extChartAt'
        (by rwa [← extChartAt_source (𝓡∂ n)])).comp p contMDiffAt_snd)
    refine ((hΦc.contMDiff.contMDiffAt (x := (p.1, φ p.2))).comp p h1).congr_of_eventuallyEq ?_
    exact hp.mono fun q hq => heq q.1 hq.1 q.2 hq.2.1
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff_ball.1
    (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ)) (K := (univ : Set W))
      (P := fun t x => ContMDiffAt (𝓘(ℝ).prod (𝓡∂ n)) (𝓡∂ n) ∞ (fun p : ℝ × W => Θ p.1 p.2) (t, x))
      fun x _ => h0 x)
  -- smoothness for all times: a short step iterated
  have hk : ∀ (k : ℕ) (t : ℝ), t ∈ Metric.ball 0 ε → ∀ x,
      ContMDiffAt (𝓘(ℝ).prod (𝓡∂ n)) (𝓡∂ n) ∞ (fun p : ℝ × W => Θ (k * p.1) p.2) (t, x) := by
    intro k t ht x
    induction k with
    | zero => simpa [hΘ0] using contMDiffAt_snd
    | succ k ih =>
      have h1 := (hεs t ht (Θ (k * t) x) (mem_univ _)).comp (t, x) (contMDiffAt_fst.prodMk ih)
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
      show Θ ((k + 1 : ℕ) * p.1) p.2 = Θ p.1 (Θ (k * p.1) p.2)
      rw [← hΘadd]
      congr 1
      push_cast
      ring
  refine ⟨Θ, fun ⟨t, x⟩ => ?_, hΘ0, hΘ, hΘadd⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (|t| / ε)
  have hm0 : (0 : ℝ) < m := (by positivity : 0 ≤ |t| / ε).trans_lt hm
  have h1 := (hk m (t / m) (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_div, Nat.abs_cast, div_lt_iff₀ hm0, mul_comm]
    rwa [div_lt_iff₀ hε] at hm) x).comp (t, x)
    (((contDiff_id.div_const (m : ℝ)).contMDiff.contMDiffAt.comp (t, x) contMDiffAt_fst).prodMk
      contMDiffAt_snd)
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
  show Θ p.1 p.2 = Θ (m * (p.1 / m)) p.2
  rw [mul_div_cancel₀ _ hm0.ne']

end FurtherTheorems.FibredClass
