/-
Flow boxes of a smooth flow on a three-manifold.
-/
import Canon.Lemmas.Manifold.FlowBox
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.FurtherProofs.TautFoliation.Atlas.Field
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# Flow boxes

Near a point at which its field is not zero, a smooth flow on an oriented three-manifold is
straight in a suitable positive chart.

## Main results

* `FurtherProofs.TautFoliation.exists_flowBox`
-/

open Set Filter Topology.Pseudogroup
open scoped Manifold ContDiff Topology
open GaugeAnalysis.ContactExistence (Space3)

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {X : (x : M) → TangentSpace (𝓡 3) x} {Θ : ℝ → M → M}

/-- The derivative of a flow at time zero, in a chart. -/
theorem exists_hasStrictFDerivAt_flow
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (h0 : ∀ x, Θ 0 x = x) (hX : ∀ x, IsMIntegralCurve (fun t => Θ t x) X) (x : M) :
    ∃ f' : ℝ × Space3 →L[ℝ] Space3, (∀ t v, f' (t, v) = t • (show Space3 from X x) + v) ∧
      HasStrictFDerivAt
        (fun p : ℝ × Space3 => extChartAt (𝓡 3) x (Θ p.1 ((extChartAt (𝓡 3) x).symm p.2))) f'
        (0, extChartAt (𝓡 3) x x) := by
  set f := fun p : ℝ × Space3 => extChartAt (𝓡 3) x (Θ p.1 ((extChartAt (𝓡 3) x).symm p.2))
  have hf : ContDiffAt ℝ ∞ f (0, extChartAt (𝓡 3) x x) := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × Space3) (𝓡 3) ∞ (fun p => (extChartAt (𝓡 3) x).symm p.2)
        ((0 : ℝ), extChartAt (𝓡 3) x x) :=
      ((contMDiffOn_extChartAt_symm x).contMDiffAt (extChartAt_target_mem_nhds x)).comp
        ((0 : ℝ), extChartAt (𝓡 3) x x) contDiffAt_snd.contMDiffAt
    have h2 := hΘ.contMDiffAt.comp _ ((contDiffAt_fst (𝕜 := ℝ) (n := ∞)).contMDiffAt.prodMk h1)
    refine (ContMDiffAt.comp _ (contMDiffAt_extChartAt' ?_) h2).contDiffAt
    rw [Function.comp_apply, extChartAt_to_inv, h0]
    exact mem_chart_source _ x
  have hd := hf.hasStrictFDerivAt (by simp)
  refine ⟨fderiv ℝ f (0, extChartAt (𝓡 3) x x), fun t v => ?_, hd⟩
  have h1 : fderiv ℝ f (0, extChartAt (𝓡 3) x x) (1, 0) = X x := by
    have h2 : HasDerivAt (fun t : ℝ => (t, extChartAt (𝓡 3) x x)) (1, 0) 0 :=
      HasDerivAt.prodMk (hasDerivAt_id 0) (hasDerivAt_const 0 _)
    have h3 := ((hX x).isMIntegralCurveAt 0).eventually_hasDerivAt.self_of_nhds
    rw [h0] at h3
    refine (hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2).unique ((h3.congr_deriv
      (tangentCoordChange_self (mem_extChartAt_source x))).congr_of_eventuallyEq ?_)
    refine Eventually.of_forall fun t => ?_
    simp only [f, Function.comp_apply, extChartAt_to_inv]
  have h2 : fderiv ℝ f (0, extChartAt (𝓡 3) x x) (0, v) = v := by
    have h3 := hd.hasFDerivAt.comp (extChartAt (𝓡 3) x x) (hasFDerivAt_prodMk_right (0 : ℝ) _)
    refine DFunLike.congr_fun (h3.unique ((hasFDerivAt_id _).congr_of_eventuallyEq ?_)) v
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓡 3) x] with a ha
    simp only [f, Function.comp_apply, h0, (extChartAt (𝓡 3) x).right_inv ha, id]
  rw [show ((t, v) : ℝ × Space3) = t • (1, 0) + (0, v) by simp, map_add, map_smul, h1, h2]

/-- If a transverse coordinate rises along the field of a flow, then it increases along the flow for
a short time. -/
theorem eventually_lt_flow
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (h0 : ∀ x, Θ 0 x = x) (hX : ∀ x, IsMIntegralCurve (fun t => Θ t x) X) {x : M}
    {φ : OpenPartialHomeomorph M (Plane × Line)}
    (hx : Rises (heightInChart φ x) (extChartAt (𝓡 3) x x) (X x)) :
    ∀ᶠ p in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ), (φ p.1).2 0 < (φ (Θ p.2 p.1)).2 0 := by
  obtain ⟨f', hf', hf⟩ := exists_hasStrictFDerivAt_flow hΘ h0 hX x
  have h1 : f' (1, 0) = X x := (hf' 1 0).trans (by rw [one_smul, add_zero])
  have h2 := Rises.eventually_lt hf ?_ (h1 ▸ hx)
  · have h3 : Tendsto (fun p : M × ℝ => (extChartAt (𝓡 3) x p.1, p.2)) (𝓝 x ×ˢ 𝓝[>] 0)
        (𝓝 (extChartAt (𝓡 3) x x) ×ˢ 𝓝[>] 0) :=
      ((continuousAt_extChartAt x).tendsto.comp tendsto_fst).prodMk tendsto_snd
    have h4 : Tendsto (fun p : M × ℝ => Θ p.2 p.1) (𝓝 x ×ˢ 𝓝[>] 0) (𝓝 x) := by
      have h5 : Tendsto (fun p : M × ℝ => (p.2, p.1)) (𝓝 x ×ˢ 𝓝[>] 0) (𝓝 (0, x)) :=
        (tendsto_snd.mono_right nhdsWithin_le_nhds).prodMk_nhds tendsto_fst
      have h6 := (hΘ.continuous.tendsto ((0 : ℝ), x)).comp h5
      rwa [h0] at h6
    have h5 := (isOpen_extChartAt_source (I := 𝓡 3) x).eventually_mem (mem_extChartAt_source x)
    filter_upwards [h3.eventually h2, tendsto_fst.eventually h5, h4.eventually h5] with p hp h6 h7
    simp only [heightInChart, (extChartAt (𝓡 3) x).left_inv h6,
      (extChartAt (𝓡 3) x).left_inv h7] at hp
    exact hp
  · filter_upwards [extChartAt_target_mem_nhds (I := 𝓡 3) x] with a ha
    simp only [h0, (extChartAt (𝓡 3) x).right_inv ha]

/-- There is a positive linear isomorphism that takes the last vector to a given one. -/
theorem exists_positive_linearEquiv {v : Space3} (hv : v ≠ 0)
    (w : _root_.Orientation ℝ (Plane × ℝ) (Fin (Module.finrank ℝ (Plane × ℝ))))
    (w' : _root_.Orientation ℝ Space3 (Fin (Module.finrank ℝ Space3))) :
    ∃ A : (Plane × ℝ) ≃L[ℝ] Space3, A (0, 1) = v ∧
      _root_.Orientation.reindex ℝ Space3 (finCongr A.toLinearEquiv.finrank_eq)
        (_root_.Orientation.map _ A.toLinearEquiv w) = w' := by
  let B : (Plane × ℝ) ≃L[ℝ] Space3 := ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨C, hC⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ)
    (x := B (0, 1)) (y := v) (by simp) hv
  rcases _root_.Orientation.eq_or_eq_neg (_root_.Orientation.reindex ℝ Space3
    (finCongr (B.trans C).toLinearEquiv.finrank_eq)
      (_root_.Orientation.map _ (B.trans C).toLinearEquiv w)) w' (by simp) with h | h
  · exact ⟨B.trans C, hC, h⟩
  obtain ⟨u, hu, hu0⟩ : ∃ u ∈ (ℝ ∙ v)ᗮ, u ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot fun h0 => by
    have := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
    rw [h0, finrank_span_singleton hv] at this
    simp at this
  let R := (ℝ ∙ u)ᗮ.reflection
  have hR : R v = v := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_left.2
      (Submodule.mem_orthogonal_singleton_iff_inner_right.1 hu))
  have hdet : LinearMap.det (R.toLinearEquiv : Space3 →ₗ[ℝ] Space3) < 0 := by
    have h1 : LinearMap.det (R.toLinearEquiv : Space3 →ₗ[ℝ] Space3) =
        (-1) ^ Module.finrank ℝ ↥(ℝ ∙ u)ᗮᗮ := Submodule.det_reflection _
    rw [h1, Submodule.orthogonal_orthogonal, finrank_span_singleton hu0, pow_one]
    exact neg_one_lt_zero
  refine ⟨(B.trans C).trans R.toContinuousLinearEquiv, (congrArg R hC).trans hR, ?_⟩
  refine (Manifold.Orientation.PreservesAt.reindex_map_trans (B.trans C).toLinearEquiv
    R.toLinearEquiv (B.trans C).toLinearEquiv.finrank_eq rfl _ w).trans ?_
  rw [h, Manifold.Orientation.PreservesAt.reindex_map_neg_eq_iff,
    Manifold.Orientation.PreservesAt.reindex_map_eq_neg_iff]
  exact hdet

/-- Near a point at which its field is not zero a flow is straight in a positive chart. -/
theorem exists_flowBox (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (h0 : ∀ x, Θ 0 x = x) (hX : ∀ x, IsMIntegralCurve (fun t => Θ t x) X) {x : M} (hx : X x ≠ 0)
    (o : Manifold.Orientation (𝓡 3) M)
    (w : _root_.Orientation ℝ (Plane × ℝ) (Fin (Module.finrank ℝ (Plane × ℝ)))) :
    ∃ (e : PartialDiffeomorph 𝓘(ℝ, Plane × ℝ) (𝓡 3) (Plane × ℝ) M ∞) (σ : Plane → M),
      0 ∈ e.source ∧ e 0 = x ∧ (∀ p ∈ e.source, e p = Θ p.2 (σ p.1)) ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, Plane × ℝ) w).PreservesAt o e 0 := by
  obtain ⟨A, hA, hAo⟩ := exists_positive_linearEquiv (v := X x) hx w (o.toFun x)
  obtain ⟨e, σ, he, hex, h, hd⟩ := Manifold.exists_flowBox_of_equiv hΘ h0 hX hA
  refine ⟨e, σ, he, hex, h, A.toLinearEquiv, fun v => (DFunLike.congr_fun hd v).symm, hAo.trans ?_⟩
  exact congrArg (fun y => (show _root_.Orientation ℝ Space3 (Fin (Module.finrank ℝ Space3)) from
    o.toFun y)) hex.symm

end FurtherProofs.TautFoliation
