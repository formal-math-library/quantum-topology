/-
Automorphisms of bundles off thin sets which keep parallel sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ByFrames
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Parallel

/-!
# Parallel automorphisms off thin sets

An automorphism of a bundle off a thin set which carries parallel sections to parallel sections
extends over the thin set where the bundle has no curvature.

## Main result

* `FurtherProofs.InstantonKnot.IsThin.exists_isCovered`
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [T2Space M] [CompactSpace M] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 3} {F : MetricBundle T V}
  {S : Set M} {x : M}

/-- **Parallel automorphisms off a thin set** extend over it. -/
theorem IsThin.exists_isCovered (hS : IsThin T S)
    (hF : ∀ᶠ z in 𝓝 x, ∀ i j, F.curvatureMap i j z = 0) {R : M → V ≃ₗᵢ[ℝ] V}
    (h : ∀ᶠ z in 𝓝 x, z ∉ S → ∀ u, (∀ᶠ w in 𝓝 z, F.IsParallelAt u w) →
      F.IsParallelAt (fun w => R w (u w)) z) :
    ∃ (s : Set M) (hs : IsOpen s) (W : M → V ≃ₗᵢ[ℝ] V), x ∈ s ∧
      F.IsCovered F (OpenPartialHomeomorph.ofSet s hs) W ∧ ∀ z ∈ s, z ∉ S → W z = R z := by
  obtain ⟨O, P, hO, hxO, hP⟩ := MetricBundle.exists_parallelFrame hF
  obtain ⟨s, hs, hso, hxs, hsc⟩ := PropertyP.exists_isOpen_isPreconnected (I := I)
    (h.and (hO.mem_nhds hxO))
  obtain ⟨y, hys, hyS⟩ := hS.dense_compl.inter_open_nonempty s hso ⟨x, hxs⟩
  let K : V ≃ₗᵢ[ℝ] V := (P y).trans ((R y).trans (P y).symm)
  refine ⟨s, hso, fun z => (P z).symm.trans (K.trans (P z)), hxs,
    MetricBundle.isCovered_of_frames contMDiffOn_id (fun q z hz => (hP q z (hs hz).2).1)
      (fun q z hz => (hP q z (hs hz).2).1) fun q z _ => contMDiffAt_const, fun z hz hzS => ?_⟩
  refine LinearIsometryEquiv.ext fun v => ?_
  obtain ⟨c, rfl⟩ := (P z).surjective v
  have h1 : EqOn (fun z => P z (K c)) (fun z => R z (P z c)) (s \ S) :=
    MetricBundle.eqOn_of_isParallelAt (hso.sdiff hS.isClosed) (hS.isPreconnected_diff hso hsc)
      (fun w hw => hP _ w (hs hw.1).2)
      (fun w hw => (hs hw.1).1 hw.2 _ ((hO.eventually_mem (hs hw.1).2).mono fun z hz => hP c z hz))
      ⟨hys, hyS⟩ ((P y).apply_symm_apply _)
  simpa using h1 ⟨hz, hzS⟩

end FurtherProofs.InstantonKnot
