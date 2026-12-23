/-
Flat sheets of the regular part of an orbifold, on the manifold over the orbifold.
-/
import Canon.Lemmas.FurtherProofs.SplitCircles.Descent

/-!
# Coordinates on the manifold over an orbifold

The inverse of a flat sheet of the regular part of an orbifold gives coordinates near the regular
points of the manifold over the orbifold, with parallel frames of the bundle.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_coordinates`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

namespace FurtherProofs

/-- Constant functions are parallel sections, in the coordinates of a flat sheet. -/
private theorem isParallelAt_localInverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ}
    {T : InstantonKnot.MetricFrame I N n} {F : InstantonKnot.QuaternionBundle T} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [BoundarylessManifold I N]
    {s : Set V} {q : V → N} {U : V → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : F.IsFlatSheet s q U) {p : V}
    (hl : IsLocalDiffeomorphAt 𝓘(ℝ, V) I ∞ q p) {x : N} (hx : x ∈ hl.localInverse.source)
    (hxs : hl.localInverse x ∈ s) (c : ℍ[ℝ]) :
    F.IsParallelAt (fun z => (U (hl.localInverse z)).symm c) x := by
  have h1 := h.isSmoothAt (u := fun z => (U (hl.localInverse z)).symm c) hxs
    (contDiffOn_const (c := c)) (by
      filter_upwards [hl.localInverse.open_target.mem_nhds (hl.localInverse.map_source hx)]
        with y hy
      rw [hl.localInverse_left_inv hy, LinearIsometryEquiv.apply_symm_apply])
  rw [hl.localInverse_right_inv hx] at h1
  refine ⟨h1.1, PiLp.ext fun i => ?_⟩
  obtain ⟨v, hv⟩ := h.exists_pullForm_eq hxs i
  have h2 := (hv _).symm.trans (h1.2 v)
  rw [hl.localInverse_right_inv hx] at h2
  exact (U _).map_eq_zero_iff.1 (h2.trans (by simp))

namespace Orbifold

open OrbifoldSpace

/-- **Coordinates near the regular points of the manifold over an orbifold**, with parallel frames,
from a flat sheet of the regular part. -/
theorem QuaternionBundle.exists_coordinates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ}
    {T : MetricFrame I X n} {F : QuaternionBundle T} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {s : Set V} {q : V → RegularPart I X}
    {U : V → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : F.onRegular.IsFlatSheet s q U) {p : V} (hp : p ∈ s)
    {y : Cover I X} (hy : proj y = (q p).val) : ∃ κ : Cover I X → V, κ y = p ∧ ∀ᶠ z in 𝓝 y,
      κ z ∈ s ∧ ContMDiffAt I 𝓘(ℝ, V) ∞ κ z ∧ (q (κ z)).val = proj z ∧
        ∀ c, F.cover.IsParallelAt (fun z => (U (κ z)).symm c) z := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨e, he, hx, rfl⟩ := RegularPart.exists_isSheet hy
  have hl : IsLocalDiffeomorphAt 𝓘(ℝ, V) I ∞ q p := isLocalDiffeomorphAt_of_bijective_mfderiv
    (by simp) BoundarylessManifold.isInteriorPoint (by
      filter_upwards [h.isOpen.mem_nhds hp] with y hy
      exact h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hy)) (h.bijective_mfderiv hp)
  have h1 : hl.localInverse (q p) = p := hl.localInverse_left_inv hl.localInverse_mem_target
  have h2 : e.symm (e (q p)) = q p := e.left_inv hx
  refine ⟨hl.localInverse ∘ e.symm, by rw [Function.comp_apply, h2, h1], ?_⟩
  have h3 : Tendsto e.symm (𝓝 (e (q p))) (𝓝 (q p)) := by
    have h4 := (e.continuousAt_symm (e.map_source hx)).tendsto
    rwa [h2] at h4
  have h4 : ∀ᶠ x in 𝓝 (q p), x ∈ hl.localInverse.source ∧ hl.localInverse x ∈ s :=
    (hl.localInverse.open_source.eventually_mem hl.localInverse_mem_source).and
      (hl.localInverse_contMDiffAt.continuousAt.eventually_mem (h.isOpen.mem_nhds (h1.symm ▸ hp)))
  filter_upwards [h3.eventually h4, e.open_target.mem_nhds (e.map_source hx)] with z hz hze
  have h5 := he.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hze)
  refine ⟨hz.2, (hl.localInverse_contMDiffOn.contMDiffAt
    (hl.localInverse.open_source.mem_nhds hz.1)).comp z h5, ?_, fun c => ?_⟩
  · rw [Function.comp_apply, hl.localInverse_right_inv hz.1]
    exact (he _ (e.map_target hze)).symm.trans (congrArg proj (e.right_inv hze))
  · have h6 := (F.toMetricBundle.isIdentification_sheet he).symm
    have h7 := isParallelAt_localInverse h hl hz.1 hz.2 c
    refine ⟨(h6.isSmoothAt_comp_iff hze).2 h7.1, PiLp.ext fun i => ?_⟩
    exact (h6.deriv_comp hze h7.1.isDiffAt i).trans (congrArg (fun a => a i) h7.2)

end Orbifold

end FurtherProofs
