/-
Slice data from conditions near a point.
-/
import Canon.Lemmas.Geometry.Manifold.Slice.Basic

/-!
# Slices from local conditions

A subset of a manifold has a slice at a point if a coordinate and a parametrisation, each smooth
near the point, invert each other there.

## Main results

* `Manifold.nonempty_sliceAt_of_eventually`
-/

open Filter Set Topology
open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set M} {p : M}

/-- Slice data from a coordinate and a parametrisation near the point. -/
theorem nonempty_sliceAt_of_eventually {π : M → F} {σ : F → M}
    (hπ : ∀ᶠ z in 𝓝 p, ContMDiffAt I 𝓘(ℝ, F) ∞ π z)
    (hσ : ∀ᶠ v in 𝓝 (π p), ContMDiffAt 𝓘(ℝ, F) I ∞ σ v ∧ σ v ∈ S ∧ π (σ v) = v)
    (hS : ∀ᶠ z in 𝓝 p, z ∈ S → σ (π z) = z) : Nonempty (SliceAt I F S p) := by
  obtain ⟨A, hA, hAo, hpA⟩ := eventually_nhds_iff.1 (hπ.and hS)
  obtain ⟨B, hB, hBo, hpB⟩ := eventually_nhds_iff.1 hσ
  have hπc : ContinuousOn π A := fun z hz => (hA z hz).1.continuousAt.continuousWithinAt
  have hσc : ContinuousOn σ B := fun v hv => (hB v hv).1.continuousAt.continuousWithinAt
  refine ⟨{
    U := A ∩ π ⁻¹' B
    V := B ∩ σ ⁻¹' A
    proj := π
    param := σ
    isOpen_U := hπc.isOpen_inter_preimage hAo hBo
    isOpen_V := hσc.isOpen_inter_preimage hBo hAo
    mem_U := ⟨hpA, hpB⟩
    contMDiffOn_proj := fun z hz => (hA z hz.1).1.contMDiffWithinAt
    contMDiffOn_param := fun v hv => (hB v hv.1).1.contMDiffWithinAt
    proj_param := fun v hv => ?_
    param_proj := fun z hz => ?_ }⟩
  · have h := (hB v hv.1).2
    exact ⟨⟨h.1, hv.2, by rw [mem_preimage, h.2]; exact hv.1⟩, h.2⟩
  · have h := (hA z hz.2.1).2 hz.1
    exact ⟨⟨hz.2.2, by rw [mem_preimage, h]; exact hz.2.1⟩, h⟩

end Manifold
