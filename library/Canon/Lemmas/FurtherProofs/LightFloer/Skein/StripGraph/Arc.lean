/-
Lemmas of `Arc`, with lighter imports.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Smooth arcs between two points of the boundary of a domain

The lemmas of `Skein.StripGraph.Arc` that the proofs of the Floer groups use.

## Main results

* `Skein.exists_connected_nhds_of_mem'`
-/

open scoped Topology

open Set Metric Filter

noncomputable section

namespace Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [T2Space F]

/-- A connected open neighbourhood of two points of a connected open set of a surface with
compact closure in the set. -/
theorem exists_connected_nhds_of_mem' {U : Set F} (hU : IsOpen U) (hUc : IsPreconnected U)
    {x y : F} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ W : Set F, IsOpen W ∧ IsPreconnected W ∧ x ∈ W ∧ y ∈ W ∧
      IsCompact (closure W) ∧ closure W ⊆ U := by
  have : LocallyPathConnectedSpace F :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have : LocallyCompactSpace F := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) F
  have : LocallyConnectedSpace F := inferInstance
  obtain ⟨γ, hγ⟩ := ((hU.isConnected_iff_isPathConnected).1 ⟨⟨x, hx⟩, hUc⟩).joinedIn x hx y hy
  set S := range γ
  have hS : IsCompact S := isCompact_range γ.continuous
  have hSU : S ⊆ U := range_subset_iff.2 hγ
  have hV : ∀ z ∈ S, ∃ V : Set F, IsOpen V ∧ z ∈ V ∧ IsPreconnected V ∧
      ∃ K, IsCompact K ∧ K ⊆ U ∧ V ⊆ K := by
    intro z hz
    obtain ⟨K, hK, hKU, hKc⟩ := local_compact_nhds (hU.mem_nhds (hSU hz))
    obtain ⟨V, ⟨hVo, hzV, hVc⟩, hVK⟩ :=
      (LocallyConnectedSpace.open_connected_basis z).mem_iff.1 hK
    exact ⟨V, hVo, hzV, hVc.isPreconnected, K, hKc, hKU, hVK⟩
  choose! V hVo hzV hVc K hK hKU hVK using hV
  obtain ⟨s, hsS, hs⟩ := hS.elim_nhds_subcover V fun z hz => (hVo z hz).mem_nhds (hzV z hz)
  have hsub : S ⊆ ⋃ z ∈ s, V z := hs
  have hcl : closure (⋃ z ∈ s, V z) ⊆ ⋃ z ∈ s, K z :=
    closure_minimal (iUnion₂_mono fun z hz => hVK z (hsS z hz))
      (isClosed_biUnion_finset fun z hz => (hK z (hsS z hz)).isClosed)
  refine ⟨⋃ z ∈ s, V z, isOpen_biUnion fun z hz => hVo z (hsS z hz), ?_,
    hsub ⟨0, γ.source⟩, hsub ⟨1, γ.target⟩,
    (s.finite_toSet.isCompact_biUnion fun z hz => hK z (hsS z hz)).of_isClosed_subset
      isClosed_closure hcl, hcl.trans (iUnion₂_subset fun z hz => hKU z (hsS z hz))⟩
  refine isPreconnected_of_forall x fun w hw => ?_
  obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 hw
  exact ⟨S ∪ V z, union_subset hsub (subset_biUnion_of_mem (u := V) hz), Or.inl ⟨0, γ.source⟩,
    Or.inr hwz, (isConnected_range γ.continuous).isPreconnected.union z (hsS z hz)
      (hzV z (hsS z hz)) (hVc z (hsS z hz))⟩

end Skein
