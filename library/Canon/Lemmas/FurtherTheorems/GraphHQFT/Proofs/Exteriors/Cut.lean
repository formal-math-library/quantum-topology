/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Exteriors.Blocks
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Closing

/-!
# The exterior of ribbon graphs in two parts of a manifold

The strips of ribbon graphs in two parts of a manifold, which end in the same tiles of the surface
between them, are slits in the manifold, thickened by the blocks of both graphs.

## Main definitions

* `FurtherTheory.GraphHQFT.IsSplit.thickening`: the thickened slits.

## Main results

* `FurtherTheory.GraphHQFT.IsSplit.exterior_thickening`: their exterior consists of the exteriors of
  both graphs.
* `FurtherTheory.GraphHQFT.IsSplit.locallyConnectedSpace_exterior`
-/

open Set Filter Topology RibbonGraphB FieldTheoryResults.CutOpen
open FieldTheoryResults.SurgeryHQFT (box)

noncomputable section

/-- Sums of locally connected spaces are locally connected. -/
theorem locallyConnectedSpace_sum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyConnectedSpace X] [LocallyConnectedSpace Y] : LocallyConnectedSpace (X ⊕ Y) := by
  refine locallyConnectedSpace_iff_subsets_isOpen_isConnected.2 ?_
  rintro (x | y) U hU
  · obtain ⟨V, hV, ho, hx, hc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› x _
      (continuous_inl.continuousAt hU)
    exact ⟨Sum.inl '' V, image_subset_iff.2 hV, isOpenMap_inl _ ho, mem_image_of_mem _ hx,
      hc.image _ continuous_inl.continuousOn⟩
  · obtain ⟨V, hV, ho, hx, hc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› y _
      (continuous_inr.continuousAt hU)
    exact ⟨Sum.inr '' V, image_subset_iff.2 hV, isOpenMap_inr _ ho, mem_image_of_mem _ hx,
      hc.image _ continuous_inr.continuousOn⟩

namespace FurtherTheory.GraphHQFT.IsSplit

variable {W W' V : HQFT.Cobordism.{0} 2} {S ι : Type*} {i : S → W.W} {i' : S → W'.W}
  {j : W.W → V.W} {j' : W'.W → V.W} {tile : ι → ℝ × ℝ → S} {Γ : RibbonGraph W} {Γ' : RibbonGraph W'}
  {t : ι → Fin Γ.arcs × Bool} {t' : ι → Fin Γ'.arcs × Bool} (h : IsSplit i i' j j')
  (hΓ : Γ.IsTiled i tile t) (hΓ' : Γ'.IsTiled i' tile t') (hc : ∀ c, ∃ top, Γ.legs c top ≠ [])
  (hc' : ∀ c, ∃ top, Γ'.legs c top ≠ []) (F : Flow ℝ V.W)
  (hF : ∀ t < 0, ∀ x ∈ j '' Γ.body ∪ j' '' Γ'.body, F t x ∈ interior (j '' Γ.body ∪ j' '' Γ'.body))

/-- **The strips of both graphs** with their blocks and a flow out of them. -/
def thickening : Thickening V.W (Γ.Flank ⊕ Γ'.Flank) where
  block := unionBlock Γ Γ' j j'
  continuousOn := h.continuousOn_unionBlock
  injOn := h.injOn_unionBlock
  eq_of_eq hp hq e := h.unionBlock_eq_unionBlock hΓ hΓ' hc hp hq e
  mem_interior_iff hp := by
    rw [iUnion_unionBlock hc hc']
    exact h.unionBlock_mem_interior_iff hΓ hΓ' hp
  flow := F
  flow_mem := by rwa [iUnion_unionBlock hc hc']

theorem body_thickening :
    (h.thickening hΓ hΓ' hc hc' F hF).body = j '' Γ.body ∪ j' '' Γ'.body :=
  iUnion_unionBlock hc hc'

/-- **The exterior of both graphs** consists of their exteriors. -/
theorem exterior_thickening :
    (h.thickening hΓ hΓ' hc hc' F hF).exterior = j '' Γ.exterior ∪ j' '' Γ'.exterior := by
  ext x
  rw [Thickening.exterior, h.body_thickening, mem_compl_iff, Manifold.mem_interior_union_iff
    h.isClosedEmbedding h.isClosedEmbedding' h.range_union fun _ _ => h.mem_body_iff hΓ hΓ',
    not_and_or]
  push Not
  exact or_congr (exists_congr fun w => and_comm) (exists_congr fun w => and_comm)

theorem slits_thickening :
    (h.thickening hΓ hΓ' hc hc' F hF).slits = j '' Γ.core ∪ j' '' Γ'.core := by
  rw [Thickening.slits, iUnion_sum, RibbonGraph.core, RibbonGraph.core, image_iUnion, image_iUnion]
  simp only [← image_comp]
  rfl

theorem locallyConnectedSpace_exterior :
    LocallyConnectedSpace (h.thickening hΓ hΓ' hc hc' F hF).exterior := by
  have he := h.exterior_thickening hΓ hΓ' hc hc' F hF
  have : CompactSpace Γ.exterior := isCompact_iff_compactSpace.1 Γ.isClosed_exterior.isCompact
  have : CompactSpace Γ'.exterior := isCompact_iff_compactSpace.1 Γ'.isClosed_exterior.isCompact
  have := Γ.locallyConnectedSpace_exterior
  have := Γ'.locallyConnectedSpace_exterior
  have := locallyConnectedSpace_sum (X := Γ.exterior) (Y := Γ'.exterior)
  let f : Γ.exterior ⊕ Γ'.exterior → (h.thickening hΓ hΓ' hc hc' F hF).exterior :=
    Sum.elim (fun x => ⟨j x, he.superset (Or.inl (mem_image_of_mem _ x.2))⟩)
      fun x => ⟨j' x, he.superset (Or.inr (mem_image_of_mem _ x.2))⟩
  have hf : Continuous f :=
    ((h.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _).sumElim
      ((h.contMDiff'.continuous.comp continuous_subtype_val).subtype_mk _)
  refine (hf.isClosedMap.isQuotientMap hf ?_).isCoinducing.locallyConnectedSpace
  rintro ⟨x, hx⟩
  rcases he.subset hx with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
  exacts [⟨.inl ⟨w, hw⟩, rfl⟩, ⟨.inr ⟨w, hw⟩, rfl⟩]

end FurtherTheory.GraphHQFT.IsSplit

end
