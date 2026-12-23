/-
A closed set whose faces are discs is connected.
-/
import Canon.Lemmas.Jordan.Eilenberg
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Closed sets whose faces are discs

In a connected and locally connected compact space, a closed set is connected if each component of
its complement is homeomorphic to the plane: the boundary of an open disc does not meet two disjoint
closed sets which cover it, as the disc is connected at infinity.

## Main results

* `FurtherTheory.FRSCorrelator.sdiff_subset_or`: the boundary of a disc is not separated.
* `FurtherTheory.FRSCorrelator.isPreconnected_of_faces`: the connectedness.
-/

open Set Metric Topology

namespace FurtherTheory.FRSCorrelator

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]

/-- The boundary of an open disc lies in one of two disjoint closed sets which cover it. -/
theorem sdiff_subset_or {F K₁ K₂ : Set X} (e : F ≃ₜ ℝ × ℝ) (h₁ : IsClosed K₁)
    (h₂ : IsClosed K₂) (hd : Disjoint K₁ K₂) (hs : closure F \ F ⊆ K₁ ∪ K₂) :
    closure F \ F ⊆ K₁ ∨ closure F \ F ⊆ K₂ := by
  obtain ⟨U₁, U₂, hU₁, hU₂, hK₁, hK₂, hU⟩ := normal_separation h₁ h₂ hd
  let f : F ≃ₜ ℂ := e.trans Complex.equivRealProdCLM.symm.toHomeomorph
  -- the part of the disc off the two neighbourhoods is compact, so it is bounded
  have hC : IsCompact (closure F \ (U₁ ∪ U₂)) := (isClosed_closure.sdiff (hU₁.union hU₂)).isCompact
  have hCF : closure F \ (U₁ ∪ U₂) ⊆ F := fun x hx => by
    by_contra hxF
    exact hx.2 ((hs ⟨hx.1, hxF⟩).imp (hK₁ ·) (hK₂ ·))
  have hC' : IsCompact (f '' ((↑) ⁻¹' (closure F \ (U₁ ∪ U₂)))) :=
    ((IsEmbedding.subtypeVal.isInducing.isCompact_preimage_iff (by simpa using hCF)).2 hC).image
      f.continuous
  obtain ⟨R, hR⟩ := hC'.isBounded.subset_closedBall 0
  have hfar : ((↑) : F → X) '' (f ⁻¹' (closedBall 0 R)ᶜ) ⊆ U₁ ∪ U₂ := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra hxU
    exact hx (hR ⟨x, ⟨subset_closure x.2, hxU⟩, rfl⟩)
  have hconn : IsPreconnected (((↑) : F → X) '' (f ⁻¹' (closedBall 0 R)ᶜ)) := by
    refine IsPreconnected.image ?_ _ continuous_subtype_val.continuousOn
    rw [← f.image_symm]
    exact (Jordan.isPreconnected_compl_closedBall 0 R).image _ f.symm.continuous.continuousOn
  have hball : IsClosed (((↑) : F → X) '' (f ⁻¹' closedBall 0 R)) := by
    refine IsCompact.isClosed (IsCompact.image ?_ continuous_subtype_val)
    rw [← f.image_symm]
    exact (isCompact_closedBall 0 R).image f.symm.continuous
  -- the boundary is near the far part
  have hnear : ∀ x ∈ closure F \ F, ∀ U : Set X, IsOpen U → x ∈ U →
      (U ∩ ((↑) : F → X) '' (f ⁻¹' (closedBall 0 R)ᶜ)).Nonempty := fun x hx U hU hxU => by
    obtain ⟨y, ⟨hyU, hyB⟩, hyF⟩ := mem_closure_iff.1 hx.1 _ (hU.sdiff hball)
      ⟨hxU, fun ⟨z, _, hz⟩ => hx.2 (hz ▸ z.2)⟩
    exact ⟨y, hyU, ⟨y, hyF⟩, fun hy => hyB ⟨⟨y, hyF⟩, hy, rfl⟩, rfl⟩
  rcases hconn.subset_or_subset hU₁ hU₂ hU hfar with h | h
  · refine Or.inl fun x hx => (hs hx).resolve_right fun hx₂ => ?_
    obtain ⟨y, hy, hy'⟩ := hnear x hx U₂ hU₂ (hK₂ hx₂)
    exact hU.notMem_of_mem_left (h hy') hy
  · refine Or.inr fun x hx => (hs hx).resolve_left fun hx₁ => ?_
    obtain ⟨y, hy, hy'⟩ := hnear x hx U₁ hU₁ (hK₁ hx₁)
    exact hU.notMem_of_mem_left hy (h hy')

/-- **A closed set whose faces are discs is connected.** -/
theorem isPreconnected_of_faces [PreconnectedSpace X] [LocallyConnectedSpace X] {K : Set X}
    (hK : IsClosed K) (hf : ∀ x ∉ K, Nonempty (connectedComponentIn Kᶜ x ≃ₜ ℝ × ℝ)) :
    IsPreconnected K := by
  have hface : ∀ x, IsOpen (connectedComponentIn Kᶜ x) := fun x =>
    hK.isOpen_compl.connectedComponentIn
  have hbd : ∀ x, closure (connectedComponentIn Kᶜ x) \ connectedComponentIn Kᶜ x ⊆ K := by
    rintro x y ⟨hy, hy'⟩
    by_contra hyK
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 hy _ (hface y) (mem_connectedComponentIn hyK)
    exact hy' (connectedComponentIn_eq hz' ▸ connectedComponentIn_eq hz ▸
      mem_connectedComponentIn hyK)
  refine isPreconnected_closed_iff.2 fun t t' ht ht' hcov hne hne' => ?_
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  -- the boundary of a face lies on one side
  have hside : ∀ x ∉ K, closure (connectedComponentIn Kᶜ x) \ connectedComponentIn Kᶜ x ⊆ K ∩ t ∨
      closure (connectedComponentIn Kᶜ x) \ connectedComponentIn Kᶜ x ⊆ K ∩ t' := fun x hx =>
    let ⟨e⟩ := hf x hx
    sdiff_subset_or e (hK.inter ht) (hK.inter ht')
      (disjoint_left.2 fun y h h' => (hemp ▸ notMem_empty y) ⟨h.1, h.2, h'.2⟩)
      fun y hy => (hcov (hbd x hy)).imp (⟨hbd x hy, ·⟩) (⟨hbd x hy, ·⟩)
  let side : Set X → Set X := fun s => K ∩ s ∪
    {x | x ∉ K ∧ closure (connectedComponentIn Kᶜ x) \ connectedComponentIn Kᶜ x ⊆ K ∩ s}
  -- the faces on one side, with their boundaries, are open
  have hopen : ∀ s s', IsClosed s' → K ⊆ s ∪ s' → K ∩ (s ∩ s') = ∅ →
      (∀ x ∉ K, closure (connectedComponentIn Kᶜ x) \ connectedComponentIn Kᶜ x ⊆ K ∩ s ∨
        closure (connectedComponentIn Kᶜ x) \ connectedComponentIn Kᶜ x ⊆ K ∩ s') →
      IsOpen (side s) := by
    refine fun s s' hs' hcov hemp hside => isOpen_iff_mem_nhds.2 ?_
    rintro x (⟨hxK, hxs⟩ | ⟨hxK, hx⟩)
    · have hxs' : x ∉ K ∩ s' := fun h => (hemp ▸ notMem_empty x) ⟨hxK, hxs, h.2⟩
      obtain ⟨U, hUs, hU, hxU, hUc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
        inferInstance x _ ((hK.inter hs').isOpen_compl.mem_nhds hxs')
      filter_upwards [hU.mem_nhds hxU] with y hy
      by_cases hyK : y ∈ K
      · exact Or.inl ⟨hyK, (hcov hyK).resolve_right fun h => hUs hy ⟨hyK, h⟩⟩
      refine Or.inr ⟨hyK, (hside y hyK).resolve_right fun hb => ?_⟩
      obtain ⟨z, -, hz, hz'⟩ := hUc.isPreconnected _ _ (hface y)
        (isClosed_closure (s := connectedComponentIn Kᶜ y)).isOpen_compl
        (fun z hz => by
          by_contra h
          rw [mem_union, not_or, notMem_compl_iff] at h
          exact hUs hz (hb ⟨h.2, h.1⟩))
        ⟨y, hy, mem_connectedComponentIn hyK⟩
        ⟨x, hxU, fun h => hUs hxU (hb ⟨h, fun h' => connectedComponentIn_subset _ _ h' hxK⟩)⟩
      exact hz' (subset_closure hz)
    · filter_upwards [(hface x).mem_nhds (mem_connectedComponentIn hxK)] with y hy
      refine Or.inr ⟨connectedComponentIn_subset _ _ hy, ?_⟩
      rwa [← connectedComponentIn_eq hy]
  have huniv : side t ∪ side t' = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ K
    · exact (hcov hx).imp (fun h => Or.inl ⟨hx, h⟩) fun h => Or.inl ⟨hx, h⟩
    · exact (hside x hx).imp (fun h => Or.inr ⟨hx, h⟩) fun h => Or.inr ⟨hx, h⟩
  obtain ⟨x, -, hx, hx'⟩ := isPreconnected_univ _ _ (hopen t t' ht' hcov hemp hside)
    (hopen t' t ht (by rwa [union_comm]) (by rwa [inter_comm t']) fun x hx => (hside x hx).symm)
    huniv.ge (hne.mono fun x hx => ⟨trivial, Or.inl hx⟩)
    (hne'.mono fun x hx => ⟨trivial, Or.inl hx⟩)
  rcases hx with ⟨hxK, hxt⟩ | ⟨hxK, hb⟩
  · exact hx'.elim (fun h => (hemp ▸ notMem_empty x) ⟨hxK, hxt, h.2⟩) fun h => h.1 hxK
  · -- a face without boundary is everything
    have hb' := (hx'.resolve_left fun h => hxK h.1).2
    have hclosed : IsClosed (connectedComponentIn Kᶜ x) := by
      refine isClosed_of_closure_subset fun y hy => ?_
      by_contra hyF
      exact (hemp ▸ notMem_empty y) ⟨(hb ⟨hy, hyF⟩).1, (hb ⟨hy, hyF⟩).2, (hb' ⟨hy, hyF⟩).2⟩
    obtain ⟨y, hy, -⟩ := hne
    have h := (IsClopen.eq_univ ⟨hclosed, hface x⟩ ⟨x, mem_connectedComponentIn hxK⟩).ge
      (mem_univ y)
    exact connectedComponentIn_subset _ _ h hy

end FurtherTheory.FRSCorrelator
