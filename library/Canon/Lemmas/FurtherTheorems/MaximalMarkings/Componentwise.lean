/-
Maximal markings are joined when their restrictions to the components are.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Components
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.GlueMoves
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.MoveRelation

/-!
# Being joined, component by component

Maximal markings of an open and closed part of an e-surface which are joined by elementary moves
stay so as parts of markings of the surface.  So all maximal markings of an e-surface are joined
when this holds for its components.

## Main results

* `FurtherTheorems.MaximalMarkings.isMaximal_restrict`, `FurtherTheorems.MaximalMarkings.isMaximal_glue`
* `FurtherTheorems.MaximalMarkings.isJoined_glue`
* `FurtherTheorems.MaximalMarkings.isJoined_of_components`
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar TopologicalSpace FurtherTheory
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {K : Opens S} (hK : IsClosed (K : Set S)) {M : Marking X} {R R' : Marking (part X K hK)}

/-- The star of a piece of the part, read in the surface. -/
theorem isStar_image_iff {C : Set (Set S)} {C₀ : Set (Set K)} {P : Set S} {P₀ U : Set K}
    (hu : (Subtype.val ⁻¹' ⋃₀ C : Set K) = ⋃₀ C₀) (hC : inPart K C = C₀)
    (hP : (Subtype.val ⁻¹' P : Set K) = P₀) {G D : Set (Set K)} (hU : U.Nonempty) :
    IsStar X C P (Subtype.val '' U) ((fun A => Subtype.val '' A) '' G)
        ((fun A => Subtype.val '' A) '' D) ↔ IsStar (part X K hK) C₀ P₀ U G D := by
  have hV : (Subtype.val ⁻¹' (P ∪ X.markedPoints) : Set K) = P₀ ∪ (part X K hK).markedPoints := by
    rw [preimage_union, hP]
    rfl
  have he : IsOfType ↥(Subtype.val '' U : Set S) 0 0 0 ↔ IsOfType ↥U 0 0 0 :=
    ⟨fun h => h.of_homeomorph (Topology.IsEmbedding.subtypeVal.homeomorphImage _).symm,
      fun h => h.of_homeomorph (Topology.IsEmbedding.subtypeVal.homeomorphImage _)⟩
  refine or_congr ⟨?_, ?_⟩ (and_congr he (and_congr image_eq_empty image_eq_empty))
  · rintro ⟨r, a, G₀, D₀, ψ, ha, hG, hψ, hψU, hψG, hψD⟩
    obtain ⟨x, hx⟩ := hU
    obtain ⟨z, hz, hzx⟩ : (x : S) ∈ ψ '' openHoledDisc r a := hψU ▸ mem_image_of_mem _ hx
    have hsub : openHoledDisc r a ⊆ holedDisc r a := BordismPresentation.openHoledDisc_subset r a
    obtain ⟨φ, hφ⟩ := exists_eqOn_val_comp ⟨z, hsub hz⟩
      (mapsTo_holedDisc ⟨hK, K.isOpen⟩ hG hψ ⟨x, ⟨z, hz, hzx⟩, x.2⟩)
    have himg : ∀ A ⊆ holedDisc r a, Subtype.val '' (φ '' A) = ψ '' A := fun A hA =>
      (image_comp _ _ _).symm.trans (hφ.mono hA).image_eq
    have hgr : ∀ {F : Set (Set ℂ)} {F' : Set (Set K)}, F ⊆ G₀ →
        (fun A => Subtype.val '' A) '' F' = (fun s => ψ '' s) '' F →
          F' = (fun s => φ '' s) '' F := by
      intro F F' hF h
      refine Subtype.val_injective.image_injective.image_injective (h.trans ?_)
      rw [image_image]
      exact image_congr fun s hs => (himg s (hG.edge (hF hs)).1).symm
    exact ⟨r, a, G₀, D₀, φ, ha, hG, (isPieceChart_val_comp_iff hK hu hC hV).1
      (isPieceChart_of_eqOn hG hψ hφ.symm), Subtype.val_injective.image_injective
        ((himg _ hsub).trans hψU), hgr Subset.rfl hψG, hgr hG.ncard_eq.2.2 hψD⟩
  · rintro ⟨r, a, G₀, D₀, φ, ha, hG, hφ, rfl, rfl, rfl⟩
    refine ⟨r, a, G₀, D₀, Subtype.val ∘ φ, ha, hG, (isPieceChart_val_comp_iff hK hu hC hV).2 hφ,
      image_comp _ _ _, ?_, ?_⟩ <;>
    · rw [image_image]
      exact image_congr fun s _ => (image_comp _ _ s).symm

/-- The restriction of a maximal marking is maximal. -/
theorem isMaximal_restrict (hM : IsMaximal M) : IsMaximal (restrict hK M) := by
  have hu := preimage_sUnion hK fun c hc => isPreconnected_curve M hc
  intro U hU
  have h := hM _ ((isCutComponent_image_iff hK hu).2 hU)
  have hin : ∀ F : Set (Set S), (∀ A ∈ F, IsPreconnected A) →
      seamsIn F (Subtype.val '' U) = (fun A => Subtype.val '' A) '' seamsIn (inPart K F) U := by
    intro F hF
    ext A
    constructor
    · rintro ⟨hA, x, hxA, y, hyU, rfl⟩
      have hAK : Subtype.val '' (Subtype.val ⁻¹' A : Set K) = A := by
        refine image_preimage_eq_of_subset ?_
        rw [Subtype.range_coe]
        exact subset_of_isPreconnected hK (hF A hA) ⟨y, hxA, y.2⟩
      exact ⟨Subtype.val ⁻¹' A, ⟨by rwa [inPart, mem_ofPred_eq, hAK], y, hxA, hyU⟩, hAK⟩
    · rintro ⟨B, ⟨hB, y, hyB, hyU⟩, rfl⟩
      exact ⟨hB, y, mem_image_of_mem _ hyB, mem_image_of_mem _ hyU⟩
  rw [hin _ fun A hA => isPreconnected_edge M hA,
    hin _ fun A hA => isPreconnected_edge M (M.distinguished_subset hA)] at h
  exact (isStar_image_iff hK hu rfl rfl
    (BordismPresentation.Markings.isConnected_of_isCutComponent hU).nonempty).1 h

/-- The marking glued from maximal markings is maximal. -/
theorem isMaximal_glue (hM : IsMaximal M) (hR : IsMaximal R) : IsMaximal (glue hK M R) := by
  have hMc := fun c hc => isPreconnected_curve M (c := c) hc
  have hMe := fun A hA => isPreconnected_edge M (A := A) hA
  have h := inter_sUnion_join (G := R.curves) hK hMc
  have hKc : IsClopen ((K : Set S)ᶜ) := ⟨K.isOpen.isClosed_compl, hK.isOpen_compl⟩
  intro U hU
  obtain ⟨x, hx⟩ := (BordismPresentation.Markings.isConnected_of_isCutComponent hU).nonempty
  by_cases hxK : x ∈ K
  · have hUK : U ⊆ K := subset_of_isPreconnected hK
      (BordismPresentation.Markings.isConnected_of_isCutComponent hU).isPreconnected ⟨x, hx, hxK⟩
    obtain ⟨U, rfl⟩ : ∃ U₀ : Set K, Subtype.val '' U₀ = U :=
      ⟨Subtype.val ⁻¹' U, image_preimage_eq_of_subset (by rwa [Subtype.range_coe])⟩
    have hU' : IsCutComponent I R.curves U :=
      (isCutComponent_image_iff hK preimage_sUnion_join).1 hU
    show IsStar X _ _ _ (seamsIn (join K M.edges R.edges) _)
      (seamsIn (join K M.distinguished R.distinguished) _)
    rw [seamsIn_join_image, seamsIn_join_image]
    refine (isStar_image_iff hK preimage_sUnion_join
      (inPart_join fun A hA => nonempty_of_mem M (.inl hA)) ?_
      (BordismPresentation.Markings.isConnected_of_isCutComponent hU').nonempty).2 (hR U hU')
    ext y
    constructor
    · rintro (⟨-, hy⟩ | ⟨z, hz, e⟩)
      · exact absurd y.2 hy
      · exact Subtype.val_injective e ▸ hz
    · exact fun hy => .inr (mem_image_of_mem _ hy)
  · have hUK : U ⊆ (K : Set S)ᶜ :=
      (BordismPresentation.Markings.isConnected_of_isCutComponent hU).isPreconnected.subset_isClopen
        hKc ⟨x, hx, hxK⟩
    have hd : Disjoint U K := disjoint_left.2 hUK
    have hU' : IsCutComponent I M.curves U := isCutComponent_of_inter_eq hKc h.symm hU hUK
    show IsStar X _ _ _ (seamsIn (join K M.edges R.edges) _)
      (seamsIn (join K M.distinguished R.distinguished) _)
    rw [seamsIn_join_of_disjoint hK hMe hd,
      seamsIn_join_of_disjoint hK (fun A hA => hMe A (M.distinguished_subset hA)) hd]
    rcases hM U hU' with ⟨r, a, G, D, φ, ha, hG, hφ, rfl, hE, hD⟩ | hT
    · exact .inl ⟨r, a, G, D, φ, ha, hG, isPieceChart_of_inter_eq hKc hG hφ ⟨x, hx, hxK⟩ h
        (fun c hc hcK => .inl ⟨hc, disjoint_left.2 hcK⟩)
        (fun p hp => hp.1.imp (fun hp' => .inl ⟨hp', hp.2⟩) id), rfl, hE, hD⟩
    · exact .inr hT

variable [FiniteDimensional ℝ E] [T2Space S]

/-- **Maximal markings which are joined in a part are joined in the surface.** -/
theorem isJoined_glue (hM : IsMaximal M) (h : IsJoined R R') :
    IsJoined (glue hK M R) (glue hK M R') := fun r hr =>
  h (fun R R' => r (glue hK M R) (glue hK M R'))
    { symm := hr.symm
      trans := hr.trans
      isotopy := fun hR h => hr.isotopy (isMaximal_glue hK hM hR) (glue_equiv hK M h)
      distinguished := fun hR hR' h1 h2 h3 => hr.distinguished (isMaximal_glue hK hM hR)
        (isMaximal_glue hK hM hR') (congrArg (join K M.curves) h1)
        (congrArg (fun P => M.points \ K ∪ Subtype.val '' P) h2) (congrArg (join K M.edges) h3)
      removal := fun hR hR' h => hr.removal (isMaximal_glue hK hM hR) (isMaximal_glue hK hM hR')
        (isFMove_glue hK M h)
      braiding := fun hR hR' h => hr.braiding (isMaximal_glue hK hM hR) (isMaximal_glue hK hM hR')
        (isBraidingMove_glue hK M h)
      fusion := fun hR hR' h => hr.fusion (isMaximal_glue hK hM hR) (isMaximal_glue hK hM hR')
        (isAMove_glue hK M h)
      sMove := fun hR hR' h => hr.sMove (isMaximal_glue hK hM hR) (isMaximal_glue hK hM hR')
        (isSMove_glue hK M h) }

/-- **All maximal markings are joined when this holds for the components.** -/
theorem isJoined_of_components
    (h : ∀ (K : Opens S) (hK : IsClosed (K : Set S)), IsConnected (K : Set S) →
      ∀ R R' : Marking (part X K hK), IsMaximal R → IsMaximal R' → IsJoined R R')
    {M M' : Marking X} (hM : IsMaximal M) (hM' : IsMaximal M') : IsJoined M M' := by
  refine (rel_of_components (P := IsMaximal)
    (r := fun M N => IsMaximal M → IsMaximal N ∧ IsJoined M N)
    (fun M hM => ⟨hM, isMoveRelation_isJoined.isotopy hM (Setoid.refl M)⟩)
    (fun M N L h1 h2 hM => ⟨(h2 (h1 hM).1).1, isMoveRelation_isJoined.trans (h1 hM).2
      (h2 (h1 hM).1).2⟩) (fun K hK hc N L hN hL => ?_) hM hM' hM).2
  have hL' := isMaximal_glue hK hN (isMaximal_restrict hK hL)
  refine ⟨hL', fun _ => ⟨hL', ?_⟩⟩
  have := isJoined_glue hK hN (h K hK hc _ _ (isMaximal_restrict hK hN) (isMaximal_restrict hK hL))
  rwa [glue_restrict] at this

end FurtherTheorems.MaximalMarkings
