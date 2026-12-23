/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.InfinityCat.EssentialImage
import Canon.Lemmas.InfinityCat.FullyFaithfulPostcomp
import Canon.Lemmas.InfinityCat.LeftAdjointImageTransfer
import Canon.Lemmas.InfinityCat.Proofs.DiagramEquivalence

/-!
# The spaces of diagrams of a fully faithful functor

Composition with a fully faithful functor is an equivalence from the space of diagrams in its source
onto a union of path components of the space of diagrams in its target.

## Main result

* `InfinityCat.isComponentEquivalence_coreMap_ihom`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {C D : SSet.{u}} [Quasicategory D]

/-- A full inclusion whose image is closed under equivalence is on cores the inclusion of a union of
path components. -/
theorem isPathComponentInclusion_coreMap_of_isFullInclusion [Quasicategory C] {i : C ⟶ D}
    (hi : IsFullInclusion i)
    (hr : ∀ {a b : D _⦋0⦌} (e : Edge a b), IsInvertibleEdge e → a ∈ Set.range (i.app (op ⦋0⦌)) →
      b ∈ Set.range (i.app (op ⦋0⦌))) :
    CobordismLurie.IsPathComponentInclusion (coreMap i) := by
  refine ⟨fun d x y h => Subtype.ext (hi.app_injective (congrArg Subtype.val h)),
    fun {m} s v ⟨x, hx⟩ => ?_⟩
  have hs : s.1 ∈ (fullSubcomplex D (Set.range (i.app (op ⦋0⦌)))).obj _ :=
    FoundationalLemmas.PrL.mem_fullSubcomplex_of_mem_core (fun e he => ⟨hr e he, fun h => by
      obtain ⟨f, hf⟩ := exists_isInvertibleEdge_symm he
      exact hr f hf h⟩) s.2 ⟨x.1, congrArg Subtype.val hx⟩
  obtain ⟨g, hg⟩ := hi.exists_lift (yonedaEquiv.symm s.1) fun t => hs (stdSimplex.objEquiv t)
  have hg' : i.app _ (yonedaEquiv g) = s.1 := by
    rw [← yonedaEquiv_comp, hg, Equiv.apply_symm_apply]
  refine ⟨⟨yonedaEquiv g, fun e => Generation.isInvertibleEdge_of_isFullInclusion hi _
    (isInvertibleEdge_of_edge_eq ?_ (s.2 e))⟩, Subtype.ext hg'⟩
  exact ((NatTrans.naturality_apply i e.op _).trans (congrArg (D.map e.op) hg')).symm

/-- **A fully faithful functor is an equivalence onto its essential image.** -/
theorem exists_isEquivalence_essentialImage [Quasicategory C] {F : C ⟶ D}
    (hF : SSet.Quasicategory.IsFullyFaithful F) :
    ∃ F' : C ⟶ (essentialImage F : SSet.{u}), F' ≫ (essentialImage F).ι = F ∧ IsEquivalence F' := by
  let T : Set (D _⦋0⦌) := {d | ∃ (c : C _⦋0⦌) (e : Edge (F.app _ c) d), IsInvertibleEdge e}
  have hT (c : C _⦋0⦌) : F.app _ c ∈ T := ⟨c, Edge.id _, isInvertibleEdge_id _⟩
  have hι : IsFullInclusion (fullSubcomplex D T).ι := isFullInclusion_infinityCat_fullSubcomplex T
  let F' : C ⟶ (fullSubcomplex D T : SSet.{u}) := Subcomplex.lift F (range_le_fullSubcomplex F hT)
  have hF' : F' ≫ (fullSubcomplex D T).ι = F := Subcomplex.lift_ι _ _
  have he : IsEquivalence F' := isEquivalence_of_isFullyFaithful
    (isFullyFaithful_of_comp_fullInclusion hι (by rwa [hF'])) fun d => by
      obtain ⟨c, e, he⟩ := (vertex_mem_fullSubcomplex_iff _).1 d.2
      obtain ⟨e', he'⟩ := exists_isInvertibleEdge_symm he
      exact ⟨c, Edge.mk ⟨e'.edge, mem_fullSubcomplex_of_edge e'
        ((vertex_mem_fullSubcomplex_iff _).1 d.2) (hT c)⟩ (Subtype.ext e'.src_eq)
        (Subtype.ext e'.tgt_eq), Generation.isInvertibleEdge_of_isFullInclusion hι _ he'⟩
  exact ⟨F', hF', he⟩

/-- An edge of diagrams that starts at a diagram of objects of the essential image and is invertible
ends at such a diagram. -/
theorem evalAt_mem_essentialImage {F : C ⟶ D} {K : SSet.{u}} {a b : ((ihom K).obj D) _⦋0⦌}
    (e : Edge a b) (he : IsInvertibleEdge e) (k : K _⦋0⦌)
    (ha : (SSet.evalAt D k).app _ a ∈ (essentialImage F).obj (op ⦋0⦌)) :
    (SSet.evalAt D k).app _ b ∈ (essentialImage F).obj (op ⦋0⦌) := by
  obtain ⟨c, f, hf⟩ := (vertex_mem_fullSubcomplex_iff _).1 ha
  exact (vertex_mem_fullSubcomplex_iff _).2
    ⟨c, exists_invertible_composite_edge hf (he.map (SSet.evalAt D k))⟩

/-- The diagrams of objects of an essential image are a union of path components. -/
theorem isPathComponentInclusion_coreMap_ihom_essentialImage (F : C ⟶ D) (K : SSet.{u}) :
    CobordismLurie.IsPathComponentInclusion (coreMap ((ihom K).map (essentialImage F).ι)) := by
  have : Quasicategory (essentialImage F : SSet.{u}) := quasicategory_fullSubcomplex _
  have hι : IsFullInclusion (essentialImage F).ι := isFullInclusion_infinityCat_fullSubcomplex _
  refine isPathComponentInclusion_coreMap_of_isFullInclusion (hι.ihom K) fun {a b} e he ha => ?_
  obtain ⟨a, rfl⟩ := ha
  refine hι.exists_ihom_app_eq b fun k => ⟨⟨_, evalAt_mem_essentialImage e he k ?_⟩, ?_⟩
  · exact ((SSet.evalAt (essentialImage F : SSet.{u}) k).app _ a).2
  · exact congrArg (fun k' => ((ihom.ev K).app D).app _ (k', b)) (const_app_vertex k b)

/-- **Diagrams in a fully faithful functor.**  Composition with a fully faithful functor is an
equivalence from the space of diagrams in its source onto a union of path components of the space of
diagrams in its target, those of the diagrams of objects of the essential image. -/
theorem isComponentEquivalence_coreMap_ihom [Quasicategory C] {F : C ⟶ D}
    (hF : SSet.Quasicategory.IsFullyFaithful F) (K : SSet.{u}) :
    Supplements.IsComponentEquivalence (coreMap ((ihom K).map F)) ∧
      ∀ v : (core ((ihom K).obj D) : SSet.{u}) _⦋0⦌,
        π₀.mk v ∈ Set.range (mapπ₀ (coreMap ((ihom K).map F))) ↔
          ∀ k : K _⦋0⦌, (SSet.evalAt D k).app _ v.1 ∈ (essentialImage F).obj (op ⦋0⦌) := by
  have : Quasicategory (essentialImage F : SSet.{u}) := quasicategory_fullSubcomplex _
  have hι : IsFullInclusion (essentialImage F).ι := isFullInclusion_infinityCat_fullSubcomplex _
  obtain ⟨F', hF', he⟩ := exists_isEquivalence_essentialImage hF
  have hw : HigherCat.IsWeakEquivalence (coreMap ((ihom K).map F')) :=
    (HigherCat.Bridge.isWeakEquivalence_iff _).1
      (isWeakEquivalence_coreMap_of_isEquivalence (he.ihom_map K))
  have hm : coreMap ((ihom K).map F') ≫ coreMap ((ihom K).map (essentialImage F).ι) =
      coreMap ((ihom K).map F) := by
    rw [← coreMap_comp, ← CategoryTheory.Functor.map_comp, hF']
  refine ⟨⟨_, _, _, hm, hw, isPathComponentInclusion_coreMap_ihom_essentialImage F K⟩,
    fun v => ⟨?_, fun hv => ?_⟩⟩
  · rintro ⟨x, hx⟩
    induction x with | mk a
    let P : π₀ (core ((ihom K).obj D) : SSet.{u}) → Prop := π₀.lift (X := core ((ihom K).obj D))
      (fun a => ∀ k : K _⦋0⦌, (SSet.evalAt D k).app _ a.1 ∈ (essentialImage F).obj (op ⦋0⦌))
      fun a b e => propext (by
        have he : IsInvertibleEdge (e.map (core ((ihom K).obj D)).ι) :=
          isInvertibleEdge_of_edge_eq (Functor.map_id_apply _ _ _) (e.edge.2 (𝟙 _))
        obtain ⟨e', he'⟩ := exists_isInvertibleEdge_symm he
        exact forall_congr' fun k =>
          ⟨evalAt_mem_essentialImage _ he k, evalAt_mem_essentialImage _ he' k⟩)
    have ha : P (mapπ₀ (coreMap ((ihom K).map F)) (π₀.mk a)) := fun k => by
      rw [← hm]
      exact ((SSet.evalAt (essentialImage F : SSet.{u}) k).app _ (((ihom K).map F').app _ a.1)).2
    rw [hx] at ha
    exact ha
  · obtain ⟨w, hv'⟩ := hι.exists_ihom_app_eq v.1 fun k => ⟨⟨_, hv k⟩,
      congrArg (fun k' => ((ihom.ev K).app D).app _ (k', v.1)) (const_app_vertex k v.1)⟩
    have hc : w ∈ (core ((ihom K).obj (essentialImage F : SSet.{u}))).obj (op ⦋0⦌) := fun e =>
      Generation.isInvertibleEdge_of_isFullInclusion (hι.ihom K) _ <| isInvertibleEdge_of_edge_eq
        ((NatTrans.naturality_apply ((ihom K).map (essentialImage F).ι) e.op w).trans
          (congrArg (((ihom K).obj D).map e.op) hv')).symm (v.2 e)
    obtain ⟨x, hx⟩ := hw.bijective_mapπ₀.2 (.mk ⟨w, hc⟩)
    refine ⟨x, ?_⟩
    rw [← hm, mapπ₀_comp_apply, hx]
    exact (mapπ₀_mk _ _).trans (congrArg π₀.mk (Subtype.ext hv'))

end InfinityCat
