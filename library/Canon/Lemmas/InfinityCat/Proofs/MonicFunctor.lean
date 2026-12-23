/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bordism.Higher.FramedLoopComponents
import Canon.Lemmas.CobordismGeneral.Localisation.MappingSpaceComponents
import Canon.Lemmas.InfinityCat.EdgeSubcomplexEquivalence
import Canon.Lemmas.InfinityCat.EdgeSubcomplexMapSpace
import Canon.Lemmas.InfinityCat.FullyFaithfulPostcomp
import Canon.Lemmas.Supplements.CobordismAction.Proofs.LiftedNerve

/-!
# Monic functors of infinity-categories

A functor of infinity-categories is monic when its maps of mapping spaces are equivalences onto path
components and the isomorphisms between its values come from arrows.  It is then an equivalence onto
a subcategory that is closed under isomorphism.

See more: Lurie, *Higher topos theory*, 5.5.6.

## Main definitions

* `InfinityCat.IsMonic F`: the functor `F` is monic.

## Main results

* `InfinityCat.IsMonic.exists_isEquivalence`: the equivalence onto a subcategory.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

section Values

variable {C D : Type*} [Category C] [Category D] {H : C ⥤ D}
  (h : ∀ {x y : C} (i : H.obj x ≅ H.obj y), ∃ f : x ⟶ y, H.map f = i.hom)

omit h in
/-- A morphism isomorphic to a value of a functor. -/
theorem exists_iso_comp_of_map_top {U V : D} {t : U ⟶ V} (ht : (⊤ : MorphismProperty C).map H t) :
    ∃ (x y : C) (s : x ⟶ y) (a : H.obj x ≅ U) (b : H.obj y ≅ V), a.hom ≫ t = H.map s ≫ b.hom := by
  obtain ⟨x, y, s, -, ⟨e⟩⟩ := ht
  exact ⟨x, y, s, Arrow.leftFunc.mapIso e, Arrow.rightFunc.mapIso e, Arrow.w e.hom⟩

include h

/-- Let the isomorphisms between values of a functor come from morphisms.  Then the morphisms
isomorphic to values are closed under composition. -/
theorem isStableUnderComposition_map_top :
    MorphismProperty.IsStableUnderComposition ((⊤ : MorphismProperty C).map H) where
  comp_mem {X Y Z} f g hf hg := by
    obtain ⟨x, y, s, a, b, hs⟩ := exists_iso_comp_of_map_top hf
    obtain ⟨x', y', s', a', b', hs'⟩ := exists_iso_comp_of_map_top hg
    obtain ⟨k, hk⟩ := h (b ≪≫ a'.symm)
    refine ⟨x, y', s ≫ k ≫ s', trivial, ⟨Arrow.isoMk a b' ?_⟩⟩
    simp [hk, ← hs', reassoc_of% hs]

/-- Such morphisms between values are values. -/
theorem exists_map_eq_of_map_top {x y : C} {t : H.obj x ⟶ H.obj y}
    (ht : (⊤ : MorphismProperty C).map H t) : ∃ f : x ⟶ y, H.map f = t := by
  obtain ⟨x', y', s, a, b, hs⟩ := exists_iso_comp_of_map_top ht
  obtain ⟨k, hk⟩ := h a.symm
  obtain ⟨l, hl⟩ := h b
  exact ⟨k ≫ s ≫ l, by simp [hk, hl, ← hs]⟩

end Values

variable {X Y : SSet.{u}}

/-- A functor of infinity-categories is *monic* if its maps of mapping spaces are equivalences onto
path components and the isomorphisms between its values come from arrows. -/
structure IsMonic (F : X ⟶ Y) : Prop where
  isComponentEquivalence (x y : X _⦋0⦌) : Supplements.IsComponentEquivalence (mapSpaceMap F x y)
  exists_edge {x y : X _⦋0⦌} (e : Edge (F.app _ x) (F.app _ y)) : IsInvertibleEdge e →
    ∃ f : Edge x y, edgeClass (f.map F) = edgeClass e

/-- The arrows that are isomorphic to values of a functor, in the homotopy category. -/
def valueArrows (F : X ⟶ Y) : MorphismProperty ((truncation 2).obj Y).HomotopyCategory :=
  (⊤ : MorphismProperty _).map (mapHomotopyCategory ((truncation 2).map F))

instance (F : X ⟶ Y) : (valueArrows F).RespectsIso :=
  inferInstanceAs (((⊤ : MorphismProperty _).map _).RespectsIso)

/-- The invertible edges out of objects of a subcategory closed under isomorphism are in it. -/
theorem edge_mem_of_isInvertibleEdge [Quasicategory Y]
    {W : MorphismProperty ((truncation 2).obj Y).HomotopyCategory} [W.RespectsIso] {a b : Y _⦋0⦌}
    (e : Edge a b) (he : IsInvertibleEdge e)
    (ha : a ∈ (edgeSubcomplex Y (edgesIn W)).obj (op ⦋0⦌)) :
    e.edge ∈ (edgeSubcomplex Y (edgesIn W)).obj (op ⦋1⦌) := by
  have hi : IsIso (edgeClass e) := (isInvertibleEdge_iff_isIso_class e).1 he
  have h₁ := MorphismProperty.RespectsIso.postcomp W (edgeClass e) _
    ((mem_edgeSubcomplex_edgesIn_iff a).1 ha)
  have h₂ := MorphismProperty.RespectsIso.precomp W (inv (edgeClass e)) _ h₁
  rw [Category.id_comp] at h₁ h₂
  rw [IsIso.inv_hom_id] at h₂
  exact edge_mem_edgeSubcomplex (x := ⟨a, ha⟩) (y := ⟨b, (mem_edgeSubcomplex_edgesIn_iff b).2 h₂⟩) e
    ((edge_mem_edgesIn_iff e).2 h₁)

/-- The edges of a subcategory closed under isomorphism that are invertible in the infinity-category
are invertible. -/
theorem isInvertibleEdge_edgesIn [Quasicategory Y]
    {W : MorphismProperty ((truncation 2).obj Y).HomotopyCategory} [W.RespectsIso]
    {x y : (edgeSubcomplex Y (edgesIn W) : SSet.{u}) _⦋0⦌} (e : Edge x y)
    (he : IsInvertibleEdge (e.map (edgeSubcomplex Y (edgesIn W)).ι)) : IsInvertibleEdge e :=
  isInvertibleEdge_edgeSubcomplex e he fun g hg =>
    edge_mem_of_mem_edgeSubcomplex (edge_mem_of_isInvertibleEdge g hg y.2)

/-- The part of a simplicial set over a subset of a set is a union of path components. -/
theorem isPathComponentInclusion_of_isPullback {A B : SSet.{u}} {S : Type u} {T : S → Prop}
    {m : A ⟶ B} {p : A ⟶ (Functor.const _).obj {s // T s}} {c : B ⟶ (Functor.const _).obj S}
    (h : IsPullback m p c ((Functor.const _).map (↾ Subtype.val))) :
    CobordismLurie.IsPathComponentInclusion m := by
  have hl (L) := (Limits.Types.isPullback_iff _ _ _ _).1 (h.map ((evaluation _ _).obj L))
  have hw (L a) : c.app L (m.app L a) = (p.app L a).1 :=
    ConcreteCategory.congr_hom (hl L).1 a
  refine ⟨fun L a b h => (hl L).2.1 a b ⟨h, Subtype.ext ?_⟩, ?_⟩
  · exact (hw L a).symm.trans ((congrArg _ h).trans (hw L b))
  · rintro k s v ⟨a, ha⟩
    have hs : T (c.app _ s) := by
      have h := NatTrans.naturality_apply c v.op s
      have h' := (congrArg (c.app _) ha).symm.trans (hw _ a)
      exact (congrArg T (h.symm.trans h')).mpr (p.app _ a).2
    obtain ⟨b, hb, -⟩ := (hl (op ⦋k⦌)).2.2 s ⟨_, hs⟩ rfl
    exact ⟨b, hb⟩

/-- The arrows of a subcategory are a union of path components of the mapping space. -/
theorem isPathComponentInclusion_mapSpaceMap [Quasicategory Y]
    {W : MorphismProperty ((truncation 2).obj Y).HomotopyCategory} [W.IsStableUnderComposition]
    (x y : (edgeSubcomplex Y (edgesIn W) : SSet.{u}) _⦋0⦌) :
    CobordismLurie.IsPathComponentInclusion
      (mapSpaceMap (edgeSubcomplex Y (edgesIn W)).ι x y) := by
  obtain ⟨p, hp⟩ := exists_isPullback_mapSpaceMap x y
  exact isPathComponentInclusion_of_isPullback hp

/-- Every edge is a point of the mapping space. -/
theorem exists_mapSpace_edge_eq {x y : Y _⦋0⦌} (f : Edge x y) :
    ∃ g : Δ[0] ⟶ Y.mapSpace x y, mapSpace.edge g = f := by
  refine ⟨mapSpace.ofArrows (fst _ _ ≫ SSet.yonedaEquiv.symm f.edge) ?_ ?_, Edge.ext ?_⟩
  · rw [lift_fst_assoc, const_comp, yonedaEquiv_symm_app_zero, f.src_eq]
  · rw [lift_fst_assoc, const_comp, yonedaEquiv_symm_app_one, f.tgt_eq]
  · refine (congrArg (fun h => SSet.yonedaEquiv (_ ≫ h)) (mapSpace.arrows_ofArrows _ _ _)).trans ?_
    rw [lift_fst_assoc, Category.id_comp, Equiv.apply_symm_apply]

/-- The edge of the image of a point of a mapping space. -/
theorem edge_mapSpaceMap_app (F : X ⟶ Y) {x y : X _⦋0⦌} (v : (X.mapSpace x y) _⦋0⦌) :
    mapSpace.edge (SSet.yonedaEquiv.symm ((mapSpaceMap F x y).app _ v)) =
      (mapSpace.edge (SSet.yonedaEquiv.symm v)).map F := by
  refine (congrArg mapSpace.edge (SSet.yonedaEquiv_symm_comp v _).symm).trans (Edge.ext ?_)
  refine (congrArg (fun h => SSet.yonedaEquiv (_ ≫ h)) (arrows_comp_mapSpaceMap F _)).trans ?_
  exact (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans (SSet.yonedaEquiv_comp _ F)

variable {F : X ⟶ Y} [Quasicategory Y] (hF : IsMonic F)

include hF

/-- The isomorphisms between values of a monic functor are values. -/
theorem IsMonic.exists_map_eq {x y : ((truncation 2).obj X).HomotopyCategory}
    (i : (mapHomotopyCategory ((truncation 2).map F)).obj x ≅
      (mapHomotopyCategory ((truncation 2).map F)).obj y) :
    ∃ f, (mapHomotopyCategory ((truncation 2).map F)).map f = i.hom := by
  obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective x
  obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective y
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (x := F.app _ x) (y := F.app _ y) i.hom
  have hi : IsIso (HomotopyCategory.homMk e.toTruncated) := by
    rw [he]
    exact Iso.isIso_hom i
  obtain ⟨f, hf⟩ := hF.exists_edge e ((isInvertibleEdge_iff_isIso_class e).2 hi)
  exact ⟨edgeClass f, hf.trans he⟩

/-- The arrows isomorphic to values of a monic functor are closed under composition. -/
theorem IsMonic.isStableUnderComposition_valueArrows :
    (valueArrows F).IsStableUnderComposition :=
  isStableUnderComposition_map_top hF.exists_map_eq

/-- **A monic functor is an equivalence onto a subcategory** that is closed under isomorphism. -/
theorem IsMonic.exists_isEquivalence [Quasicategory X] :
    ∃ F' : X ⟶ (edgeSubcomplex Y (edgesIn (valueArrows F)) : SSet.{u}),
      F' ≫ (edgeSubcomplex Y (edgesIn (valueArrows F))).ι = F ∧ IsEquivalence F' := by
  have := hF.isStableUnderComposition_valueArrows
  let W := edgeSubcomplex Y (edgesIn (valueArrows F))
  have : Quasicategory (W : SSet.{u}) := quasicategory_edgesIn
  have hr : Subcomplex.range F ≤ W := range_le_edgeSubcomplex _ _ fun w => by
    refine (edge_mem_edgesIn_iff ((Edge.mk' w).map F)).2 ?_
    exact MorphismProperty.map_mem_map _ _ (edgeClass (Edge.mk' w)) trivial
  let F' : X ⟶ (W : SSet.{u}) := Subcomplex.lift F hr
  have hF' : F' ≫ W.ι = F := Subcomplex.lift_ι _ _
  refine ⟨F', hF', isEquivalence_of_isFullyFaithful (F := F')
    ((FoundationalLemmas.FullyFaithful.isFullyFaithful_iff_infinityCat _).2
      (isFullyFaithful_iff.2 fun x y =>
        MapSpace.isHomotopyEquivalence_of_isWeakEquivalence ?_)) fun d => ?_⟩
  · have hι := CobordismLurie.isPathComponentInclusion_iff.1
      (isPathComponentInclusion_mapSpaceMap (W := valueArrows F) (F'.app _ x) (F'.app _ y))
    have hc : Supplements.IsComponentEquivalence (mapSpaceMap (F' ≫ W.ι) x y) := by
      rw [hF']
      exact hF.isComponentEquivalence x y
    refine (HigherCat.isWeakEquivalence_toMetComponents_comp_mono_iff (fun c => ?_) hι).1
      (Supplements.isComponentEquivalence_iff_toMetComponents.1
        (cast (congrArg Supplements.IsComponentEquivalence (mapSpaceMap_comp F' W.ι x y)) hc))
    obtain ⟨v, rfl⟩ := π₀.mk_surjective c
    let e := mapSpace.edge (SSet.yonedaEquiv.symm v)
    have he := (edge_mem_edgesIn_iff (e.map W.ι)).1 (edge_mem_of_mem_edgeSubcomplex e.edge.2)
    obtain ⟨t, ht⟩ := exists_map_eq_of_map_top (x := HomotopyCategory.mk x)
      (y := HomotopyCategory.mk y) hF.exists_map_eq (t := edgeClass (e.map W.ι)) he
    obtain ⟨f, rfl⟩ := TwoCells.exists_homMk_eq t
    obtain ⟨g, rfl⟩ := exists_mapSpace_edge_eq f
    refine ⟨π₀.mk (SSet.yonedaEquiv g), hι.injective_mapπ₀ ?_⟩
    rw [mapπ₀_mk, mapπ₀_mk, mapπ₀_mk]
    refine CobordismGeneral.Localisation.π₀_mk_eq_of_homMk_edge_eq _ _ ?_
    rw [edge_mapSpaceMap_app, edge_mapSpaceMap_app, edge_mapSpaceMap_app, Equiv.symm_apply_apply]
    exact ht
  · have hd := (mem_edgeSubcomplex_edgesIn_iff d.1).1 d.2
    obtain ⟨x, y, s, a, b, -⟩ := exists_iso_comp_of_map_top hd
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective x
    obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (x := d.1) (y := F.app _ x) a.inv
    have hi : IsIso (HomotopyCategory.homMk e.toTruncated) := by
      rw [he]
      exact Iso.isIso_inv a
    have hi' := (isInvertibleEdge_iff_isIso_class e).2 hi
    let e' : Edge d (F'.app _ x) := Edge.mk ⟨e.edge, edge_mem_of_isInvertibleEdge e hi' d.2⟩
      (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
    exact ⟨x, e', isInvertibleEdge_edgesIn e' (isInvertibleEdge_of_edge_eq (f := e) rfl hi')⟩

end InfinityCat
