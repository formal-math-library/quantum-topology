import Canon.Lemmas.InfinityCat.MappingClassesPoint
import Canon.InfinityCat.Equivalence
import Canon.Lemmas.InfinityCat.SectionsRestrictionMaps

/-!
# Homotopy equivalences of mapping spaces move along invertible edges

## Main results

* `InfinityCat.MappingClass.isHomotopyEquivalence_of_isInvertibleEdge`: whether a functor is a
  homotopy equivalence on the maps from `x` to `y` depends on `y` up to invertible edges only.
* `InfinityCat.MappingClass.isHomotopyEquivalence_mapSpaceMap_of_comp_left`: cancellation.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SimplicialCategory
open SSet.Truncated (mapHomotopyCategory)
open InfinityCat.MapEdge (mapVertex)

noncomputable section

namespace InfinityCat.MappingClass

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] {x y y' : C _⦋0⦌}

/-- The constant homotopy of an invertible edge is an isomorphism. -/
theorem isIso_constCls (K : SSet.{u}) {e : Edge y y'} (he : IsInvertibleEdge e) :
    IsIso (constCls K e) := by
  obtain ⟨g, l, ⟨s⟩, ⟨t⟩⟩ := he
  have hg := (constCls_comp (K := K) s).trans (constCls_id K y)
  have hl := (constCls_comp (K := K) t).trans (constCls_id K y')
  refine ⟨constCls K g, hg, ?_⟩
  rwa [show constCls K g = constCls K l from by
    rw [← Category.id_comp (constCls K g), ← hl, Category.assoc, hg, Category.comp_id]]

/-- A functor that is bijective on classes from every simplicial set is a homotopy equivalence on
a mapping space. -/
theorem isHomotopyEquivalence_mapSpaceMap_of_bijective (F : C ⟶ D)
    (h : ∀ K : SSet.{u}, Function.Bijective
      (fun m : Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom K C))
          (mapVertex (SSet.const x)) ⟶
        Truncated.HomotopyCategory.mk (mapVertex (SSet.const y)) =>
        (mapHomotopyCategory ((truncation 2).map (postcomp F))).map m)) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap F x y) := by
  refine isHomotopyEquivalence_of_homotopy _ (fun K g g' hg => ?_) (fun K k => ?_)
  · have e : cls (g ≫ mapSpaceMap F x y) = cls (g' ≫ mapSpaceMap F x y) := cls_eq_cls_iff.2 hg
    exact cls_eq_cls_iff.1 ((h K).1
      ((eqToHom_conj_bijective (obj_mk_const F x).symm (obj_mk_const F y)).1
        ((cls_comp_mapSpaceMap F g).trans (e.trans (cls_comp_mapSpaceMap F g').symm))))
  · obtain ⟨m', hm'⟩ :=
      (eqToHom_conj_bijective (obj_mk_const F x).symm (obj_mk_const F y)).2 (cls k)
    obtain ⟨m, rfl⟩ := (h K).2 m'
    obtain ⟨g, rfl⟩ := exists_cls_eq m
    exact ⟨g, cls_eq_cls_iff.1 ((cls_comp_mapSpaceMap F g).symm.trans hm')⟩

/-- **Being a homotopy equivalence on maps depends on the target up to invertible edges.** -/
theorem isHomotopyEquivalence_of_isInvertibleEdge (F : C ⟶ D) {e : Edge y y'}
    (he : IsInvertibleEdge e)
    (h : InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap F x y)) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap F x y') := by
  refine isHomotopyEquivalence_mapSpaceMap_of_bijective F fun K => ?_
  have := isIso_constCls K he
  let G := mapHomotopyCategory ((truncation 2).map (postcomp (K := K) F))
  have hb := bijective_of_isHomotopyEquivalence (K := K) F h
  refine ⟨fun a b hab => ?_, fun n => ?_⟩
  · refine (cancel_mono (inv (constCls K e))).1 (hb.1 ?_)
    change G.map (a ≫ _) = G.map (b ≫ _)
    rw [G.map_comp, G.map_comp, show G.map a = G.map b from hab]
  · obtain ⟨m, hm⟩ := hb.2 (n ≫ inv (G.map (constCls K e)))
    change G.map m = _ at hm
    exact ⟨m ≫ constCls K e, by
      change G.map (m ≫ _) = n
      rw [G.map_comp, hm, Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩

omit [Quasicategory C] in
/-- A functor after one that is a homotopy equivalence on a mapping space is one where the
composite is. -/
theorem isHomotopyEquivalence_mapSpaceMap_of_comp_left {E : SSet.{u}} [Quasicategory E]
    {F : C ⟶ D} {G : D ⟶ E} (hF : InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap F x y))
    (h : InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap (F ≫ G) x y)) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap G (F.app _ x) (F.app _ y)) := by
  have key : mapSpaceMap (F ≫ G) x y = mapSpaceMap F x y ≫ mapSpaceMap G _ _ := by
    refine mapSpace.hom_ext ?_
    have hf := arrows_comp_mapSpaceMap F (𝟙 (C.mapSpace x y))
    have hfg := arrows_comp_mapSpaceMap (F ≫ G) (𝟙 (C.mapSpace x y))
    simp only [Category.id_comp] at hfg hf
    refine hfg.trans ?_
    exact (Category.assoc _ F G).symm.trans ((congrArg (· ≫ G) hf).symm.trans
      (arrows_comp_mapSpaceMap G (mapSpaceMap F x y)).symm)
  exact MapSpace.isHomotopyEquivalence_of_isWeakEquivalence
    ((IsHomotopyEquivalence.isWeakEquivalence hF).of_comp_left
      (key ▸ IsHomotopyEquivalence.isWeakEquivalence h))

end InfinityCat.MappingClass
