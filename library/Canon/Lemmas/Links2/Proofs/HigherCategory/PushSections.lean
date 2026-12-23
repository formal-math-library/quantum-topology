import Canon.Lemmas.Links2.Proofs.HigherCategory.NerveSectionSpace
import Canon.Published3.InfinityCat.RelativeNerve
import Mathlib.CategoryTheory.LocallyCartesianClosed.Sections

/-!
# Pushing sections of relative nerves forward

A map `φ : F ⟶ G` of diagrams on `I` takes the sections over `p : X ⟶ nerve I` of the relative
nerve of `F` to those of the relative nerve of `G`. For the proofs this is the map
`Canon.NerveSection.pushSpace φ` of simplicial sets of sections. It is the value of Mathlib's
functor of sections `CategoryTheory.Over.sections` at the base change along `p` of the official map
of relative nerves.

## Main definitions and results

* `Published2.Links.HigherCategory.overSectionsIso`: the simplicial set of sections of the proofs is
  the object of sections of the base change.
* `Published2.Links.HigherCategory.pushSpace_comp_overSectionsIso`: the maps agree.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite
  InfinityCat
open Canon (NerveSection)
open Published3 (relativeNerveFunctor)

noncomputable section

namespace Published2.Links.HigherCategory

section Sections

variable {S P : SSet.{u}}

/-- The constant map at the identity is Mathlib's point of the maps from `S` to `S`. -/
theorem const_homVertex_id (Z : SSet.{u}) :
    (SSet.const (homVertex_o (𝟙 S)) : Z ⟶ _) = toUnit Z ≫ curryRightUnitorHom S := by
  rw [toUnit_comp_curryRightUnitorHom]
  have h : (SSet.const (homVertex_o (𝟙 S)) : Z ⟶ _) =
      SSet.const (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) ≫ MonoidalClosed.curry (fst S Δ[0] ≫ 𝟙 S) :=
    rfl
  rw [h, ← MonoidalClosed.curry_natural_left, Category.comp_id, whiskerLeft_fst]

/-- The official simplicial set of sections is the fibre of the maps over the identity. -/
theorem isPullback_sectionSpace (a : P ⟶ S) : IsPullback (InfinityCat.sectionSpace a).ι (toUnit _)
    ((ihom S).map a) (curryRightUnitorHom S) := by
  have h {Z : SSet.{u}} (f : Z ⟶ (ihom S).obj P) (hf : f ≫ (ihom S).map a =
      toUnit Z ≫ curryRightUnitorHom S) : Subcomplex.range f ≤ InfinityCat.sectionSpace a := by
    rintro m - ⟨z, rfl⟩
    refine (Quasicategory.mem_sectionSpace_iff a _).2 ?_
    rw [← const_homVertex_id] at hf
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hf m) z
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => Subcomplex.lift s.fst (h s.fst
    (s.condition.trans (congrArg (· ≫ _) (toUnit_unique _ _))))) (fun s => rfl)
    (fun s => toUnit_unique _ _) fun s m hm _ => ?_⟩⟩
  · rw [← const_homVertex_id]
    exact SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z =>
      (Quasicategory.mem_sectionSpace_iff a _).1 z.2
  · exact (cancel_mono (InfinityCat.sectionSpace a).ι).1 hm

variable [ChosenPullbacksAlong (curryRightUnitorHom S)]

/-- The simplicial set of sections is Mathlib's object of sections, for every choice of the
pullbacks. -/
def sectionSpaceOverIso (a : P ⟶ S) : (InfinityCat.sectionSpace a : SSet.{u}) ≅
    ChosenPullbacksAlong.pullbackObj ((ihom S).map a) (curryRightUnitorHom S) :=
  (isPullback_sectionSpace a).isoIsPullback _ _ (ChosenPullbacksAlong.isPullback _ _)

/-- The isomorphism forgets that a section is a section. -/
@[reassoc]
theorem sectionSpaceOverIso_hom_fst (a : P ⟶ S) :
    (sectionSpaceOverIso a).hom ≫ ChosenPullbacksAlong.fst _ _ = (InfinityCat.sectionSpace a).ι :=
  IsPullback.isoIsPullback_hom_fst _ _ (isPullback_sectionSpace a) _

/-- Two maps into the sections of the base change of a map `q` are equal if they are equal as maps
into the total space of `q`. -/
theorem sections_hom_ext {a : P ⟶ S} {R T : SSet.{u}} {b : P ⟶ R} {p : S ⟶ T} {q : R ⟶ T}
    (sq : IsPullback a b p q) {W : SSet.{u}}
    {f g : W ⟶ ChosenPullbacksAlong.pullbackObj ((ihom S).map a) (curryRightUnitorHom S)}
    (h : f ≫ ChosenPullbacksAlong.fst _ _ ≫ (ihom S).map b =
      g ≫ ChosenPullbacksAlong.fst _ _ ≫ (ihom S).map b) : f = g := by
  have hs : f ≫ ChosenPullbacksAlong.snd _ _ = g ≫ ChosenPullbacksAlong.snd _ _ :=
    toUnit_unique _ _
  refine ChosenPullbacksAlong.hom_ext _ _ ((sq.map (ihom S)).hom_ext ?_ ?_) hs
  · rw [Category.assoc, Category.assoc, ChosenPullbacksAlong.condition, reassoc_of% hs]
  · rwa [Category.assoc, Category.assoc]

/-- Mathlib's functor of sections composes sections with maps. -/
theorem sections_map_fst {A A' : Over S} (u : A ⟶ A') {R R' : SSet.{u}} {b : A.left ⟶ R}
    {b' : A'.left ⟶ R'} {r : R ⟶ R'} (h : u.left ≫ b' = b ≫ r) :
    (Over.sections S).map u ≫ ChosenPullbacksAlong.fst _ _ ≫ (ihom S).map b' =
      (ChosenPullbacksAlong.fst _ _ ≫ (ihom S).map b) ≫ (ihom S).map r := by
  rw [Category.assoc, ← Functor.map_comp, ← h, Functor.map_comp]
  exact ChosenPullbacksAlong.pullbackMap_fst_assoc (γ₃ := 𝟙 _)
    (by rw [Category.comp_id, ← Functor.map_comp, Over.w]) (by simp) _

end Sections

variable {I : Type} [SmallCategory I] {X : SSet.{0}} {p : X ⟶ nerve I} {F G : I ⥤ SSet.{u}}

/-- The map of relative nerves over the nerve given by a map of diagrams. -/
abbrev nerveMap (φ : F ⟶ G) : Export.relativeNerve (smallDiagram F) ⟶
    Export.relativeNerve (smallDiagram G) :=
  ((relativeNerveFunctor (AsSmall.{u} I)).map (Functor.whiskerLeft AsSmall.down φ)).left

/-- Pushing a section forward composes its map with the map of relative nerves. -/
theorem sectionMap_push (s : NerveSection p F) (φ : F ⟶ G) :
    sectionMap (s.push φ) = sectionMap s ≫ nerveMap φ := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨x⟩ => ?_
  refine Export.RelativeNerveSimplex.ext rfl (heq_of_eq (funext fun k => funext fun θ => ?_))
  refine Eq.trans (congrArg _ ?_) (NatTrans.naturality_apply (φ.app _) _ _).symm
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality _).symm _) _

/-- Pushing a section over a product with a simplex forward. -/
theorem familyMap_push {q : SimplexCategory}
    (t : NerveSection (fst X (stdSimplex.obj q) ≫ p) F) (φ : F ⟶ G) :
    familyMap (t.push φ) = familyMap t ≫ nerveMap φ :=
  (congrArg ((uliftProdIso X q).hom ≫ ·) (sectionMap_push t φ)).trans (Category.assoc _ _ _).symm

/-- Pushing sections forward composes their maps with the map of relative nerves. -/
theorem pushSpace_comp_toMaps (φ : F ⟶ G) :
    NerveSection.pushSpace φ ≫ toMaps p G ≫ Subcomplex.ι _ =
      toMaps p F ≫ Subcomplex.ι _ ≫ (ihom _).map (nerveMap φ) := by
  refine SSet.hom_ext fun ⟨⟨k⟩⟩ => ConcreteCategory.hom_ext _ _ fun t => ?_
  exact (congrArg (mapSimplex (k := k)) (familyMap_push t φ)).trans
    (InfinityCat.ihom_map_app_mapSimplex (nerveMap φ) _).symm

variable [ChosenPullbacksAlong (curryRightUnitorHom (SSet.uliftFunctor.{u, 0}.obj X))]

/-- A section, as a map into the base change, composes with the projection to the relative nerve to
the map of the section. -/
theorem sectionSpaceIso_hom_fst {P : SSet.{u}} {a : P ⟶ SSet.uliftFunctor.{u, 0}.obj X}
    {b : P ⟶ Export.relativeNerve (smallDiagram F)}
    (sq : IsPullback a b (SSet.uliftFunctor.map p ≫ (smallNerveIso I).hom)
      (Export.relativeNerve.proj (smallDiagram F))) :
    (sectionSpaceIso sq ≪≫ sectionSpaceOverIso a).hom ≫ ChosenPullbacksAlong.fst _ _ ≫
      (ihom _).map b = toMaps p F ≫ Subcomplex.ι _ := by
  rw [← sectionSpaceIso_hom_comp sq, Iso.trans_hom, Category.assoc,
    sectionSpaceOverIso_hom_fst_assoc, Category.assoc]
  rfl

variable (p F) in
/-- The base change along `p` of the relative nerve of a diagram. -/
abbrev baseChange : Over (SSet.uliftFunctor.{u, 0}.obj X) :=
  (Over.pullback (SSet.uliftFunctor.{u, 0}.map p ≫ (smallNerveIso.{u} I).hom)).obj
    ((relativeNerveFunctor (AsSmall.{u} I)).obj (smallDiagram F))

variable (p F) in
/-- The simplicial set of sections of the proofs is the value of Mathlib's functor of sections at
the base change of the relative nerve. -/
def overSectionsIso : NerveSection.sectionSpace p F ≅ (Over.sections _).obj (baseChange p F) :=
  sectionSpaceIso (IsPullback.of_hasPullback _ _).flip ≪≫ sectionSpaceOverIso _

/-- **Pushing sections forward** along a map of diagrams is the value of Mathlib's functor of
sections at the base change of the map of relative nerves. -/
theorem pushSpace_comp_overSectionsIso (φ : F ⟶ G) :
    NerveSection.pushSpace φ ≫ (overSectionsIso p G).hom =
      (overSectionsIso p F).hom ≫ (Over.sections _).map ((Over.pullback _).map
        ((relativeNerveFunctor (AsSmall.{u} I)).map (Functor.whiskerLeft AsSmall.down φ))) := by
  refine sections_hom_ext (IsPullback.of_hasPullback _ _).flip ?_
  refine (Category.assoc _ _ _).trans ((congrArg (NerveSection.pushSpace φ ≫ ·)
    (sectionSpaceIso_hom_fst _)).trans ((pushSpace_comp_toMaps φ).trans ?_))
  refine Eq.symm ((Category.assoc _ _ _).trans ((congrArg ((overSectionsIso p F).hom ≫ ·)
    (sections_map_fst _ (pullback.lift_fst _ _ _))).trans ?_))
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (sectionSpaceIso_hom_fst _))).trans ?_
  exact Category.assoc _ _ _

end Published2.Links.HigherCategory
