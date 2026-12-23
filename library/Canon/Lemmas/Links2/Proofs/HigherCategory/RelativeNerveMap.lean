import Canon.Bridge.Proofs.InfinityCat.Directions.Cells
import Canon.Lemmas.Links2.Proofs.HigherCategory.RelativeNerveBase
import Canon.Published3.InfinityCat.RelativeNerve

/-!
# Maps of relative nerves

A natural transformation of diagrams induces a map of their relative nerves.  The proofs use it for
diagrams of sets, read as diagrams of discrete simplicial sets.  The official map has index
categories in the universe of the simplicial sets, so it is that of the diagrams on the copy
`AsSmall` of the index category in this universe.

## Main results

* `Published2.Links.HigherCategory.mapNat_comp_relativeNerveSmallIso`: the two maps agree.
* `Published2.Links.HigherCategory.elementsMap_comp_relativeNerveSmallIso`: diagrams of sets.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Published2.Links.HigherCategory

open Canon.RelativeNerve
open Published3 (relativeNerveFunctor)

variable {I : Type} [SmallCategory I]

/-- **The maps of relative nerves agree** for every natural transformation of diagrams of simplicial
sets on a small category. -/
theorem mapNat_comp_relativeNerveSmallIso {F G : I ⥤ SSet.{u}} (α : F ⟶ G) :
    mapNat α ≫ (relativeNerveSmallIso G).hom = (relativeNerveSmallIso F).hom ≫
      ((relativeNerveFunctor (AsSmall.{u} I)).map (Functor.whiskerLeft AsSmall.down α)).left := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun s => ?_
  refine Export.RelativeNerveSimplex.ext rfl (heq_of_eq (funext fun k => funext fun θ => ?_))
  exact (NatTrans.naturality_apply (α.app _) (cutoff θ).op _).symm

variable {X Y : I ⥤ Type u}

/-- **Diagrams of sets.**  The map of relative nerves that the proofs attach to a natural
transformation of diagrams of sets is the official one of the diagrams of discrete simplicial
sets. -/
theorem elementsMap_comp_relativeNerveSmallIso (α : X ⟶ Y) :
    Canon.elementsMap α ≫ (relativeNerveSmallIso (Y ⋙ Functor.const SimplexCategoryᵒᵖ)).hom =
      (relativeNerveSmallIso (X ⋙ Functor.const SimplexCategoryᵒᵖ)).hom ≫
        ((relativeNerveFunctor (AsSmall.{u} I)).map (Functor.whiskerLeft AsSmall.down
          (Functor.whiskerRight α (Functor.const SimplexCategoryᵒᵖ)))).left :=
  mapNat_comp_relativeNerveSmallIso _

end Published2.Links.HigherCategory
