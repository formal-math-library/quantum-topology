/-
Colimits of the representations of a group functor in the proofs and officially.
-/
import Canon.Lemmas.Links2.GroupFunctor.Colimits
import Canon.Lemmas.Links2.Proofs.GroupFunctor.Rep
import Canon.Other.Proofs.Lemmas.AlgebraicGroup.RepColimits

/-!
# Colimits of representations of a group functor

In the proofs the colimit of a diagram of representations of a group functor is the colimit of their
modules with the induced actions.  The official functor that forgets the actions creates colimits,
so it also gives a colimit of the representations over the colimit of the modules.  The two agree.

## Main definitions and results

* `Published2.Links.GroupFunctor.colimitCoconeIso`: the representations and their cocones agree.
* `Published2.Links.GroupFunctor.mapCoconeMorphism_colimitCoconeIso`: on modules the isomorphism is
  the identification with the given colimit.
* `Published2.Links.GroupFunctor.colimitCoconeIso_comp_desc`: the morphisms out of the colimits.
-/

universe u

open CategoryTheory Limits Canon

noncomputable section

namespace Published2.Links.GroupFunctor

open Published2.GroupFunctor

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {J : Type u}
  [SmallCategory J] {F : J ⥤ AlgebraicRep G} {c : Cocone (F ⋙ AlgebraicRep.forgetAction G)}
  (hc : IsColimit c)

/-- The official cocone of representations over a colimit of the modules: the one that the forgetful
functor creates, by Mathlib's `liftColimit`. -/
abbrev createdCocone : Cocone (F ⋙ toRep G) :=
  liftColimit (K := F ⋙ toRep G) (F := Rep.forget G) (c := c) hc

/-- The identification of the modules of the created cocone with the given colimit. -/
abbrev createdCoconeIso : (Rep.forget G).mapCocone (createdCocone hc) ≅ c :=
  liftedColimitMapsToOriginal (K := F ⋙ toRep G) (F := Rep.forget G) (c := c) hc

/-- The created cocone is a colimit, by Mathlib's `liftedColimitIsColimit`. -/
abbrev isColimitCreatedCocone : IsColimit (createdCocone hc) :=
  liftedColimitIsColimit (K := F ⋙ toRep G) (F := Rep.forget G) (c := c) hc

/-- **Colimits of representations.**  Let `c` be a colimit of the modules of a diagram of
representations.  The representation `Canon.AlgebraicRep.colimitRep` on `c` of the proofs, with its
cocone `Canon.AlgebraicRep.colimitCocone`, is the one that the official forgetful functor
creates. -/
def colimitCoconeIso :
    createdCocone hc ≅ (toRep G).mapCocone (AlgebraicRep.colimitCocone hc) :=
  (isColimitCreatedCocone hc).uniqueUpToIso
    (isColimitOfReflects (Rep.forget G) (c := (toRep G).mapCocone (AlgebraicRep.colimitCocone hc))
      hc)

/-- On modules the isomorphism is the identification with the colimit `c`. -/
theorem mapCoconeMorphism_colimitCoconeIso :
    (Rep.forget G).mapCoconeMorphism (colimitCoconeIso hc).hom = (createdCoconeIso hc).hom :=
  (hc.ofIsoColimit (createdCoconeIso hc).symm).uniq_cocone_morphism

/-- **Morphisms out of colimits.**  The morphism of representations that a cocone `s` induces on the
colimit of the proofs, by `Canon.AlgebraicRep.isColimitColimitCocone`, is the official one. -/
theorem colimitCoconeIso_comp_desc (s : Cocone F) :
    (colimitCoconeIso hc).hom.hom ≫
        (toRep G).map ((AlgebraicRep.isColimitColimitCocone hc).desc s) =
      (isColimitCreatedCocone hc).desc ((toRep G).mapCocone s) := by
  refine (isColimitCreatedCocone hc).hom_ext fun j => ?_
  rw [IsColimit.fac, ← Category.assoc]
  refine (congrArg (· ≫ _) ((colimitCoconeIso hc).hom.w j)).trans ?_
  exact congrArg (toRep G).map ((AlgebraicRep.isColimitColimitCocone hc).fac s j)

end Published2.Links.GroupFunctor
