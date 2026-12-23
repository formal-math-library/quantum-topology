import Canon.Bridge.Proofs.InfinityCat.Rectification.AlongEquivalence
import Canon.Lemmas.Links2.Proofs.HigherCategory.RelativeNerveReindex

/-!
# Relative nerves of restricted diagrams

A functor `G : A ⥤ I` and a diagram `F` of simplicial sets on `I` give a map from the relative nerve
of the restricted diagram `G ⋙ F` to that of `F`. In the proofs about rectification it is
`InfinityCat.Rectification.nerveAlong`, officially the first component of the isomorphism
`Published2.relativeNerveReindex` with a fibre product.

## Main results

* `Published2.Links.HigherCategory.nerveAlong_comp_largeNerveIso`: the two maps agree.
-/

open CategoryTheory Simplicial

universe u

namespace Published2.Links.HigherCategory

/-- **The maps of relative nerves agree.** For every functor `G : A ⥤ I` and every diagram `F` on
`I` the map of the proofs from the relative nerve of `G ⋙ F` to that of `F` is the official one, for
the copies of `A` and `I` in the universe of the simplicial sets. -/
theorem nerveAlong_comp_largeNerveIso {I A : Type u} [Category.{0} I] [Category.{0} A] (G : A ⥤ I)
    (F : I ⥤ SSet.{u}) :
    InfinityCat.Rectification.nerveAlong G F ≫ (largeNerveIso F).hom =
      (largeNerveIso (G ⋙ F)).hom ≫
        (relativeNerveReindex ((AsSmall.down : AsSmall.{u} A ⥤ A) ⋙ G ⋙ AsSmall.up)
          ((AsSmall.down : AsSmall.{u} I ⥤ I) ⋙ F)).hom ≫ Limits.pullback.fst _ _ :=
  (congrArg (fun α ↦ (largeNerveIso (G ⋙ F)).hom ≫ α)
    (relativeNerveReindex_hom_comp_fst (AsSmall.down ⋙ G ⋙ AsSmall.up) (AsSmall.down ⋙ F))).symm

end Published2.Links.HigherCategory
