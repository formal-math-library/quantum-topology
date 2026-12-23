import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FibrewiseCartesian.RelativeNerve
import Canon.Lemmas.Links2.Proofs.HigherCategory.RelativeNerveBase
import Canon.Published2.RelativeNerve.Reindex

/-!
# Relative nerves along a functor of the index categories

A functor `G : I ⥤ D` and a diagram `F` of simplicial sets on `D` give a map from the relative nerve
of `G ⋙ F` to that of `F`: the map `Canon.RelativeNerve.reindex` of the proofs is the first
component of the official isomorphism `Published2.relativeNerveReindex` with a fibre product. The
official relative nerve asks for index categories in the universe of the simplicial sets, so it is
that of the diagrams on the copies `AsSmall` of `I` and `D` in this universe.

## Main results

* `Published2.Links.HigherCategory.reindex_comp_largeNerveIso`: the two maps agree.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace Published2.Links.HigherCategory

open Canon.RelativeNerve (Simplex reindex)

variable {I : Type} [SmallCategory I] {D : Type u} [Category.{0} D]

/-- The relative nerve of a diagram on a category with small sets of maps is the official one of the
diagram on the copy of the category. -/
def largeNerveIso (F : D ⥤ SSet.{u}) :
    Canon.relativeNerve F ≅ Export.relativeNerve ((AsSmall.down : AsSmall.{u} D ⥤ D) ⋙ F) :=
  NatIso.ofComponents (fun n => Equiv.toIso
    { toFun := fun (s : Simplex F n.unop.len) =>
        ({ base := s.base ⋙ AsSmall.up, fibre := s.fibre, compat := s.compat } : Simplex _ _)
      invFun := fun (t : Simplex (AsSmall.down ⋙ F) n.unop.len) =>
        ({ base := t.base ⋙ AsSmall.down, fibre := t.fibre, compat := t.compat } : Simplex _ _)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }) (fun _ => rfl) ≪≫ relativeNerveIso _

/-- **The maps of relative nerves agree.** For every functor `G : I ⥤ D` and every diagram `F` on
`D` the map of the proofs from the relative nerve of `G ⋙ F` to that of `F` is the official one. -/
theorem reindex_comp_largeNerveIso (G : I ⥤ D) (F : D ⥤ SSet.{u}) :
    reindex G F ≫ (largeNerveIso F).hom = (relativeNerveSmallIso (G ⋙ F)).hom ≫
      (relativeNerveReindex ((AsSmall.down : AsSmall.{u} I ⥤ I) ⋙ G ⋙ AsSmall.up)
        ((AsSmall.down : AsSmall.{u} D ⥤ D) ⋙ F)).hom ≫ Limits.pullback.fst _ _ :=
  (congrArg (fun α ↦ (relativeNerveSmallIso (G ⋙ F)).hom ≫ α)
    (relativeNerveReindex_hom_comp_fst (AsSmall.down ⋙ G ⋙ AsSmall.up) (AsSmall.down ⋙ F))).symm

end Published2.Links.HigherCategory
