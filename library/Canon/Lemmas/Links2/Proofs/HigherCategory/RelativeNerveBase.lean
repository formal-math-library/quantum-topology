import Canon.Lemmas.Links2.Proofs.HigherCategory.RelativeNerve
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeNerve.Quasicategory

/-!
# The projection of a relative nerve

For a diagram `F` of simplicial sets on a small category `I` the proofs project the relative nerve
of `F` to the relative nerve of the diagram of points.  The latter is the nerve of `I`, and the
projection is the official `Export.relativeNerve.proj`, which sends a simplex to its chain.  The
values of `F` may lie in a larger universe than `I`; the official relative nerve is then that of
the diagram on the copy `AsSmall I` of `I` in this universe.

## Main definitions

* `Published2.Links.HigherCategory.relativeNerveSmallIso`: the relative nerves of the two parts of the library.
* `Published2.Links.HigherCategory.pointsIso`: the relative nerve of the points is the nerve.

## Main result

* `Published2.Links.HigherCategory.toBase_pointsIso`: the two projections agree.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace Published2.Links.HigherCategory

open Canon.RelativeNerve (Simplex points toBase)

variable {I : Type} [SmallCategory I]

/-- The relative nerve does not change when the category is copied to a larger universe. -/
def smallCopyIso (F : I ⥤ SSet.{u}) :
    Canon.relativeNerve F ≅ Canon.relativeNerve ((AsSmall.down : AsSmall.{u} I ⥤ I) ⋙ F) :=
  NatIso.ofComponents (fun n => Equiv.toIso
    { toFun := fun (s : Simplex F n.unop.len) =>
        ({ base := s.base ⋙ AsSmall.up, fibre := s.fibre, compat := s.compat } : Simplex _ _)
      invFun := fun (t : Simplex (AsSmall.down ⋙ F) n.unop.len) =>
        ({ base := t.base ⋙ AsSmall.down, fibre := t.fibre, compat := t.compat } : Simplex _ _)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }) fun _ => rfl

/-- The relative nerve of a diagram on `I` is the official one of the diagram on the copy of `I`. -/
def relativeNerveSmallIso (F : I ⥤ SSet.{u}) :
    Canon.relativeNerve F ≅ Export.relativeNerve ((AsSmall.down : AsSmall.{u} I ⥤ I) ⋙ F) :=
  smallCopyIso F ≪≫ relativeNerveIso _

variable (I) in
/-- The relative nerve of the diagram of points is the nerve of the category: a simplex goes to its
chain. -/
def pointsIso : Canon.relativeNerve (points.{u} I) ≅ nerve (AsSmall.{u} I) :=
  NatIso.ofComponents (fun n => Equiv.toIso
    { toFun := fun (s : Simplex (points.{u} I) n.unop.len) =>
        (s.base ⋙ AsSmall.up : ComposableArrows (AsSmall.{u} I) _)
      invFun := fun (b : ComposableArrows (AsSmall.{u} I) n.unop.len) =>
        ({ base := b ⋙ AsSmall.down
           fibre := fun _ => PUnit.unit
           compat := fun _ _ _ => rfl } : Simplex (points.{u} I) _)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }) fun _ => rfl

/-- **The projections of relative nerves agree.**  For every diagram `F` of simplicial sets on a
small category the projection to the relative nerve of the points is the official projection
`Export.relativeNerve.proj` to the nerve. -/
theorem toBase_pointsIso (F : I ⥤ SSet.{u}) :
    toBase F ≫ (pointsIso.{u} I).hom =
      (relativeNerveSmallIso F).hom ≫
        Export.relativeNerve.proj ((AsSmall.down : AsSmall.{u} I ⥤ I) ⋙ F) :=
  rfl

end Published2.Links.HigherCategory
