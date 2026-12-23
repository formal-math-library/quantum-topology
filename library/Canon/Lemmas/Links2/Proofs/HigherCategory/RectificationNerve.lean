/-
The projection of the relative nerve used in the rectification and the official one.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.Elements
import Canon.Lemmas.Links2.Proofs.HigherCategory.RelativeNerve
import Mathlib.CategoryTheory.Category.ULift

/-!
# The projection of a relative nerve onto the nerve

The rectification of a coCartesian fibration uses the projection `relativeNerveBase F` of the
relative nerve of a diagram `F` on a category `I` whose objects may lie in a larger universe than
its morphisms. The official projection `Export.relativeNerve.proj` belongs to diagrams on small
categories. So `I` is replaced by the small category `ULiftHom I` with the same objects and the same
morphisms, moved to the universe of the objects, and the two projections are the same map up to
isomorphisms of their sources and targets.

## Main results

* `Published2.Links.HigherCategory.relativeNerveBase_comp_nerveLiftIso`: the two projections agree.
* `Published2.Links.HigherCategory.relativeNerveIso_hom_comp_proj`: they agree without a change of
  universe when `I` is small in the lowest universe.
-/

open CategoryTheory Simplicial Opposite InfinityCat.Rectification

universe u

noncomputable section

namespace Published2.Links.HigherCategory

variable {I : Type u} [Category.{0} I] (F : I ⥤ SSet.{u})

variable (I) in
/-- The nerve of a category is isomorphic to the nerve of the same category with its morphisms moved
to a larger universe. -/
def nerveLiftIso : nerve I ≅ nerve (ULiftHom.{u} I) where
  hom := { app := fun _ => ↾fun s => s ⋙ ULiftHom.up }
  inv := { app := fun _ => ↾fun s => s ⋙ ULiftHom.down }

/-- The relative nerve of `F` is isomorphic to the official relative nerve of `F` on the small
category `ULiftHom I`. -/
def relativeNerveLiftIso :
    Canon.relativeNerve F ≅ Export.relativeNerve (ULiftHom.down.{0, u, u} ⋙ F) :=
  (NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun s =>
        { base := s.base ⋙ ULiftHom.up
          fibre := s.fibre
          compat := s.compat }
      invFun := fun s =>
        { base := s.base ⋙ ULiftHom.down
          fibre := s.fibre
          compat := s.compat }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }) fun _ => rfl :
    Canon.relativeNerve F ≅ Canon.relativeNerve (ULiftHom.down.{0, u, u} ⋙ F)) ≪≫
  relativeNerveIso _

/-- **The projections of the relative nerves agree.** For every diagram `F` of simplicial sets on a
category `I`, the projection used in the rectification is the official projection of the relative
nerve of `F` on `ULiftHom I`, along isomorphisms of the relative nerves and of the nerves. -/
theorem relativeNerveBase_comp_nerveLiftIso :
    relativeNerveBase F ≫ (nerveLiftIso I).hom =
      (relativeNerveLiftIso F).hom ≫ Export.relativeNerve.proj _ :=
  rfl

/-- For a category whose objects and morphisms lie in the lowest universe the projection used in the
rectification is the official one, along the isomorphism of the two relative nerves. -/
theorem relativeNerveIso_hom_comp_proj {J : Type} [SmallCategory J] (G : J ⥤ SSet.{0}) :
    (relativeNerveIso G).hom ≫ Export.relativeNerve.proj G = relativeNerveBase G :=
  rfl

end Published2.Links.HigherCategory
