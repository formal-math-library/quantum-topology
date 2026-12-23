import Canon.Lemmas.Links3.Proofs.DrinfeldCenter.UnitaryHalfBraiding
import Canon.Other.Proofs.Lemmas.Category.Center.UnitaryModel

/-!
# Adjoints in the unitary Drinfeld centre

For objects of the Drinfeld centre with unitary half-braidings some proofs form the adjoint of a
morphism by `Canon.DrinfeldCenter.adjointHom`.  It is the official adjoint in the unitary Drinfeld
centre.
-/

universe v u

open CategoryTheory

namespace Published3.Links.UnitaryHalfBraiding

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]

/-- A unitary structure makes the category a monoidal ∗-category. -/
theorem isMonoidalStarCategory (U : Canon.MonoidalUnitaryStructure C) :
    letI := UnitaryFusion.daggerCategory U
    IsMonoidalStarCategory C :=
  letI := UnitaryFusion.daggerCategory U
  ⟨U.dagger_tensorHom, U.dagger_associator, U.dagger_leftUnitor, U.dagger_rightUnitor⟩

/-- **Adjoints.** The adjoint of a morphism between objects with unitary half-braidings is the
official one. -/
theorem adjointHom_eq [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    (U : Canon.MonoidalUnitaryStructure C) {X Y : Canon.DrinfeldCenter C}
    (hX : Canon.DrinfeldCenter.IsUnitaryBraided U X)
    (hY : Canon.DrinfeldCenter.IsUnitaryBraided U Y) (f : X ⟶ Y) :
    letI := UnitaryFusion.daggerCategory U
    haveI := isMonoidalStarCategory U
    Canon.DrinfeldCenter.adjointHom hX hY f = (unitaryCenterAdjoint.dagger
      (ObjectProperty.homMk f : ObjectProperty.FullSubcategory.mk X hX ⟶ ⟨Y, hY⟩)).hom :=
  rfl

end Published3.Links.UnitaryHalfBraiding
