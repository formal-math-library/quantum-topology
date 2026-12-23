/-
The unitary Drinfeld centre of a C*-fusion category in the proofs and the official one.
-/
import Canon.Lemmas.TensorCat.UnitaryCentre
import Canon.Published3.TensorCat.UnitaryCenter

/-!
# The unitary Drinfeld centre

The proofs describe the objects of the Drinfeld centre with unitary half-braidings, and the dagger
of the category of these objects, for a C*-fusion category.  They are the official ones.

## Main results

* `Published2.Links.DrinfeldCenter.unitaryHalfBraiding_eq`: the objects.
* `Published2.Links.DrinfeldCenter.unitaryHalfBraidingDagger_eq`: the dagger.
-/

universe v u

namespace Published2.Links.DrinfeldCenter

open CategoryTheory TensorCat

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [TensorCat.DaggerCategory C]

/-- **Unitary half-braidings agree**: they are the objects of the official unitary centre. -/
theorem unitaryHalfBraiding_eq :
    TensorCat.DrinfeldCenter.unitaryHalfBraiding C = Published3.unitaryCenter C :=
  rfl

variable {C}

/-- A unitary fusion category is a monoidal ∗-category. -/
theorem isMonoidalStarCategory [IsFusion ℂ C] [IsUnitaryFusion C] :
    Published3.IsMonoidalStarCategory C :=
  ⟨IsUnitaryFusion.dagger_tensorHom, IsUnitaryFusion.dagger_associator,
    IsUnitaryFusion.dagger_leftUnitor, IsUnitaryFusion.dagger_rightUnitor⟩

/-- **Daggers agree** on the unitary centre of a C*-fusion category. -/
theorem unitaryHalfBraidingDagger_eq [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C]
    [IsCStarFusion C] :
    haveI := isMonoidalStarCategory (C := C)
    TensorCat.DrinfeldCenter.unitaryHalfBraidingDagger C = Published3.unitaryCenterAdjoint :=
  rfl

end Published2.Links.DrinfeldCenter
