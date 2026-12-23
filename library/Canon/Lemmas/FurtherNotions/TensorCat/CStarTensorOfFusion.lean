import Canon.Lemmas.TensorCat.Unitarise.SemisimpleCStarBridge
import Canon.TensorCat.UnitaryEquivalence

/-!
# C*-fusion categories are C*-tensor categories

* `FurtherNotions.isCStarTensorCategory_of_isCStarFusion`: a C*-fusion category is a C*-tensor
  category; the norms exist because the spaces of morphisms are finite-dimensional.
-/

universe v u

namespace FurtherNotions

open CategoryTheory MonoidalCategory TensorCat

/-- A C*-fusion category is a C*-tensor category. -/
theorem isCStarTensorCategory_of_isCStarFusion (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] :
    IsCStarTensorCategory C :=
  { toIsCStarCategory := (IsSemisimpleCStarCategory.of_isCStarCat C).toIsCStarCategory
    monoidalPreadditive := IsMultitensor.monoidalPreadditiveB (k := ℂ)
    monoidalLinear := IsMultitensor.monoidalLinear
    dagger_tensorHom := IsUnitaryFusion.dagger_tensorHom
    dagger_associator := IsUnitaryFusion.dagger_associator
    dagger_leftUnitor := IsUnitaryFusion.dagger_leftUnitor
    dagger_rightUnitor := IsUnitaryFusion.dagger_rightUnitor }

end FurtherNotions
