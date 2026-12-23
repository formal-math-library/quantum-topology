import Canon.Lemmas.Links3.Proofs.Category.LinearTensor
import Canon.Lemmas.Links3.Proofs.Category.UnitaryFusion
import Canon.Other.Proofs.Lemmas.Category.LinearTensor.Unitary
import Canon.Published3.Category.LinearTensorDagger

/-!
# The unitary structure on a linear product

For two unitary fusion categories the proofs put a unitary structure on their linear product.  Its
adjoint is the official dagger of the linear product.
-/

open CategoryTheory

namespace Published3.Links.LinearTensorUnitary

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [Canon.IsFusionCategory ℂ C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D] [Canon.IsFusionCategory ℂ D]
  {U : Canon.MonoidalUnitaryStructure C} {V : Canon.MonoidalUnitaryStructure D}

/-- **The unitary structure.**  The adjoint of a morphism of the linear product is given by the
official dagger for the two given ones. -/
theorem unitaryStructure_dagger (hU : U.IsPositiveDefinite) (hV : V.IsPositiveDefinite)
    {X Y : Canon.LinearTensor ℂ C D} (f : X ⟶ Y) :
    letI := UnitaryFusion.daggerCategory U
    letI := UnitaryFusion.daggerCategory V
    (LinearTensor.toOfficial ℂ C D).map ((Canon.LinearTensor.unitaryStructure hU hV).dagger f) =
      Published3.LinearTensor.dagger _ _ ((LinearTensor.toOfficial ℂ C D).map f) :=
  rfl

end Published3.Links.LinearTensorUnitary
