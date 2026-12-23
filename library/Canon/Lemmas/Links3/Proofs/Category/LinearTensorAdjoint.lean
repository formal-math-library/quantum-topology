/-
Adjoints of morphisms in the linear product of two categories.
-/
import Canon.Lemmas.Links3.Proofs.Category.LinearTensor
import Canon.Lemmas.Links3.Proofs.Category.UnitaryFusion
import Canon.Other.Proofs.Lemmas.Category.LinearTensor.Dagger
import Canon.Published3.Category.LinearTensorDagger

/-!
# Adjoints in the linear product of two categories

The componentwise adjoint of a morphism of pairs, for unitary structures on two monoidal categories,
is the official dagger on their linear product.

## Main results

* `Published3.Links.LinearTensorAdjoint.toOfficial_dagger`
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory

namespace Published3.Links.LinearTensorAdjoint

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]

/-- **Adjoints in the linear product.** The isomorphism of the two versions of the linear product
carries the componentwise adjoint to the dagger that is given by the daggers of the two unitary
structures. -/
theorem toOfficial_dagger (U : Canon.MonoidalUnitaryStructure C)
    (V : Canon.MonoidalUnitaryStructure D) {X Y : Canon.LinearTensor ℂ C D} (f : X ⟶ Y) :
    letI := UnitaryFusion.daggerCategory U
    letI := UnitaryFusion.daggerCategory V
    (LinearTensor.toOfficial ℂ C D).map (Canon.LinearTensor.dagger U V f) =
      Published3.LinearTensor.dagger _ _ ((LinearTensor.toOfficial ℂ C D).map f) :=
  rfl

end Published3.Links.LinearTensorAdjoint
