import Canon.Lemmas.Links3.Proofs.Category.UnitaryFusion
import Canon.Other.Proofs.Lemmas.Category.Unitary.MatUnitary
import Canon.Published3.TensorCat.MatDagger

/-!
# Unitary structures on formal direct sums

The proofs extend a unitary structure on a braided linear category to the formal finite direct sums
of its objects. The adjoint is the official dagger `Published3.matDagger`.
-/

universe v u

open CategoryTheory

namespace Published3.Links.MatDagger

variable {A : Type u} [Category.{v} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
  [MonoidalPreadditive A] [BraidedCategory A]

attribute [local instance] Mat_.linear Mat_.monoidal Mat_.braided

/-- **The adjoint of a matrix of morphisms.** The unitary structure of the proofs on formal direct
sums has the official dagger as its adjoint. -/
theorem daggerCategory_mat (U : Canon.UnitaryStructure A)
    (hU : U.toMonoidalUnitaryStructure.IsSumPositive) :
    UnitaryFusion.daggerCategory (U.mat hU).toMonoidalUnitaryStructure =
      letI := UnitaryFusion.daggerCategory U.toMonoidalUnitaryStructure
      matDagger A :=
  rfl

end Published3.Links.MatDagger
