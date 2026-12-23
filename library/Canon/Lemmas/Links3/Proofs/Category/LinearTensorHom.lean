import Canon.Lemmas.Links3.Proofs.Category.LinearTensor
import Canon.Other.Proofs.Lemmas.Category.LinearTensor.Monoidal
import Canon.Published3.Category.LinearTensorHom

/-!
# Tensor products of morphisms in the linear product of two monoidal categories

## Main results

* `Published3.Links.LinearTensorHom.map_tensorMap`: the tensor product of morphisms that the proofs
  use in the linear product is the official one.
-/

open CategoryTheory

namespace Published3.Links.LinearTensorHom

universe w v₁ v₂ u₁ u₂

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {D : Type u₂}
  [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D]
  [MonoidalLinear k D]

/-- **The tensor products of morphisms agree** under the isomorphism of the two linear products. -/
theorem map_tensorMap {X X' Y Y' : Canon.LinearTensor k C D} (f : X ⟶ X') (g : Y ⟶ Y') :
    (LinearTensor.toOfficial k C D).map (Canon.LinearTensor.tensorMap f g) =
      Published3.LinearTensor.tensorHom _ _ _ _ ((LinearTensor.toOfficial k C D).map f)
        ((LinearTensor.toOfficial k C D).map g) :=
  rfl

end Published3.Links.LinearTensorHom
