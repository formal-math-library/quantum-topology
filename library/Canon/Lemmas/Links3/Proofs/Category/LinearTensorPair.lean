import Canon.Lemmas.Links3.Proofs.Category.LinearTensor
import Canon.Other.Proofs.Lemmas.Category.LinearTensor.Monoidal

/-!
# The functor on the product of two linear categories

The functor `(X, Y) ↦ (X, Y)`, `(f, g) ↦ f ⊗ g` into the linear product, defined on the product of
the two categories, is the official functor of two variables.

## Main results

* `Published3.Links.LinearTensorPair.curry_pairProd`
-/

open CategoryTheory

namespace Published3.Links.LinearTensorPair

universe w v₁ v₂ u₁ u₂

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D]

/-- **The canonical functors into the linear product agree** under the isomorphism of the two linear
products: the functor on the product category, read as a functor of two variables, is the official
one. -/
theorem curry_pairProd :
    Functor.curry.obj (Canon.LinearTensor.pairProd k C D ⋙ LinearTensor.toOfficial k C D) =
      Published3.LinearTensor.pair k C D :=
  rfl

end Published3.Links.LinearTensorPair
