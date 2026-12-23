import Canon.Bridge.Proofs.TensorCat.Ribbon
import Canon.Other.Proofs.QuantumInvariant.StateSpace
import Canon.ReshetikhinTuraev.StateSpace

/-!
# The handle object of a monoidal category

The sum of the products `V ⊗ V*` over the classes of simple objects of a monoidal category is held
in the library as `ReshetikhinTuraev.handleObject`, for preadditive categories with finite direct
sums, and as `Canon.handleObject`, for abelian categories. In an abelian category they are equal.

## Main results

* `Published.Links.HandleObject.handleObject_eq`: the equality.
-/

open CategoryTheory

namespace Published.Links.HandleObject

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

/-- The handle object `Canon.handleObject` of an abelian monoidal category with right duals and
finitely many classes of simple objects is its handle object `ReshetikhinTuraev.handleObject`. The
classes of simple objects of the two versions, and their representatives, are the same by
`TensorCat.otherSimpleClassEquiv`. -/
theorem handleObject_eq (C : Type*) [Category* C] [Abelian C] [MonoidalCategory C]
    [RightRigidCategory C] [Finite (Canon.SimpleClass C)] :
    haveI : Finite (TensorCat.SimpleClass C) := .of_equiv _ TensorCat.otherSimpleClassEquiv
    Canon.handleObject C = ReshetikhinTuraev.handleObject C :=
  rfl

end Published.Links.HandleObject
