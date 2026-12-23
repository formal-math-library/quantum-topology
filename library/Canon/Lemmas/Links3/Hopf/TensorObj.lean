/-
Elements of the tensor product of modules over a bialgebra and homomorphisms out of it.
-/
import Canon.RingTheory.Bialgebra.ExtAlgebra

/-!
# The tensor product of modules over a bialgebra: elements

* `Published3.tensorObjEquiv`: its elements are those of the tensor product over the field.
* `Published3.tensorObj_hom_ext`: homomorphisms out of it that agree on pure tensors are equal.
-/

namespace Published3

universe u

open Bialgebra CategoryTheory TensorProduct
open scoped ModuleCat

variable {k H : Type u} [Field k] [Ring H] [Bialgebra k H]

/-- The elements of the tensor product of two modules are those of the tensor product over the
field. -/
def tensorObjEquiv (X M : ModuleCat.{u} H) : X ⊗[k] M ≃ₗ[k] tensorObj k X M where
  toFun z := z
  invFun z := z
  map_add' _ _ := rfl
  map_smul' r z := (LinearMap.congr_fun (tensorRep_algebraMap X M r) z).symm

/-- Two homomorphisms out of a tensor product of modules that agree on pure tensors are equal. -/
theorem tensorObj_hom_ext {X M N : ModuleCat.{u} H} {φ ψ : tensorObj k X M ⟶ N}
    (h : ∀ x m, φ.hom (tensorObjEquiv X M (x ⊗ₜ m)) = ψ.hom (tensorObjEquiv X M (x ⊗ₜ m))) :
    φ = ψ :=
  have e : φ.hom.restrictScalars k ∘ₗ (tensorObjEquiv X M).toLinearMap =
      ψ.hom.restrictScalars k ∘ₗ (tensorObjEquiv X M).toLinearMap := TensorProduct.ext' h
  ModuleCat.hom_ext (LinearMap.ext fun z => LinearMap.congr_fun e z)

end Published3
