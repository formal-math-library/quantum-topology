import Canon.Lemmas.Hopf.Triangular.Transmutation
import Canon.Lemmas.Links.Hopf.ModuleAlgebra
import Canon.Published.Hopf.BraidedTensor

/-!
# The braided product of a Hopf algebra with itself

An element `R` of the tensor square of a Hopf algebra `A` gives the braided tensor product of two
module algebras over `A`. `Hopf.Triangular.braidMul` is its product for two copies of `A` with the
adjoint action.

## Main results

* `Published.Links.BraidedTensor.braidMul_eq`: the two products are equal.
-/

open TensorProduct

namespace Published.Links.BraidedTensor

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A]

/-- **The braided product of two adjoint modules.** For every `R` in `A ⊗ A` the operator
`Hopf.Triangular.braidMul` of a Hopf algebra `A` multiplies in the braided tensor product
`Published.Hopf.braidedTensorMul` of `A` with itself, where `A` is a module algebra over itself by
the adjoint action. -/
theorem braidMul_eq (R x y : A ⊗[k] A) :
    _root_.Hopf.Triangular.braidMul R x y =
      Hopf.braidedTensorMul R (Links.Hopf.adjointModuleAlgebra k A)
        (Links.Hopf.adjointModuleAlgebra k A) x y := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset R
  induction x with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a b =>
    induction y with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul a' b' =>
      have h1 : _root_.Hopf.Triangular.braidMul R (a ⊗ₜ[k] b) =
          LinearMap.rTensor A (LinearMap.mulLeft k a) *
            _root_.Hopf.Triangular.braidLeft R _root_.Hopf.Triangular.adjointRep b := rfl
      have h2 : _root_.Hopf.braidMap R (Links.Hopf.adjointModuleAlgebra k A).act
          (Links.Hopf.adjointModuleAlgebra k A).act (b ⊗ₜ[k] a') =
          ∑ i ∈ s, _root_.Hopf.adjoint k i.2 a' ⊗ₜ[k] _root_.Hopf.adjoint k i.1 b := by
        simp [_root_.Hopf.braidMap, hs, map_sum]
      rw [h1, _root_.Hopf.Triangular.braidLeft_apply hs]
      simp [Hopf.braidedTensorMul, h2, TensorProduct.sum_tmul, TensorProduct.tmul_sum]

end Published.Links.BraidedTensor
