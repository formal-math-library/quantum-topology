/-
Separating families of maps on tensor products of vector spaces.
-/
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Zero detection in tensor products of vector spaces

Two separating families of linear maps give a separating family of maps of the tensor product.

## Main statements

* `GarsideBaxter.tensor_eq_zero_of_forall_map_eq_zero`
* `GarsideBaxter.endTensorEndAlgHom_injective`
-/

open TensorProduct Module

namespace GarsideBaxter

variable {K : Type*} [Field K] {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B]
  [Module K B] {ι κ : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
  {N : κ → Type*} [∀ j, AddCommGroup (N j)] [∀ j, Module K (N j)]

/-- Two separating families of linear maps separate the tensor product. -/
theorem tensor_eq_zero_of_forall_map_eq_zero (f : ∀ i, A →ₗ[K] M i) (g : ∀ j, B →ₗ[K] N j)
    (hf : ∀ a, (∀ i, f i a = 0) → a = 0) (hg : ∀ b, (∀ j, g j b = 0) → b = 0) {z : A ⊗[K] B}
    (hz : ∀ i j, TensorProduct.map (f i) (g j) z = 0) : z = 0 := by
  classical
  set 𝒞 := Basis.ofVectorSpace K B
  refine (TensorProduct.equivFinsuppOfBasisRight 𝒞).map_eq_zero_iff.1 (Finsupp.ext fun k => ?_)
  rw [TensorProduct.equivFinsuppOfBasisRight_apply, Finsupp.zero_apply]
  refine hf _ fun i => (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
  set w := TensorProduct.lid K B ((φ ∘ₗ f i).rTensor B z)
  have hw : w = 0 := hg _ fun j => by
    have h : (g j) ∘ₗ (TensorProduct.lid K B).toLinearMap ∘ₗ (φ ∘ₗ f i).rTensor B =
        (TensorProduct.lid K (N j)).toLinearMap ∘ₗ φ.rTensor (N j) ∘ₗ
          TensorProduct.map (f i) (g j) := by
      ext a b
      simp
    refine (LinearMap.congr_fun h z).trans ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hz i j, map_zero, map_zero]
  have h : φ ∘ₗ f i ∘ₗ (TensorProduct.rid K A).toLinearMap ∘ₗ (𝒞.coord k).lTensor A =
      𝒞.coord k ∘ₗ (TensorProduct.lid K B).toLinearMap ∘ₗ (φ ∘ₗ f i).rTensor B := by
    ext a b
    simp [mul_comm]
  refine (LinearMap.congr_fun h z).trans ?_
  simp [w] at hw
  simp [hw]

/-- For finite-dimensional spaces the map from `End V ⊗ End W` to `End (V ⊗ W)` is injective. -/
theorem endTensorEndAlgHom_injective {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] :
    Function.Injective
      (Module.endTensorEndAlgHom (R := K) (S := K) (A := K) (M := V) (N := W)) := by
  intro x y h
  apply (homTensorHomEquiv K V W V W).injective
  rw [homTensorHomEquiv_apply, homTensorHomEquiv_apply]
  exact h

end GarsideBaxter
