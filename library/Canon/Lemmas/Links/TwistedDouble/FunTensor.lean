/-
Tensor products of spaces of functions on finite types.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.Ring

/-!
# Tensor products of spaces of functions on finite types

The tensor product of the spaces of functions on two finite types is the space of functions on
pairs, by `v ⊗ w ↦ ((i, j) ↦ v i * w j)`. Under this identification the tensor product of two
matrices is their Kronecker product.
-/

universe u

open TensorProduct

noncomputable section

namespace Published.TwistedDouble

/-- The tensor product of the spaces of functions on two finite types is the space of functions on
pairs: `v ⊗ w` is the function `(i, j) ↦ v i * w j`. -/
def funTensor (k : Type u) [CommRing k] (ι κ : Type) [Fintype ι] [Fintype κ] :
    (ι → k) ⊗[k] (κ → k) ≃ₗ[k] (ι × κ → k) :=
  ((Pi.basisFun k ι).tensorProduct (Pi.basisFun k κ)).equivFun

variable {k : Type u} [CommRing k] {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι']
  [Fintype κ']

/-- The function given by a pure tensor. -/
theorem funTensor_tmul (v : ι → k) (w : κ → k) (p : ι × κ) :
    funTensor k ι κ (v ⊗ₜ w) p = v p.1 * w p.2 := by
  obtain ⟨i, j⟩ := p
  simp [funTensor, Module.Basis.tensorProduct_repr_tmul_apply, mul_comm]

/-- A Kronecker product acts on row vectors as the tensor product of the two matrices. -/
theorem vecMul_funTensor (v : ι → k) (w : κ → k) {A : Matrix ι ι' k} {B : Matrix κ κ' k}
    {C : Matrix (ι × κ) (ι' × κ') k} (h : ∀ i j i' j', C (i, j) (i', j') = A i i' * B j j') :
    Matrix.vecMul (funTensor k ι κ (v ⊗ₜ w)) C =
      funTensor k ι' κ' (Matrix.vecMul v A ⊗ₜ Matrix.vecMul w B) := by
  ext ⟨i', j'⟩
  simp only [funTensor_tmul, Matrix.vecMul, dotProduct, h, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A Kronecker product acts on column vectors as the tensor product of the two matrices. -/
theorem mulVec_funTensor (v : ι' → k) (w : κ' → k) {A : Matrix ι ι' k} {B : Matrix κ κ' k}
    {C : Matrix (ι × κ) (ι' × κ') k} (h : ∀ i j i' j', C (i, j) (i', j') = A i i' * B j j') :
    Matrix.mulVec C (funTensor k ι' κ' (v ⊗ₜ w)) =
      funTensor k ι κ (Matrix.mulVec A v ⊗ₜ Matrix.mulVec B w) := by
  ext ⟨i, j⟩
  simp only [funTensor_tmul, Matrix.mulVec, dotProduct, h, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [Fintype ι] [Fintype κ] in
/-- The entry of a column vector in a Kronecker product, when the row is multiplied by a scalar. -/
theorem mulVec_funTensor_apply (v : ι' → k) (w : κ' → k) {A : Matrix ι ι' k} {B : Matrix κ κ' k}
    {C : Matrix (ι × κ) (ι' × κ') k} {i : ι} {j : κ} {s : k}
    (h : ∀ i' j', C (i, j) (i', j') = s * (A i i' * B j j')) :
    Matrix.mulVec C (funTensor k ι' κ' (v ⊗ₜ w)) (i, j) =
      s * (Matrix.mulVec A v i * Matrix.mulVec B w j) := by
  simp only [funTensor_tmul, Matrix.mulVec, dotProduct, h, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j' _ => by ring

/-- The function given by a combination of pure tensors. -/
theorem funTensor_sum_smul {α : Type*} (S : Finset α) (s : α → k) (a : α → ι → k) (b : α → κ → k)
    (p : ι × κ) : funTensor k ι κ (∑ x ∈ S, s x • (a x ⊗ₜ b x)) p =
      ∑ x ∈ S, s x * (a x p.1 * b x p.2) := by
  simp [map_sum, funTensor_tmul]

/-- The function of three variables given by a multiple of a pure tensor with three factors. -/
theorem funTensor_map_smul {μ : Type} [Fintype μ] (c : k) (v : ι → k) (w : κ → k) (z : μ → k)
    (p : ι × κ × μ) : funTensor k ι (κ × μ) (TensorProduct.map LinearMap.id
      (funTensor k κ μ).toLinearMap (c • (v ⊗ₜ (w ⊗ₜ z)))) p =
        c * (v p.1 * (w p.2.1 * z p.2.2)) := by
  rw [map_smul, map_smul, TensorProduct.map_tmul, Pi.smul_apply, funTensor_tmul,
    LinearMap.id_apply, LinearEquiv.coe_coe, funTensor_tmul, smul_eq_mul]

end Published.TwistedDouble
