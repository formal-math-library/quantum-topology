/-
The ground ring and the product of two copies of it as separable symmetric Frobenius algebras.
-/
import Canon.Frobenius.Separable
import Canon.Lemmas.Frobenius.TensorSquare

/-!
# The ground ring and its square as separable symmetric Frobenius algebras

Let `k` be a commutative ring.

* `Frobenius.isSeparableAlgebra_groundRing`, `Frobenius.isSymmetricFrobeniusTriple_groundRing`:
  the ring `k` is a separable algebra over itself, and a symmetric Frobenius algebra with the
  form `x ↦ c * x` and the element `c⁻¹ • (1 ⊗ 1)`, for every unit `c`.
* `Frobenius.prodElement c`: the element `(1, 0) ⊗ (1, 0) + c • (0, 1) ⊗ (0, 1)` of
  `(k × k) ⊗ (k × k)`. It is central; `prodElement 1` is a separability idempotent of `k × k`,
  and `k × k` is a symmetric Frobenius algebra with the form `(x, y) ↦ x + d * y` and the
  element `prodElement c`, whenever `d * c = 1`.
-/

open scoped TensorProduct

namespace Frobenius

variable (k : Type*) [CommRing k]

/-- A commutative ring is a separable algebra over itself. -/
theorem isSeparableAlgebra_groundRing : IsSeparableAlgebra k k :=
  ⟨(1 : k) ⊗ₜ[k] (1 : k), QuotientWitness.one_tmul_one_central Function.surjective_id,
    QuotientWitness.mul'_one_tmul_one k k⟩

variable {k}

/-- For a unit `c` of a commutative ring `k`, the form `x ↦ c * x` and the element
`c⁻¹ • (1 ⊗ 1)` make `k` a symmetric Frobenius algebra over itself. -/
theorem isSymmetricFrobeniusTriple_groundRing (c : kˣ) :
    IsSymmetricFrobeniusTriple ((c : k) • (LinearMap.id : k →ₗ[k] k))
      (((c⁻¹ : kˣ) : k) • ((1 : k) ⊗ₜ[k] (1 : k))) where
  frobenius :=
    { central := fun w => by
        rw [mul_smul_comm, smul_mul_assoc,
          QuotientWitness.one_tmul_one_central Function.surjective_id]
      counit_rTensor := by simp
      counit_lTensor := by simp }
  symmetric := fun x y => by rw [mul_comm]

/-- The element `(1, 0) ⊗ (1, 0) + c • (0, 1) ⊗ (0, 1)` of `(k × k) ⊗ (k × k)`. -/
noncomputable def prodElement (c : k) : (k × k) ⊗[k] (k × k) :=
  ((1, 0) : k × k) ⊗ₜ[k] ((1, 0) : k × k) + c • (((0, 1) : k × k) ⊗ₜ[k] ((0, 1) : k × k))

/-- The element `(1, 0) ⊗ (1, 0) + c • (0, 1) ⊗ (0, 1)` is central. -/
theorem prodElement_central (c : k) : IsCentralElement (prodElement c) := fun w => by
  have h₁ : w * ((1, 0) : k × k) = w.1 • ((1, 0) : k × k) := by ext <;> simp
  have h₂ : w * ((0, 1) : k × k) = w.2 • ((0, 1) : k × k) := by ext <;> simp
  have h₃ : ((1, 0) : k × k) * w = w.1 • ((1, 0) : k × k) := by ext <;> simp
  have h₄ : ((0, 1) : k × k) * w = w.2 • ((0, 1) : k × k) := by ext <;> simp
  simp only [prodElement, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, h₁, h₂, h₃, h₄,
    TensorProduct.smul_tmul]

/-- The multiplication map sends `(1, 0) ⊗ (1, 0) + (0, 1) ⊗ (0, 1)` to `1`. -/
theorem mul'_prodElement_one : LinearMap.mul' k (k × k) (prodElement 1) = 1 := by
  simp [prodElement]

variable (k) in
/-- The product `k × k` is a separable algebra over `k`. -/
theorem isSeparableAlgebra_prod : IsSeparableAlgebra k (k × k) :=
  ⟨prodElement 1, prodElement_central 1, mul'_prodElement_one⟩

/-- For `d * c = 1`, the form `(x, y) ↦ x + d * y` and the element
`(1, 0) ⊗ (1, 0) + c • (0, 1) ⊗ (0, 1)` make `k × k` a symmetric Frobenius algebra. -/
theorem isSymmetricFrobeniusTriple_prod {c d : k} (h : d * c = 1) :
    IsSymmetricFrobeniusTriple (LinearMap.fst k k k + d • LinearMap.snd k k k)
      (prodElement c) where
  frobenius :=
    { central := prodElement_central c
      counit_rTensor := by
        simp only [prodElement, map_add, map_smul, LinearMap.rTensor_tmul, LinearMap.add_apply,
          LinearMap.smul_apply, LinearMap.fst_apply, LinearMap.snd_apply, TensorProduct.lid_tmul]
        ext <;> simp [h, mul_comm c d]
      counit_lTensor := by
        simp only [prodElement, map_add, map_smul, LinearMap.lTensor_tmul, LinearMap.add_apply,
          LinearMap.smul_apply, LinearMap.fst_apply, LinearMap.snd_apply, TensorProduct.rid_tmul]
        ext <;> simp [h, mul_comm c d] }
  symmetric := fun x y => by rw [mul_comm]

end Frobenius
