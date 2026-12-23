/-
The product of the two legs of the coproduct of the identity in a Frobenius algebra.
-/
import Canon.Lemmas.Frobenius.Basic
import Canon.Lemmas.Frobenius.Examples
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The element `μ (Δ 1)` of a Frobenius algebra

For a Frobenius algebra `A` over `R` with product `μ`, coproduct `Δ` and counit `ε` we compute
the element `μ (Δ 1)` (the handle element, `FrobeniusAlgebra.handleElement` of
`Canon.Frobenius.Handle`, which this file does not import):

* it is `∑ x i * y i` for every finite family of pairs with `∑ ε (a * x i) • y i = a`
  (`FrobeniusAlgebra.mul'_comul_one_eq_sum_mul`);
* `μ (Δ a) = a * μ (Δ 1) = μ (Δ 1) * a`, so that it is central
  (`FrobeniusAlgebra.mul'_comul_one_comm`);
* for a commutative Frobenius algebra that is free as a module, its counit is the rank
  (`FrobeniusAlgebra.counit_mul'_comul_one_eq_finrank`);
* its value for the group algebra of a finite group, the matrix algebra with the trace, the
  dual numbers, and the functions on a finite set with a weighted sum of the values.
-/

open scoped TensorProduct
open Coalgebra

namespace FrobeniusAlgebra

section General

variable {R : Type*} {A : Type*} {ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [Coalgebra R A] [FrobeniusAlgebra R A]

/-- In a Frobenius algebra `μ (Δ a) = ∑ a * x i * y i` for every finite family of pairs with
`∑ ε (a * x i) • y i = a`. -/
theorem mul'_comul_eq_sum_mul (s : Finset ι) (x y : ι → A)
    (h₁ : ∀ a, ∑ i ∈ s, (counit (a * x i) : R) • y i = a) (a : A) :
    LinearMap.mul' R A (comul a) = ∑ i ∈ s, a * x i * y i := by
  rw [comul_apply_of_copairing s x y h₁, map_sum]
  simp

/-- In a Frobenius algebra `μ (Δ 1) = ∑ x i * y i` for every finite family of pairs with
`∑ ε (a * x i) • y i = a`. -/
theorem mul'_comul_one_eq_sum_mul (s : Finset ι) (x y : ι → A)
    (h₁ : ∀ a, ∑ i ∈ s, (counit (a * x i) : R) • y i = a) :
    LinearMap.mul' R A (comul (1 : A)) = ∑ i ∈ s, x i * y i := by
  rw [mul'_comul_eq_sum_mul s x y h₁]
  simp

/-- In a Frobenius algebra `μ (Δ a) = a * μ (Δ 1)`. -/
theorem mul'_comul_eq_mul_left (a : A) :
    LinearMap.mul' R A (comul a) = a * LinearMap.mul' R A (comul (1 : A)) := by
  obtain ⟨S, hS⟩ := exists_comul_one_eq_sum R A
  have h₁ := sum_counit_mul_smul S Prod.fst Prod.snd hS
  rw [mul'_comul_eq_sum_mul S _ _ h₁, mul'_comul_one_eq_sum_mul S _ _ h₁, Finset.mul_sum]
  simp [mul_assoc]

/-- In a Frobenius algebra `μ (Δ a) = μ (Δ 1) * a`. -/
theorem mul'_comul_eq_mul_right (a : A) :
    LinearMap.mul' R A (comul a) = LinearMap.mul' R A (comul (1 : A)) * a := by
  obtain ⟨S, hS⟩ := exists_comul_one_eq_sum R A
  rw [comul_eq_mulRight_comul_one, ← hS, map_sum, map_sum, map_sum, Finset.sum_mul]
  simp [mul_assoc]

/-- In a Frobenius algebra the element `μ (Δ 1)` is central. -/
theorem mul'_comul_one_comm (a : A) :
    a * LinearMap.mul' R A (comul (1 : A)) = LinearMap.mul' R A (comul (1 : A)) * a := by
  rw [← mul'_comul_eq_mul_left, mul'_comul_eq_mul_right]

end General

section Trace

variable {R : Type*} {A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Coalgebra R A]
  [FrobeniusAlgebra R A]

/-- In a commutative Frobenius algebra that is free as a module, the counit of `μ (Δ 1)` is the
rank of the algebra. -/
theorem counit_mul'_comul_one_eq_finrank [Module.Free R A] :
    (counit (LinearMap.mul' R A (comul (1 : A))) : R) = (Module.finrank R A : R) := by
  have := moduleFinite R A
  obtain ⟨S, hS⟩ := exists_comul_one_eq_sum R A
  have h₁ := sum_counit_mul_smul S Prod.fst Prod.snd hS
  have hid : (LinearMap.id : A →ₗ[R] A) = dualTensorHom R A A
      (∑ i ∈ S, ((counit : A →ₗ[R] R) ∘ₗ LinearMap.mulRight R i.1) ⊗ₜ[R] i.2) := by
    ext a
    rw [map_sum, LinearMap.sum_apply]
    simpa [dualTensorHom_apply] using (h₁ a).symm
  rw [← LinearMap.trace_id, hid, LinearMap.trace_eq_contract_apply, map_sum,
    mul'_comul_one_eq_sum_mul S _ _ h₁, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [contractLeft_apply, mul_comm]

end Trace

end FrobeniusAlgebra

namespace Frobenius

section Copairing

variable {R : Type*} {A : Type*} {ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- For the coproduct `a ↦ ∑ (a * x i) ⊗ y i` of a family of pairs, `μ (Δ 1) = ∑ x i * y i`. -/
theorem mul'_copairingComul_one (s : Finset ι) (x y : ι → A) :
    LinearMap.mul' R A (copairingComul R s x y 1) = ∑ i ∈ s, x i * y i := by
  rw [copairingComul_apply, map_sum]
  simp

end Copairing

section Examples

variable (R : Type*) [CommSemiring R]

/-- For the group algebra of a finite group with the coefficient of the identity as counit,
`μ (Δ 1)` is the order of the group times the identity. -/
theorem mul'_comul_one_groupAlgebra (G : Type*) [Group G] [Fintype G] :
    LinearMap.mul' R (MonoidAlgebra R G) ((groupCoalgebra R G).comul 1) =
      Fintype.card G • (1 : MonoidAlgebra R G) := by
  change LinearMap.mul' R (MonoidAlgebra R G) (copairingComul R _ _ _ 1) = _
  rw [mul'_copairingComul_one]
  simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]

/-- For the matrix algebra with the trace as counit, `μ (Δ 1)` is the size of the matrices times
the identity. -/
theorem mul'_comul_one_matrix (n : Type*) [Fintype n] [DecidableEq n] :
    LinearMap.mul' R (Matrix n n R) ((matrixCoalgebra R n).comul 1) =
      Fintype.card n • (1 : Matrix n n R) := by
  change LinearMap.mul' R (Matrix n n R) (copairingComul R _ _ _ 1) = _
  rw [mul'_copairingComul_one, Fintype.sum_prod_type]
  simp only [Matrix.single_mul_single_same, mul_one, Finset.sum_const, Finset.card_univ]
  rw [← Finset.smul_sum, Matrix.sum_single_one]

/-- For the dual numbers with the coefficient of `ε` as counit, `μ (Δ 1) = 2 ε`. -/
theorem mul'_comul_one_dualNumber :
    LinearMap.mul' R (DualNumber R) ((dualNumberCoalgebra R).comul 1) =
      2 • (DualNumber.eps : DualNumber R) := by
  change LinearMap.mul' R (DualNumber R) (copairingComul R _ _ _ 1) = _
  rw [mul'_copairingComul_one]
  simp [Fin.sum_univ_two, dualNumberLeft, dualNumberRight, two_smul]

/-- For the functions on a finite set with the weighted sum as counit, `μ (Δ 1)` is the function
`i ↦ θ i⁻¹`. -/
theorem mul'_comul_one_weighted {ι : Type*} [Fintype ι] [DecidableEq ι] (θ : ι → Rˣ) :
    LinearMap.mul' R (ι → R) ((weightedCoalgebra R θ).comul 1) = fun i => (↑(θ i)⁻¹ : R) := by
  change LinearMap.mul' R (ι → R) (copairingComul R _ _ _ 1) = _
  rw [mul'_copairingComul_one]
  funext j
  simp [Pi.single_apply]

end Examples

end Frobenius
