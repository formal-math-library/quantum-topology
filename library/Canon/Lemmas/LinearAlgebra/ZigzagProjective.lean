/-
A module with a dual in the monoidal sense is finitely generated and projective.
-/
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Modules with a dual are finitely generated and projective

Let `M` and `N` be modules over a commutative ring `R` with a coevaluation `η : R → M ⊗ N` and
an evaluation `ε : N ⊗ M → R` such that `(M ⊗ ε) ∘ (η ⊗ M)` is the identity of `M` (one zigzag
identity is enough).  Writing `η 1 = ∑ aⱼ ⊗ bⱼ`, the identity says `x = ∑ ε (bⱼ ⊗ x) aⱼ` for all
`x`, a dual basis: `M` is a direct summand of `R ^ n`.  This is the converse of the existence of
the coevaluation of a finitely generated projective module.

* `Module.exists_comp_eq_id_of_zigzag`: the identity of `M` factors through some `R ^ n`.
* `Module.finite_of_zigzag`, `Module.projective_of_zigzag`.
-/

open TensorProduct

namespace Module

variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- A module `M` over a commutative ring with a coevaluation `η : R → M ⊗ N` and an evaluation
`ε : N ⊗ M → R` that satisfy the zigzag identity `(M ⊗ ε) ∘ (η ⊗ M) = id` is a direct summand of
a free module of finite rank: the identity of `M` factors through `R ^ n`. -/
theorem exists_comp_eq_id_of_zigzag (η : R →ₗ[R] M ⊗[R] N) (ε : N ⊗[R] M →ₗ[R] R)
    (h : ∀ x : M, TensorProduct.rid R M
      (ε.lTensor M (TensorProduct.assoc R M N M (η 1 ⊗ₜ[R] x))) = x) :
    ∃ (n : ℕ) (i : M →ₗ[R] Fin n → R) (p : (Fin n → R) →ₗ[R] M), p ∘ₗ i = LinearMap.id := by
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset (η 1)
  obtain ⟨n, e⟩ : ∃ n : ℕ, Nonempty (Fin n ≃ S) := ⟨S.card, ⟨S.equivFin.symm⟩⟩
  obtain ⟨e⟩ := e
  refine ⟨n, LinearMap.pi fun j => ε ∘ₗ TensorProduct.mk R N M (e j).1.2,
    Fintype.linearCombination R fun j => (e j).1.1, LinearMap.ext fun x => ?_⟩
  rw [LinearMap.comp_apply, Fintype.linearCombination_apply, LinearMap.id_apply]
  conv_rhs => rw [← h x, hS]
  rw [TensorProduct.sum_tmul, map_sum, map_sum, map_sum, ← Finset.sum_coe_sort S,
    ← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
  rfl

/-- A module that has a dual in the sense of monoidal categories (a coevaluation and an
evaluation that satisfy the zigzag identity) is finitely generated. -/
theorem finite_of_zigzag (η : R →ₗ[R] M ⊗[R] N) (ε : N ⊗[R] M →ₗ[R] R)
    (h : ∀ x : M, TensorProduct.rid R M
      (ε.lTensor M (TensorProduct.assoc R M N M (η 1 ⊗ₜ[R] x))) = x) :
    Module.Finite R M := by
  obtain ⟨n, i, p, hp⟩ := exists_comp_eq_id_of_zigzag η ε h
  exact Module.Finite.of_surjective p fun x => ⟨i x, LinearMap.congr_fun hp x⟩

/-- A module that has a dual in the sense of monoidal categories (a coevaluation and an
evaluation that satisfy the zigzag identity) is projective. -/
theorem projective_of_zigzag (η : R →ₗ[R] M ⊗[R] N) (ε : N ⊗[R] M →ₗ[R] R)
    (h : ∀ x : M, TensorProduct.rid R M
      (ε.lTensor M (TensorProduct.assoc R M N M (η 1 ⊗ₜ[R] x))) = x) :
    Module.Projective R M := by
  obtain ⟨n, i, p, hp⟩ := exists_comp_eq_id_of_zigzag η ε h
  exact Module.Projective.of_split i p hp

end Module
