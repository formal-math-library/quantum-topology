/-
The supports of products, sums and adjoints of operators on a system of sites.
-/
import Canon.Lemmas.Quantum.SiteString
import Canon.Lemmas.Quantum.SiteOperator
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Supports of products, sums and adjoints

The operators `A ⊗ 1` on a fixed set of sites are closed under products, sums and adjoints. So the
support of a product or of a sum lies in the union of the supports, an adjoint has no larger
support, and a multiple of the identity has empty support.

## Main results

* `Published.QuantumLattice.support_mul_subset`, `Published.QuantumLattice.support_add_subset`
* `Published.QuantumLattice.support_star_subset`, `Published.QuantumLattice.support_algebraMap`
-/

open Quantum
open scoped Kronecker

namespace Published.QuantumLattice

variable {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)]

/-- Splitting every configuration into its parts on and off `S` makes `A ⊗ 1` the Kronecker product
of `A` with the identity matrix. -/
theorem localOpOn_eq_kronecker (S : Finset X) (A : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ) :
    localOpOn S A = Matrix.toEuclideanCLM (𝕜 := ℂ)
      ((A ⊗ₖ (1 : Matrix (∀ i : {x // x ∉ S}, L i) (∀ i : {x // x ∉ S}, L i) ℂ)).submatrix
        (Equiv.piEquivPiSubtypeProd (· ∈ S) L) (Equiv.piEquivPiSubtypeProd (· ∈ S) L)) := by
  rw [localOpOn]
  congr 1
  ext x y
  simp [Matrix.one_apply, funext_iff]

/-- `A ↦ A ⊗ 1` respects products. -/
theorem localOpOn_mul (S : Finset X) (A B : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ) :
    localOpOn S (A * B) = localOpOn S A * localOpOn S B := by
  rw [localOpOn_eq_kronecker, localOpOn_eq_kronecker, localOpOn_eq_kronecker, ← map_mul,
    Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, one_mul]

/-- `A ↦ A ⊗ 1` respects adjoints. -/
theorem localOpOn_star (S : Finset X) (A : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ) :
    localOpOn S (star A) = star (localOpOn S A) := by
  rw [localOpOn_eq_kronecker, localOpOn_eq_kronecker, ← map_star, Matrix.star_eq_conjTranspose,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]

/-- A site is outside the support of an operator exactly when the operator acts only on some set of
sites that does not contain it. -/
theorem notMem_support_iff {O : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)}
    {x : X} : x ∉ support O ↔ ∃ S : Finset X, x ∉ S ∧ ∃ A, O = localOpOn S A := by
  simp [support, and_comm]

/-- Two operators whose supports miss a site act both only on one set of sites that misses it. -/
theorem exists_common_localOpOn
    {O O' : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)} {x : X}
    (h : x ∉ support O) (h' : x ∉ support O') :
    ∃ S : Finset X, x ∉ S ∧ (∃ A, O = localOpOn S A) ∧ ∃ A, O' = localOpOn S A := by
  obtain ⟨S, hS, A, rfl⟩ := notMem_support_iff.1 h
  obtain ⟨S', hS', A', rfl⟩ := notMem_support_iff.1 h'
  exact ⟨S ∪ S', by simp [hS, hS'], exists_localOpOn_eq_of_subset Finset.subset_union_left A,
    exists_localOpOn_eq_of_subset Finset.subset_union_right A'⟩

/-- The support of a product lies in the union of the supports. -/
theorem support_mul_subset
    (O O' : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) :
    support (O * O') ⊆ support O ∪ support O' := by
  intro x hx
  by_contra h
  rw [Set.mem_union, not_or] at h
  obtain ⟨S, hS, ⟨A, rfl⟩, A', rfl⟩ := exists_common_localOpOn h.1 h.2
  exact notMem_support_iff.2 ⟨S, hS, A * A', (localOpOn_mul S A A').symm⟩ hx

/-- The support of a sum lies in the union of the supports. -/
theorem support_add_subset
    (O O' : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) :
    support (O + O') ⊆ support O ∪ support O' := by
  intro x hx
  by_contra h
  rw [Set.mem_union, not_or] at h
  obtain ⟨S, hS, ⟨A, rfl⟩, A', rfl⟩ := exists_common_localOpOn h.1 h.2
  exact notMem_support_iff.2 ⟨S, hS, A + A', (SiteString.localOpOn_add S A A').symm⟩ hx

/-- The support of an adjoint lies in the support of the operator. -/
theorem support_star_subset
    (O : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) :
    support (star O) ⊆ support O := by
  intro x hx
  by_contra h
  obtain ⟨S, hS, A, rfl⟩ := notMem_support_iff.1 h
  exact notMem_support_iff.2 ⟨S, hS, star A, (localOpOn_star S A).symm⟩ hx

/-- A multiple of the identity has empty support. -/
theorem support_algebraMap (c : ℂ) : support (algebraMap ℂ
    (EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) c) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x => notMem_support_iff.2 ⟨∅, by simp, c • 1, ?_⟩
  rw [localOpOn_smul_one, Algebra.algebraMap_eq_smul_one]

end Published.QuantumLattice
