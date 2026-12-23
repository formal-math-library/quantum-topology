/-
Fishburn matrices as finitely supported functions.
-/
import Canon.Lemmas.Fishburn.Matrices
import Canon.Published2.Fishburn

/-!
# Fishburn matrices

The proofs write the Fishburn matrices `Fishburn.fishburnMatrices` as finitely supported functions
on the pairs of indices. They are the official `Published2.Fishburn.matrices` of the same size and
weight.
-/

open Finset

namespace Published2.Links.Fishburn

variable {k n : ℕ}

/-- **A function on the pairs of indices is a Fishburn matrix of the proofs exactly if its matrix is
an official one.** -/
theorem mem_matrices_iff (M : Fin k × Fin k →₀ ℕ) :
    (Matrix.of fun i j => M (i, j)) ∈ Published2.Fishburn.matrices k n ↔
      M ∈ _root_.Fishburn.fishburnMatrices k n := by
  have h : (Matrix.of fun i j => M (i, j)).BlockTriangular id ↔
      M.support ⊆ _root_.Fishburn.upperCells k := by
    simp only [subset_iff, _root_.Fishburn.upperCells, mem_filter_univ, Finsupp.mem_support_iff,
      Prod.forall]
    exact forall₂_congr fun i j => by
      rw [← not_lt, ne_eq, not_imp_not]
      rfl
  have hsum : ∑ i, ∑ j, M (i, j) = ∑ p, M p := (Fintype.sum_prod_type _).symm
  simp only [Published2.Fishburn.matrices, _root_.Fishburn.fishburnMatrices, Set.mem_ofPred_eq,
    mem_filter, mem_finsuppAntidiag, h, Matrix.of_apply, hsum]
  have hs (h₁ : M.support ⊆ _root_.Fishburn.upperCells k) :
      ∑ p ∈ _root_.Fishburn.upperCells k, M p = ∑ p, M p :=
    sum_subset (subset_univ _) fun p _ hp => Finsupp.notMem_support_iff.1 fun hs => hp (h₁ hs)
  exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨⟨(hs h₁).trans h₂, h₁⟩, h₃⟩,
    fun ⟨⟨h₂, h₁⟩, h₃⟩ => ⟨h₁, (hs h₁).symm.trans h₂, h₃⟩⟩

/-- The Fishburn matrices of the proofs correspond to the official ones. -/
noncomputable def matricesEquiv (k n : ℕ) :
    _root_.Fishburn.fishburnMatrices k n ≃ Published2.Fishburn.matrices k n :=
  (Finsupp.equivFunOnFinite.trans (Equiv.curry (Fin k) (Fin k) ℕ)).subtypeEquiv fun M =>
    (mem_matrices_iff M).symm

end Published2.Links.Fishburn
