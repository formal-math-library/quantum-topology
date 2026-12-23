/-
Ground spaces of sums of projections.
-/
import Canon.Lemmas.LevinWen.GroundSpace
import Canon.Lemmas.Quantum.KitaevModel
import Mathlib.Algebra.Star.StarProjection

/-!
# Ground spaces of projection Hamiltonians

For orthogonal projections `A s` and `B p` with a common non-zero fixed vector, the ground space
of `-∑ s, A s - ∑ p, B p` is the space of their common fixed vectors; no commutation is needed.
-/

open Quantum (groundSpace)

namespace LatticeConjectures

variable {ι : Type*} [Fintype ι]

/-- For orthogonal projections `A s` and `B p` with a common non-zero fixed vector, the ground
space of `-∑ s, A s - ∑ p, B p` consists of the vectors that all of them fix. -/
theorem mem_groundSpace_neg_sum_sub_sum_iff {σ π : Type*} [Fintype σ] [Fintype π]
    {A : σ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}
    {B : π → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}
    (hA : ∀ s, IsStarProjection (A s)) (hB : ∀ p, IsStarProjection (B p))
    (h0 : ∃ ψ, ψ ≠ 0 ∧ (∀ s, A s ψ = ψ) ∧ ∀ p, B p ψ = ψ) (ψ : EuclideanSpace ℂ ι) :
    ψ ∈ groundSpace (-(∑ s, A s) - ∑ p, B p) ↔ (∀ s, A s ψ = ψ) ∧ ∀ p, B p ψ = ψ := by
  have hsum : -(∑ s, A s) - ∑ p, B p = -∑ i, Sum.elim A B i := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_add, sub_eq_add_neg]
  have hP : ∀ i, IsStarProjection (Sum.elim A B i) := fun i => by
    cases i with
    | inl s => exact hA s
    | inr p => exact hB p
  obtain ⟨φ, hφ, hφA, hφB⟩ := h0
  rw [hsum, ← SetLike.mem_coe, Quantum.groundSpace_neg_sum_of_norm_two_smul_sub _
    (fun i => Quantum.norm_two_smul_apply_sub_of_isSelfAdjoint _ (hP i).isSelfAdjoint
      (hP i).isIdempotentElem.eq) (fun i => (hP i).isSelfAdjoint)
    ⟨φ, hφ, Sum.forall.mpr ⟨hφA, hφB⟩⟩]
  exact Sum.forall

end LatticeConjectures
