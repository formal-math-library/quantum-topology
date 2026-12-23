/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.ReachableClusters
import Canon.Lemmas.Cluster.ExchangeType

/-!
# Opposite exchange matrices

A seed and the seed with the opposite exchange matrix have the same clusters.

## Main statements

* `FurtherTheorems.HernandezLeclerc.clusterVariables_neg`,
  `FurtherTheorems.HernandezLeclerc.clusterMonomials_neg`,
  `FurtherTheorems.HernandezLeclerc.clusterSubring_neg`.
-/

namespace FurtherTheorems.HernandezLeclerc

open Cluster SkewSymmetrizableSeed

variable {F : Type*} [Field F] {m : ℕ} {ex : Finset (Fin m)} {x : Fin m → F}
  {B : Matrix (Fin m) ex ℤ}

/-- The mutation with the opposite matrix has the same cluster and the opposite matrix. -/
theorem mutationAt_neg (k : ex) (x : Fin m → F) (B : Matrix (Fin m) ex ℤ) :
    mutationAt k x (-B) = ((mutationAt k x B).1, -(mutationAt k x B).2) := by
  refine Prod.ext ?_ ?_
  · simp only [mutationAt, Matrix.neg_apply, neg_neg]
    rw [add_comm]
  · ext i j
    simp only [mutationAt, Matrix.neg_apply]
    by_cases h : i = (k : Fin m) ∨ j = k
    · rw [matrixMutation_of_eq _ _ k i j h, matrixMutation_of_eq _ B k i j h, Matrix.neg_apply]
    · rw [not_or] at h
      rw [matrixMutation_of_ne _ _ k i j h.1 h.2, matrixMutation_of_ne _ B k i j h.1 h.2]
      simp only [Matrix.neg_apply, neg_neg]
      have h1 := max_zero_sub_max_neg_zero (B i k)
      have h2 := max_zero_sub_max_neg_zero (B k j)
      linear_combination B k j * h1 - B i k * h2

/-- Mutations at opposite matrices lead to the same clusters. -/
theorem labelledReachable_neg {T : (Fin m → F) × Matrix (Fin m) ex ℤ}
    (h : LabelledReachable (x, B) T) : LabelledReachable (x, -B) (T.1, -T.2) := by
  induction h with
  | refl => exact .refl
  | tail _ hb ih =>
    obtain ⟨k, rfl⟩ := hb
    exact ih.tail ⟨k, (mutationAt_neg k _ _).symm⟩

/-- The cluster variables are those of the opposite matrix. -/
theorem clusterVariables_neg (x : Fin m → F) (B : Matrix (Fin m) ex ℤ) :
    clusterVariables (x, -B) = clusterVariables (x, B) := by
  refine Set.Subset.antisymm ?_ ?_ <;> rintro z ⟨T, hT, u, hu⟩
  · have h := labelledReachable_neg hT
    rw [neg_neg] at h
    exact ⟨_, h, u, hu⟩
  · exact ⟨_, labelledReachable_neg hT, u, hu⟩

/-- The cluster monomials are those of the opposite matrix. -/
theorem clusterMonomials_neg (x : Fin m → F) (B : Matrix (Fin m) ex ℤ) :
    clusterMonomials (x, -B) = clusterMonomials (x, B) := by
  refine Set.Subset.antisymm ?_ ?_ <;> rintro z ⟨T, hT, u, hu⟩
  · have h := labelledReachable_neg hT
    rw [neg_neg] at h
    exact ⟨_, h, u, hu⟩
  · exact ⟨_, labelledReachable_neg hT, u, hu⟩

/-- The cluster algebra is that of the opposite matrix. -/
theorem clusterSubring_neg (x : Fin m → F) (B : Matrix (Fin m) ex ℤ) :
    clusterSubring (x, -B) = clusterSubring (x, B) := by
  rw [clusterSubring, clusterVariables_neg, clusterSubring]

end FurtherTheorems.HernandezLeclerc
