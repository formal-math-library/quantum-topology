import Canon.Cluster.FieldSeedMutationAt
import Canon.Lemmas.Cluster.FiniteType.RealExchange

/-!
# Exchanges of real tuples are seed mutations

`Cluster.FiniteType.RealStep` relates two pairs of a real tuple and an integer square matrix when
the second pair arises from the first by an exchange. `Cluster.SkewSymmetrizableSeed.mutationAt`
mutates a family in a field, labelled by `0, …, m - 1`, together with an integer matrix whose
columns are labelled by some of these labels. For the field of real numbers, with a column for every
label, the relation says that the second pair is a mutation of the first.

## Main definitions

* `Published.Links.RealStep.relabel`: the pairs for any finite set of labels as pairs for the labels
  `0, …, m - 1`.

## Main results

* `Published.Links.RealStep.realStep_iff`: the relation is the one-step relation of mutation.
-/

namespace Published.Links.RealStep

open Cluster Cluster.FiniteType SkewSymmetrizableSeed

variable {ι : Type*} {m : ℕ}

/-- An enumeration of the labels turns pairs of a tuple and a square matrix into pairs with the
labels `0, …, m - 1`, all of them labels of columns. -/
def relabel (σ : ι ≃ Fin m) : (ι → ℝ) × Matrix ι ι ℤ ≃
    (Fin m → ℝ) × Matrix (Fin m) (Finset.univ : Finset (Fin m)) ℤ :=
  (σ.arrowCongr (Equiv.refl ℝ)).prodCongr
    (Matrix.reindex σ (σ.trans (Equiv.subtypeUnivEquiv Finset.mem_univ).symm))

variable [Fintype ι] [DecidableEq ι]

/-- The exchange at the label `i` is the mutation at the number of `i`. -/
theorem relabel_exchange (σ : ι ≃ Fin m) (p : (ι → ℝ) × Matrix ι ι ℤ) (i : ι) :
    relabel σ (realExchange p.2 p.1 i, matrixMutation id p.2 i) =
      mutationAt ⟨σ i, Finset.mem_univ _⟩ (relabel σ p).1 (relabel σ p).2 := by
  refine Prod.ext (funext fun j => ?_) (Matrix.ext fun j k => ?_)
  · obtain ⟨j, rfl⟩ := σ.surjective j
    rcases eq_or_ne j i with rfl | h
    · simp [relabel, realExchange, mutationAt, ← Equiv.prod_comp σ]
    · simp [relabel, realExchange, mutationAt, h]
  · simp [relabel, mutationAt, matrixMutation, Equiv.symm_apply_eq, Subtype.ext_iff]

/-- **Exchanges are mutations.** For every enumeration of the labels, two pairs are related by
`Cluster.FiniteType.RealStep` exactly when the second is the mutation
`Cluster.SkewSymmetrizableSeed.mutationAt` of the first at one of the labels. -/
theorem realStep_iff (σ : ι ≃ Fin m) (p q : (ι → ℝ) × Matrix ι ι ℤ) :
    RealStep p q ↔ ∃ k, relabel σ q = mutationAt k (relabel σ p).1 (relabel σ p).2 := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, relabel_exchange σ p i⟩
  · rintro ⟨⟨k, hk⟩, h⟩
    obtain ⟨i, rfl⟩ := σ.surjective k
    exact ⟨i, (relabel σ).injective (h.trans (relabel_exchange σ p i).symm)⟩

end Published.Links.RealStep
