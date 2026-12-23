/-
The statistics of sequences in the homology of torus links with one full twist.
-/
import Canon.Lemmas.TorusLinkHomology.FullTwistDegreeZero
import Canon.Published2.TorusLinkHomology.SequenceStatistics

/-!
# Statistics of sequences of natural numbers

The proof of the formula for the homology of the torus links with one full twist takes the two
statistics on lists, by recursion.  On the list of values of a function they are the official ones.

## Main results

* `Published2.Links.TorusLinkHomology.listA_ofFn`
* `Published2.Links.TorusLinkHomology.listB_ofFn`
-/

open EliasHogancamp.DegreeZero Finset

namespace Published2.Links.TorusLinkHomology

/-- The number of pairs of places of a list with equal entries, counted by the entries. -/
theorem listA_eq_sum {T : Finset ℕ} (l : List ℕ) (h : ∀ x ∈ l, x ∈ T) :
    listA l = ∑ k ∈ T, (l.count k).choose 2 := by
  induction l with
  | nil => simp [listA]
  | cons s l ih =>
    rw [listA, ih fun x hx => h x (List.mem_cons_of_mem s hx)]
    have hk : ∀ k, ((s :: l).count k).choose 2 =
        (if k = s then l.count k else 0) + (l.count k).choose 2 := by
      intro k
      rw [List.count_cons]
      by_cases hks : k = s
      · simp [hks, Nat.choose_succ_succ' _ 1]
      · simp [hks, Ne.symm hks]
    simp_rw [hk, sum_add_distrib, sum_ite_eq', h s List.mem_cons_self, if_true]

/-- **Equal values.**  The statistic `a` on the list of values of a function is the official one. -/
theorem listA_ofFn {n : ℕ} (σ : Fin n → ℕ) :
    listA (List.ofFn σ) = Published2.TorusLinkHomology.equalPairs σ := by
  rw [listA_eq_sum (T := univ.image σ) _ (by simp)]
  exact sum_congr rfl fun k _ => by rw [count_ofFn_eq_card]

/-- **Values that follow each other.**  The statistic `b` on the list of values of a function is the
official one. -/
theorem listB_ofFn {n : ℕ} (σ : Fin n → ℕ) :
    listB (List.ofFn σ) = Published2.TorusLinkHomology.successorPairs σ := by
  induction n with
  | zero => simp [listB, Published2.TorusLinkHomology.successorPairs]
  | succ n ih =>
    rw [List.ofFn_succ, listB, ih, count_ofFn_eq_card]
    simp only [Published2.TorusLinkHomology.successorPairs, card_filter, Fintype.sum_prod_type,
      Fin.sum_univ_succ]
    simp

end Published2.Links.TorusLinkHomology
