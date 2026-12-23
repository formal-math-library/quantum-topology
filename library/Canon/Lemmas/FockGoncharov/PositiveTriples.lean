/-
The number of triples of positive integers with a given sum.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/-!
# Triples of positive integers

## Main result

* `FockGoncharov.card_positiveTriples`: there are `(m - 1) (m - 2) / 2` with sum `m`.
-/

namespace FockGoncharov

/-- The number of triples of positive integers with sum `m`. -/
theorem card_positiveTriples (m : ℕ) :
    ((Finset.Nat.antidiagonalTuple 3 m).filter fun a => ∀ i, a i ≠ 0).card =
      (m - 1) * (m - 2) / 2 := by
  have h : ((Finset.Nat.antidiagonalTuple 3 m).filter fun a => ∀ i, a i ≠ 0).card =
      ((Finset.range (m - 1)).sigma fun t => Finset.range t).card := by
    refine Finset.card_bij (fun a _ => ⟨a 0 + a 1 - 1, a 0 - 1⟩) (fun a ha => ?_)
      (fun a ha b hb h => ?_) (fun p hp => ?_)
    · simp only [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at ha
      have := ha.2 0
      have := ha.2 1
      have := ha.2 2
      simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · simp only [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at ha hb
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      have := ha.2 0
      have := ha.2 1
      have := hb.2 0
      have := hb.2 1
      funext i
      fin_cases i <;> simp <;> omega
    · simp only [Finset.mem_sigma, Finset.mem_range] at hp
      refine ⟨![p.2 + 1, p.1 - p.2, m - (p.1 + 1)], ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three,
          Fin.forall_fin_succ]
        simp
        omega
      · refine Sigma.ext ?_ (heq_of_eq ?_) <;> simp; exact Nat.add_sub_of_le hp.2.le
  rw [h, Finset.card_sigma, Finset.sum_congr rfl fun t _ => Finset.card_range t,
    Finset.sum_range_id]
  congr 2

end FockGoncharov
