/-
Elimination on a linear chain of a plumbing graph.
-/
import Canon.Lemmas.GukovManolescu.AttachChain

/-!
# Elimination on a chain

The continued fraction of a chain attached to a plumbing graph relates the first value on the chain
to the value at the vertex of attachment and to the rows of the chain, whatever the signs of the
eigenvalues are.

* `FurtherTheorems.PlumbedSurgery.exists_chain_elimination`: the elimination from the free end.

Lemma-level file: no notion of the library is defined here.
-/

open Plumbing

namespace FurtherTheorems.PlumbedSurgery

/-- **Elimination on a chain.**  The numerator `P` and the denominator `R` of the continued fraction
of a chain are coprime, and `P y₀ + R x` is an integral combination `∑ A j · row j` of the rows of
the chain, for all values `y` on it and `x` before it; the coefficient at the free end is a unit. -/
theorem exists_chain_elimination {n : ℕ} (k : Fin (n + 1) → ℤ) :
    IsCoprime (chainPair (List.ofFn k)).1 (chainPair (List.ofFn k)).2 ∧
    ∃ A : Fin (n + 1) → ℤ, IsUnit (A (Fin.last n)) ∧ ∀ (x : ℚ) (y : Fin (n + 1) → ℚ),
      ((chainPair (List.ofFn k)).1 : ℚ) * y 0 + (chainPair (List.ofFn k)).2 * x =
        ∑ j, (A j : ℚ) * chainRow k x y j := by
  induction n with
  | zero =>
    refine ⟨by simpa [List.ofFn_succ, chainPair] using isCoprime_one_right,
      fun _ => 1, isUnit_one, fun x y => ?_⟩
    have hrow : chainRow k x y 0 = k 0 * y 0 + x := by
      rw [chainRow, show (0 : Fin (0 + 1)).succ = Fin.last (0 + 1) from rfl, Fin.snoc_last,
        Fin.castSucc_zero, Fin.cons_zero, add_zero]
    simp [hrow, List.ofFn_succ, chainPair]
  | succ n ih =>
    obtain ⟨hco, A, hA, hrel⟩ := ih (Fin.tail k)
    rw [List.ofFn_succ, show (fun i : Fin (n + 1) => k i.succ) = Fin.tail k from rfl]
    simp only [chainPair]
    set P := (chainPair (List.ofFn (Fin.tail k))).1
    set R := (chainPair (List.ofFn (Fin.tail k))).2
    refine ⟨?_, Fin.cons P (-A), ?_, fun x y => ?_⟩
    · have h := (IsCoprime.neg_left hco.symm).add_mul_right_left (k 0)
      rwa [neg_add_eq_sub] at h
    · rw [← Fin.succ_last, Fin.cons_succ]
      simpa using hA
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Pi.neg_apply, Int.cast_neg, neg_mul,
        Finset.sum_neg_distrib, chainRow_succ, chainRow_zero_succ]
      rw [← hrel (y 0) (Fin.tail y), Fin.tail_def]
      push_cast
      simp only [Fin.succ_zero_eq_one]
      ring

end FurtherTheorems.PlumbedSurgery
