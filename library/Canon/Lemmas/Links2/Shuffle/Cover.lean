import Canon.Published2.Shuffle
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The simplices of the shuffles cover the product

Two lists of weights with the same sum come from weights on the vertices of one shuffle.
-/

namespace Published2.Shuffle

/-- Two lists of non-negative weights with the same sum come from non-negative weights on the places
of a lattice path. -/
theorem exists_path_weights (n : ℕ) : ∀ {p q : ℕ} (_ : p + q = n) (x : Fin (p + 1) → ℝ)
    (y : Fin (q + 1) → ℝ), (∀ i, 0 ≤ x i) → (∀ j, 0 ≤ y j) → ∑ i, x i = ∑ j, y j →
    ∃ (s : Fin (n + 1) → Fin (p + 1) × Fin (q + 1)) (z : Fin (n + 1) → ℝ),
      (Monotone s ∧ ∀ t, ((s t).1 : ℕ) + (s t).2 = t) ∧ (∀ t, 0 ≤ z t) ∧
        (∀ i, ∑ t, (if (s t).1 = i then z t else 0) = x i) ∧
          ∀ j, ∑ t, (if (s t).2 = j then z t else 0) = y j := by
  induction n with
  | zero =>
    intro p q h x y hx hy hxy
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 h
    refine ⟨fun _ => (0, 0), fun _ => x 0, ⟨fun _ _ _ => le_rfl, fun t => ?_⟩, fun _ => hx 0,
      fun i => ?_, fun j => ?_⟩
    · simp
    · rw [Subsingleton.elim (α := Fin 1) i 0]
      simp
    · rw [Subsingleton.elim (α := Fin 1) j 0]
      simpa using hxy
  | succ n ih =>
    -- a step in the first direction
    have left : ∀ {p q : ℕ} (_ : p + 1 + q = n + 1) (x : Fin (p + 2) → ℝ) (y : Fin (q + 1) → ℝ),
        (∀ i, 0 ≤ x i) → (∀ j, 0 ≤ y j) → ∑ i, x i = ∑ j, y j → x 0 ≤ y 0 →
        ∃ (s : Fin (n + 2) → Fin (p + 2) × Fin (q + 1)) (z : Fin (n + 2) → ℝ),
          (Monotone s ∧ ∀ t, ((s t).1 : ℕ) + (s t).2 = t) ∧ (∀ t, 0 ≤ z t) ∧
            (∀ i, ∑ t, (if (s t).1 = i then z t else 0) = x i) ∧
              ∀ j, ∑ t, (if (s t).2 = j then z t else 0) = y j := by
      intro p q h x y hx hy hxy h0
      obtain ⟨s, z, ⟨hs, hst⟩, hz, h1, h2⟩ := ih (show p + q = n by omega) (Fin.tail x)
        (Function.update y 0 (y 0 - x 0)) (fun i => hx _) (fun j => by
          by_cases hj : j = 0
          · subst hj; simpa using h0
          · simpa [hj] using hy j) (by
          rw [Fin.sum_univ_succ] at hxy
          rw [Finset.sum_update_of_mem (Finset.mem_univ _)]
          have := Finset.add_sum_erase Finset.univ y (Finset.mem_univ 0)
          simp only [Fin.tail, Finset.sdiff_singleton_eq_erase]
          linarith)
      refine ⟨Fin.cons (0, 0) fun t => ((s t).1.succ, (s t).2), Fin.cons (x 0) z, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
      · refine Fin.cases (fun t _ => ?_) (fun t => Fin.cases (fun h => ?_) fun t' h => ?_)
        · exact ⟨Fin.zero_le _, Fin.zero_le _⟩
        · exact absurd h (Fin.succ_pos t).not_ge
        · have h3 := hs (Fin.succ_le_succ_iff.1 h)
          exact ⟨Fin.succ_le_succ_iff.2 h3.1, h3.2⟩
      · refine Fin.cases rfl fun t => ?_
        have h3 := hst t
        simp only [Fin.cons_succ, Fin.val_succ]
        omega
      · exact Fin.cases (hx 0) hz
      · refine Fin.cases ?_ fun i => ?_
        · rw [Fin.sum_univ_succ]
          simp [Fin.succ_ne_zero]
        · rw [Fin.sum_univ_succ]
          simpa [(Fin.succ_ne_zero i).symm, Fin.tail] using h1 i
      · intro j
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, h2]
        by_cases hj : j = 0
        · subst hj; simp
        · simp [hj, Ne.symm hj]
    -- a step in the second direction
    have right {p q : ℕ} (h : p + (q + 1) = n + 1) (x : Fin (p + 1) → ℝ) (y : Fin (q + 2) → ℝ)
        (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) (hxy : ∑ i, x i = ∑ j, y j) (h0 : y 0 ≤ x 0) :
        ∃ (s : Fin (n + 2) → Fin (p + 1) × Fin (q + 2)) (z : Fin (n + 2) → ℝ),
          (Monotone s ∧ ∀ t, ((s t).1 : ℕ) + (s t).2 = t) ∧ (∀ t, 0 ≤ z t) ∧
            (∀ i, ∑ t, (if (s t).1 = i then z t else 0) = x i) ∧
              ∀ j, ∑ t, (if (s t).2 = j then z t else 0) = y j := by
      obtain ⟨s, z, ⟨hs, hst⟩, hz, h1, h2⟩ :=
        left (show q + 1 + p = n + 1 by omega) y x hy hx hxy.symm h0
      exact ⟨fun t => (s t).swap, z, ⟨fun _ _ h => (hs h).symm, fun t => (add_comm _ _).trans (hst t)⟩,
        hz, h2, h1⟩
    intro p q h x y hx hy hxy
    rcases p with _ | p
    · obtain rfl : q = n + 1 := by omega
      refine right h x y hx hy hxy ?_
      have h1 : ∑ i, x i = x 0 := Fin.sum_univ_one _
      rw [← h1, hxy]
      exact Finset.single_le_sum (fun j _ => hy j) (Finset.mem_univ 0)
    rcases q with _ | q
    · refine left h x y hx hy hxy ?_
      have h1 : ∑ j, y j = y 0 := Fin.sum_univ_one _
      rw [← h1, ← hxy]
      exact Finset.single_le_sum (fun i _ => hx i) (Finset.mem_univ 0)
    · rcases le_total (x 0) (y 0) with h0 | h0
      · exact left h x y hx hy hxy h0
      · exact right h x y hx hy hxy h0

end Published2.Shuffle
