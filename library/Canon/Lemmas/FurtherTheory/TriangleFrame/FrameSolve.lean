/-
Matrices are determined by minors.
-/
import Canon.Lemmas.FurtherTheory.TriangleFrame.ForwardSums
import Canon.Lemmas.FurtherTheory.TriangleFrame.Monomials

/-!
# Triangular matrices with given minors

An upper triangular matrix is determined, up to its first column, by its quantum minors of
consecutive rows and of the last columns, if these are units.  Three such matrices, one for each
corner of a triangle, are determined altogether if the products that turn at a side vanish in one
entry.

## Main results

* `QuantumGroup.eq_of_minors`: the entries outside the first column.
* `QuantumGroup.eq_of_frame`: the matrices of the three corners.
-/

open Finset

namespace QuantumGroup

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B] {q : Rˣ} {n : ℕ}

/-- Upper triangular matrices with the same minors of consecutive rows and of the last columns have
the same entries outside the first column, if the minors are units. -/
theorem eq_of_minors {X Y : ℕ → ℕ → B} (hX : ∀ i j, j < i → X i j = 0)
    (hY : ∀ i j, j < i → Y i j = 0)
    (h : ∀ i j k : ℕ, i + j + k = n → 0 < k → k < n →
      IsUnit (qdet q fun r c : Fin k => Y (i + r) (i + j + c)) ∧
        qdet q (fun r c : Fin k => X (i + r) (i + j + c)) =
          qdet q fun r c : Fin k => Y (i + r) (i + j + c)) :
    ∀ k, 0 < k → k < n → ∀ i, X i (n - k) = Y i (n - k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk hkn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  -- the rows from the diagonal upwards
  suffices H : ∀ j i, i + j + (m + 1) = n → X i (i + j) = Y i (i + j) from fun i => by
    rcases Nat.lt_or_ge (n - (m + 1)) i with hi | hi
    · rw [hX _ _ hi, hY _ _ hi]
    · have := H (n - (m + 1) - i) i (by omega)
      rwa [show i + (n - (m + 1) - i) = n - (m + 1) by omega] at this
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ihj =>
  intro i hi
  have hcol : ∀ (r : ℕ) (c : Fin m), X r (i + j + c.succ) = Y r (i + j + c.succ) := fun r c => by
    have := ih (m - c) (by omega) (by omega) (by omega) r
    rwa [show n - (m - c) = i + j + c.succ by rw [Fin.val_succ]; omega] at this
  have hrow : ∀ r : Fin m, X (i + r.succ) (i + j) = Y (i + r.succ) (i + j) := fun r => by
    rw [Fin.val_succ]
    rcases Nat.lt_or_ge (i + j) (i + (r + 1)) with hr | hr
    · rw [hX _ _ hr, hY _ _ hr]
    · have := ihj (j - (r + 1)) (by omega) (i + (r + 1)) (by omega)
      rwa [show i + (r + 1) + (j - (r + 1)) = i + j by omega] at this
  have hu : IsUnit (qdet q fun a b : Fin m =>
      Y (i + (Fin.succAbove 0 a : Fin (m + 1))) (i + j + b.succ)) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [qdet_of_triangular (.inl fun r => r.elim0), List.ofFn_zero, List.prod_nil]
      exact isUnit_one
    · convert (h (i + 1) j m (by omega) hm (by omega)).1 using 5 with a b b
      · rw [Fin.succAbove_zero, Fin.val_succ]
        omega
      · rw [Fin.val_succ]
        omega
  have he := (h i j (m + 1) hi hk hkn).2
  rw [qdet_succ_column_zero, qdet_succ_column_zero, Fin.sum_univ_succ, Fin.sum_univ_succ] at he
  simp only [hcol, hrow, Fin.val_zero, pow_zero, one_smul, add_zero, add_left_inj] at he
  exact hu.mul_right_cancel he

/-- The values on the arcs of a triangle are determined by those on the quantum torus frame, by the
arcs that vanish and by the turn at a side: `X a s t` stands for the arc at the corner `a` and
`Y a s t` for the reverse arc from the state `t` to the state `s`. -/
theorem eq_of_frame (hn : 2 ≤ n) {u : Fin n → Rˣ} {X Y X' Y' : Fin 3 → ℕ → ℕ → B}
    (hX : ∀ a, X a 0 (n - 1) = X' a 0 (n - 1)) (hY : ∀ a s t, s < t → Y a s t = 0)
    (hY' : ∀ a s t, s < t → Y' a s t = 0)
    (hframe : ∀ (a : Fin 3) (i j k : ℕ), i + j + k = n → i < n → j < n → k < n →
      IsUnit (qdet q (fun r c : Fin j => X' (a + 2) (i + k + r) (i + k + c)) *
        qdet q fun r c : Fin k => Y' a (i + j + c) (i + r)) ∧
      qdet q (fun r c : Fin j => X (a + 2) (i + k + r) (i + k + c)) *
          qdet q (fun r c : Fin k => Y a (i + j + c) (i + r)) =
        qdet q (fun r c : Fin j => X' (a + 2) (i + k + r) (i + k + c)) *
          qdet q fun r c : Fin k => Y' a (i + j + c) (i + r))
    (hturn : ∀ a, ∀ s t : Fin n,
      X a s t = ∑ r : Fin n, (u r : R) • (Y (a + 1) r s * Y (a + 2) t r.rev))
    (hturn' : ∀ a, ∀ s t : Fin n,
      X' a s t = ∑ r : Fin n, (u r : R) • (Y' (a + 1) r s * Y' (a + 2) t r.rev))
    (a : Fin 3) (s t : Fin n) : X a s t = X' a s t ∧ Y a s t = Y' a s t := by
  have h0 : ∀ Z : Fin 0 → Fin 0 → B, qdet q Z = 1 := fun Z => by
    rw [qdet_of_triangular (.inl fun r => r.elim0), List.ofFn_zero, List.prod_nil]
  -- the minors of the reverse arcs
  have hm : ∀ (a : Fin 3) (i j k : ℕ), i + j + k = n → 0 < k → k < n →
      IsUnit (qdet q fun r c : Fin k => Y' a (i + j + c) (i + r)) ∧
        qdet q (fun r c : Fin k => Y a (i + j + c) (i + r)) =
          qdet q fun r c : Fin k => Y' a (i + j + c) (i + r) := fun a i j k h hk hkn => by
    obtain ⟨h1, h2⟩ := hframe a i j k h (by omega) (by omega) hkn
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [h0, one_mul] at h1
      rw [h0, h0, one_mul, one_mul] at h2
      exact ⟨h1, h2⟩
    · obtain ⟨h3, h4⟩ := hframe a (i + k) j 0 (by omega) (by omega) (by omega) (by omega)
      simp only [h0, mul_one, add_zero] at h3 h4
      obtain ⟨x, hx⟩ := h3
      rw [h4] at h2
      rw [← hx] at h1 h2
      exact ⟨(Units.isUnit_units_mul x _).1 h1, (Units.mul_right_inj x).1 h2⟩
  -- the reverse arcs whose head has not the lowest state
  have hpos : ∀ a s t, 0 < s → s < n → Y a s t = Y' a s t := fun a s t hs hsn => by
    have := eq_of_minors (X := fun i j => Y a j i) (Y := fun i j => Y' a j i)
      (fun i j => hY a j i) (fun i j => hY' a j i) (hm a) (n - s) (by omega) (by omega) t
    rwa [Nat.sub_sub_self hsn.le] at this
  have hYY : ∀ a s t, s < n → Y a s t = Y' a s t := fun a s t hs => by
    rcases Nat.eq_zero_or_pos s with rfl | h
    swap
    · exact hpos a s t h hs
    rcases Nat.eq_zero_or_pos t with rfl | ht
    swap
    · rw [hY a _ _ ht, hY' a _ _ ht]
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, (sub_add_cancel a 1).symm⟩
    have h := hX b
    have hl : n - 1 < n := by omega
    have e := (hturn b ⟨0, hs⟩ ⟨n - 1, hl⟩).symm.trans (h.trans (hturn' b ⟨0, hs⟩ ⟨n - 1, hl⟩))
    have hr : ∀ r : Fin n, Y (b + 2) (n - 1) r = Y' (b + 2) (n - 1) r := fun r =>
      hpos _ _ _ (by omega) hl
    rw [← add_sum_erase _ _ (mem_univ ⟨0, hs⟩), ← add_sum_erase _ _ (mem_univ ⟨0, hs⟩),
      sum_congr rfl fun r hr' => by
        rw [hr, hpos (b + 1) r _ (Nat.pos_of_ne_zero fun h => (mem_erase.1 hr').1 (Fin.ext h)) r.2],
      add_left_inj, hr] at e
    have hu := (hm (b + 2) (n - 1) 0 1 (by omega) one_pos (by omega)).1
    rw [qdet_of_triangular (.inl fun i j h => absurd h (by omega)), List.ofFn_succ, List.ofFn_zero,
      List.prod_singleton] at hu
    simp only [Fin.val_rev, zero_add, add_zero, Fin.val_zero] at e hu
    exact hu.mul_right_cancel (smul_left_cancel (u ⟨0, hs⟩) e)
  refine ⟨?_, hYY a s t s.2⟩
  rw [hturn, hturn']
  exact sum_congr rfl fun r _ => by rw [hYY _ _ _ r.2, hYY _ _ _ t.2]

end QuantumGroup
