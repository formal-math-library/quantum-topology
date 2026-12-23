/-
The restrictions on the parameters from the first column of the labels.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Residues

/-!
# The parameters from the length of the first column

Suppose that the simple objects `[1 ^ n]`, `n < N`, have as neighbours the simple objects of the
diagrams one box away, with nonzero weights, and that the generating functions around them are
those of the recursion. Then the quantum integers `[j]`, `j ≤ N`, do not vanish, and the
length `N` of the column determines `r` and the loop value: the relation of an orthogonal group
if `[1 ^ N]` has one neighbour, that of a symplectic group if it has two. This replaces the
idempotents of Tuba and Wenzl in their Lemmas 8.3 and 8.4 by residues, and covers `q = ±1`.

* `TubaWenzl.Column`: the weights and eigenvalues along the column.
* `TubaWenzl.Column.qz_ne_zero`: the quantum integers do not vanish.
* `TubaWenzl.Column.orthogonal_bound`, `TubaWenzl.Column.symplectic_bound`: the parameters.
-/

namespace TubaWenzl

open Param

variable {k : Type*} [Field k] [CharZero k] {P : Param k}

/-- The data along the first column up to `[1 ^ N]`: the weight `out n` of the step from
`[1 ^ n]` to `[1 ^ (n + 1)]`, whose step back has the weight `(out n)⁻¹`, and the weight and
eigenvalue of the step to `[2, 1 ^ (n - 1)]`. -/
structure Column (P : Param k) (N : ℕ) where
  /-- The weight of the step down the column. -/
  out : ℕ → k
  /-- The weight of the step to the side. -/
  side : ℕ → k
  /-- The eigenvalue of the step to the side. -/
  val : ℕ → k
  two_le : 2 ≤ N
  out_zero : out 0 = P.d
  val_one : val 1 = P.q
  out_ne : ∀ n < N, out n ≠ 0
  side_ne : ∀ n, 1 ≤ n → n < N → side n ≠ 0
  /-- Two ascending steps in succession have different eigenvalues. -/
  step : ∀ n, n + 1 ≤ N → side (n + 1) ≠ 0 → val (n + 1) ≠ P.up n
  gen : ∀ n, 1 ≤ n → n ≤ N → P.IsTriple n (out (n - 1))⁻¹ (out n) (side n) (val n)

/-- The quantum integer `[2]` vanishes only if `q ^ 2 = -1`. -/
theorem Param.qz_two_ne_zero_of_sq_ne {k : Type*} [Field k] (P : Param k)
    (hq : (P.q : k) ^ 2 ≠ -1) : P.qz 2 ≠ 0 := by
  rw [P.qz_two]
  intro h
  refine hq ?_
  have := P.q.ne_zero
  field_simp at h
  linear_combination h

namespace Column

variable {N : ℕ} (C : Column P N) (h2 : P.qz 2 ≠ 0) (h1 : P.shifted 1 ≠ 0)

omit [CharZero k] in
/-- If the quantum integer `[n + 1]` is non-zero, the step to the side and the step up have
different eigenvalues. -/
theorem side_sub_ne {n : ℕ} (h : P.qz (n + 1) ≠ 0) : (P.q : k) - P.up n ≠ 0 := by
  rw [← neg_sub, up_sub_side, neg_neg]
  exact mul_ne_zero (div_ne_zero P.q.ne_zero (zpow_ne_zero _ P.q.ne_zero)) h

omit [CharZero k] in
/-- If the shifted quantum number is non-zero, the step to the side and the step down have
different eigenvalues. -/
theorem side_sub_down_ne {n : ℕ} (h : P.shifted (2 - n) ≠ 0) : (P.q : k) - P.down n ≠ 0 := by
  rw [side_sub_down]
  exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ P.q.ne_zero) (inv_ne_zero P.r.ne_zero)) h

include h2 h1 in
/-- Where the step to the side has the eigenvalue `q` at `[1]`, the residue there does not
vanish. -/
theorem shifted_two_add_one_ne_of_isTriple {a b c : k} (g : P.IsTriple 1 a b c P.q) (hc : c ≠ 0) :
    P.shifted 2 + 1 ≠ 0 ∧ P.shifted 0 ≠ 0 := by
  have e := g.eq_colPoly (P.q : k)
  rw [sub_self, mul_zero, mul_zero, zero_add, zero_add, colPoly_side] at e
  have hu : (P.q : k) - P.up 1 ≠ 0 := side_sub_ne (by simpa [one_add_one_eq_two] using h2)
  have hd : (P.q : k) - P.down 1 ≠ 0 := side_sub_down_ne (by norm_num; exact h1)
  have hne := mul_ne_zero (mul_ne_zero hc hd) hu
  rw [e] at hne
  simp only [ne_eq, mul_eq_zero, not_or] at hne
  refine ⟨hne.1.1.2, ?_⟩
  simpa using hne.2

include C h2 h1 in
/-- At `[1]` the residue at `q` does not vanish. -/
theorem shifted_two_add_one_ne : P.shifted 2 + 1 ≠ 0 ∧ P.shifted 0 ≠ 0 := by
  have g := C.gen 1 le_rfl (one_le_two.trans C.two_le)
  rw [C.val_one] at g
  exact shifted_two_add_one_ne_of_isTriple h2 h1 g (C.side_ne 1 le_rfl C.two_le)

omit [CharZero k] in
/-- The signs of a vanishing `[y + (1 - n)]`. -/
theorem shifted_eq_of_eq_zero {n : ℕ} (h : P.shifted (1 - n) = 0) :
    ∃ s : k, (s = 1 ∨ s = -1) ∧ (P.r : k) = s * (P.q : k) ^ ((n : ℤ) - 1) ∧
      ∀ j, P.shifted j = s * P.qz (j + n - 1) := by
  obtain ⟨s, hs, hr, hE⟩ := P.exists_sign_of_shifted_eq_zero h
  refine ⟨s, hs, ?_, fun j => ?_⟩
  · rw [hr, neg_sub]
  · rw [hE]
    congr 2
    ring

/-- **The quantum integers at a vertex of a column** with another vertex after it. -/
theorem ne_zero_of_isTriple {n : ℕ} {a b c v a' b' c' v' : k} (hE2 : P.shifted 2 + 1 ≠ 0)
    (hqn : P.qz n ≠ 0) (g : P.IsTriple n a b c v) (g' : P.IsTriple (n + 1) a' b' c' v')
    (ha : a' ≠ 0) (hstep : c' ≠ 0 → v' ≠ P.up n) :
    P.qz (n + 1) ≠ 0 ∧ P.shifted (1 - n) ≠ 0 := by
  have key : P.shifted (1 - n) = 0 → P.qz (n + 1) = 0 := by
    intro h
    obtain ⟨s, hs, -, hE⟩ := shifted_eq_of_eq_zero h
    have hT : (P.q : k) = P.down (n + 1) := by
      rw [← sub_eq_zero, side_sub_down,
        show (2 : ℤ) - ((n + 1 : ℕ) : ℤ) = 1 - n by push_cast; ring, h, mul_zero]
    have e := g'.colPoly_side_eq_zero_of_eq_down hT
    rw [colPoly_side] at e
    have hneg : P.shifted (1 - ((n + 1 : ℕ) : ℤ)) ≠ 0 := by
      rw [hE, show 1 - ((n + 1 : ℕ) : ℤ) + n - 1 = -1 by push_cast; ring, qz_neg, qz_one]
      rcases hs with rfl | rfl <;> norm_num
    rw [show 1 - ((n + 1 : ℕ) : ℤ) = -(n : ℤ) by push_cast; ring] at e hneg
    simpa [mul_eq_zero, hneg, hE2, P.q.ne_zero, P.r.ne_zero] using e
  suffices hq1 : P.qz (n + 1) ≠ 0 from ⟨hq1, fun h => hq1 (key h)⟩
  intro hz
  have hT : (P.q : k) = P.up n := by
    rw [eq_comm, ← sub_eq_zero, up_sub_side, hz, mul_zero, neg_zero]
  have e0 := g.colPoly_side_eq_zero_of_eq_up hT
  rw [colPoly_side] at e0
  have h0 : P.shifted (1 - n) = 0 := by
    simpa [mul_eq_zero, hqn, hE2, P.q.ne_zero, P.r.ne_zero] using e0
  obtain ⟨s, hs, hr, hE⟩ := shifted_eq_of_eq_zero h0
  have hd : P.down (n + 1) = P.q := by
    rw [eq_comm, ← sub_eq_zero, side_sub_down,
      show (2 : ℤ) - ((n + 1 : ℕ) : ℤ) = 1 - n by push_cast; ring, h0, mul_zero]
  have hy : P.up (n + 1) - P.q = -(P.q : k) := by
    rw [up_sub_side, show ((n + 1 : ℕ) : ℤ) + 1 = 1 + (n + 1) by push_cast; ring,
      P.qz_add_of_qz_eq_zero hz, qz_one, mul_one, Nat.cast_succ,
      div_mul_cancel₀ _ (zpow_ne_zero _ P.q.ne_zero)]
  obtain ⟨b, hb⟩ : ∃ b, P.IsTriple (n + 1) a' b 0 P.q := by
    rcases eq_or_ne c' 0 with hc | hc
    · rw [hc] at g'
      exact ⟨_, g'.change_val rfl _⟩
    · have hne : v' ≠ P.q := by rw [hT]; exact hstep hc
      refine ⟨_, g'.merge_up ?_⟩
      rcases g'.val_mem hc with h' | h' | h'
      · exact absurd (h'.trans hd) hne
      · exact h'
      · exact absurd h' hne
  have hsum := hb.sum_eq
  have e := hb.eq_colPoly (P.up (n + 1))
  rw [sub_self, mul_zero, zero_mul, zero_add, mul_zero, add_zero, hd] at e
  simp only [hy] at e
  have hp : P.colPoly (n + 1) (P.up (n + 1)) = P.d * (P.q : k) ^ 2 := by
    have hper : P.shifted (-2 * ((n + 1 : ℕ) : ℤ)) = P.d - 1 := by
      rw [← P.shifted_add_two_mul hz,
        show -2 * ((n + 1 : ℕ) : ℤ) + 2 * ((n : ℤ) + 1) = 0 by push_cast; ring, shifted_zero]
    have hz2 := P.zpow_mul_zpow_of_qz_eq_zero hz
    have hq := P.q.ne_zero
    rw [colPoly_up, hper, hE,
      show 1 - ((n + 1 : ℕ) : ℤ) + n - 1 = -1 by push_cast; ring, qz_neg, qz_one, Nat.cast_succ,
      hr, zpow_add₀ hq, zpow_sub₀ hq, zpow_one]
    rw [zpow_add₀ hq, zpow_one] at hz2
    have hn0 := zpow_ne_zero (n : ℤ) hq
    rcases hs with rfl | rfl <;>
      · field_simp
        linear_combination (-P.d) * hz2
  rw [hp] at e
  refine ha ?_
  rw [← mul_right_inj' (pow_ne_zero 2 P.q.ne_zero)]
  linear_combination (P.q : k) ^ 2 * hsum - e

include C h2 h1 in
/-- **The quantum integers and the shifted ones below the length of the column.** -/
theorem ne_zero_below {n : ℕ} (hn : 1 ≤ n) (hN : n < N) :
    P.qz (n + 1) ≠ 0 ∧ P.shifted (1 - n) ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hqn : P.qz n ≠ 0 := by
    rcases eq_or_lt_of_le hn with rfl | hlt
    · simp
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simpa using (ih m (by omega) (by omega) (by omega)).1
  exact ne_zero_of_isTriple (C.shifted_two_add_one_ne h2 h1).1 hqn (C.gen n hn hN.le)
    (C.gen (n + 1) (by omega) hN) (inv_ne_zero (C.out_ne n hN)) fun hc => C.step n hN hc

include C h2 h1 in
/-- No quantum integer up to the length of the column vanishes. -/
theorem qz_ne_zero {j : ℕ} (hj : 1 ≤ j) (hN : j ≤ N) : P.qz j ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · simpa using (C.ne_zero_below h2 h1 hm hN).1

include C h2 h1 in
/-- At the end of an orthogonal column `[y + (1 - N)]` vanishes. -/
theorem shifted_eq_zero_of_orthogonal (hs : C.side N = 0) : P.shifted (1 - N) = 0 := by
  obtain ⟨hE2, -⟩ := C.shifted_two_add_one_ne h2 h1
  have hN := C.two_le
  have g := (C.gen N (by omega) le_rfl).change_val hs P.q
  have e := g.eq_colPoly (P.q : k)
  have hq := C.qz_ne_zero h2 h1 (j := N) (by omega) le_rfl
  rw [hs, sub_self, mul_zero, mul_zero, zero_mul, zero_mul, add_zero, zero_add,
    colPoly_side] at e
  simpa [mul_eq_zero, hq, hE2, P.q.ne_zero, P.r.ne_zero] using e.symm

include C h2 h1 in
/-- **An orthogonal column determines the parameters of an orthogonal group.** -/
theorem orthogonal_bound (hs : C.side N = 0) :
    ∃ s : k, (s = 1 ∨ s = -1 ∧ Odd N) ∧ (P.r : k) = s * (P.q : k) ^ ((N : ℤ) - 1) ∧
      P.d = 1 + s * P.qz ((N : ℤ) - 1) := by
  obtain ⟨s, hsgn, hr, hE⟩ := shifted_eq_of_eq_zero (C.shifted_eq_zero_of_orthogonal h2 h1 hs)
  have hd : P.d = 1 + s * P.qz ((N : ℤ) - 1) := by
    have := hE 0
    rw [shifted_zero, zero_add] at this
    linear_combination this
  refine ⟨s, ?_, hr, hd⟩
  rcases hsgn with rfl | rfl
  · exact Or.inl rfl
  · rcases N.even_or_odd with he | ho
    · exfalso
      obtain ⟨m, hm⟩ := he
      have hm1 : 1 ≤ m := by have := C.two_le; omega
      rcases eq_or_lt_of_le hm1 with rfl | hm2
      · refine P.d_ne ?_
        rw [hd, show ((N : ℤ) - 1) = 1 by omega, qz_one]
        ring
      · have hy : P.up m = P.down m := by
          rw [← sub_eq_zero, up_sub_down, hE,
            show 1 - 2 * (m : ℤ) + N - 1 = 0 by omega, qz_zero, mul_zero, mul_zero]
        have e := (C.gen m (by omega) (by omega)).colPoly_up_eq_zero_of_eq_down hy
        rw [colPoly_up, hE, hE, show -2 * (m : ℤ) + N - 1 = -1 by omega,
          show 1 - (m : ℤ) + N - 1 = m by omega, qz_neg, qz_one] at e
        have hne := C.qz_ne_zero h2 h1 (j := m) (by omega) (by omega)
        norm_num [mul_eq_zero, hne, P.q.ne_zero, P.r.ne_zero] at e
    · exact Or.inr ⟨rfl, ho⟩

include C h2 h1 in
/-- Before the end of the column the residue of the step down the column is read off at it. -/
theorem out_mul_eq {m : ℕ} (hm : 1 ≤ m) (hN : m < N) :
    C.out m * (P.up m - P.down m) * (P.up m - P.q) = P.colPoly m (P.up m) := by
  obtain ⟨hE2, -⟩ := C.shifted_two_add_one_ne h2 h1
  obtain ⟨-, hE⟩ := C.ne_zero_below h2 h1 hm hN
  have hqm := C.qz_ne_zero h2 h1 hm hN.le
  have g := C.gen m hm hN.le
  have hv : C.val m = P.q := g.val_eq (by
    rw [colPoly_side]
    simp [mul_eq_zero, hE, hE2, hqm, P.q.ne_zero, P.r.ne_zero])
  rw [hv] at g
  rw [← g.eq_colPoly (P.up m)]
  ring

include C h2 h1 in
/-- A column of symplectic type does not have `[y + (1 - N)] = 0`. -/
theorem shifted_ne_of_symplectic (ho : C.out N = 0) (hs : C.side N ≠ 0) :
    P.shifted (1 - N) ≠ 0 := by
  intro h0
  obtain ⟨s, hsgn, hr, hE⟩ := shifted_eq_of_eq_zero h0
  have hN := C.two_le
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hd : P.d = 1 + s * P.qz m := by
    have := hE 0
    rw [shifted_zero, zero_add, Nat.cast_succ, add_sub_cancel_right] at this
    linear_combination this
  suffices hb : C.out m * P.d = 1 by
    have g := C.gen (m + 1) (by omega) le_rfl
    rw [Nat.add_sub_cancel, ho, (eq_inv_of_mul_eq_one_left hb), inv_inv] at g
    have := g.sum_eq
    exact hs (by linear_combination this)
  have hq := P.q.ne_zero
  have hr0 := P.r.ne_zero
  rcases eq_or_lt_of_le (show 1 ≤ m by omega) with rfl | hm
  · have hs1 : s = 1 := hsgn.resolve_right fun h => P.d_ne (by rw [hd, h]; simp)
    subst hs1
    have g := C.gen 1 le_rfl (by omega)
    rw [C.val_one, Nat.sub_self, C.out_zero] at g
    have hsum := g.sum_eq
    have e := g.eq_colPoly (P.q : k)
    have hc := P.qz_cassini 2
    norm_num at hE hd hc
    rw [colPoly_side, side_sub_down,
      show (P.q : k) - P.up 1 = P.q / (P.q : k) ^ ((1 : ℕ) : ℤ) * P.qz (((1 : ℕ) : ℤ) + 1) by
        rw [← neg_sub, up_sub_side, neg_neg]] at e
    norm_num [hE, hd] at e
    field_simp at e
    rw [show P.qz 3 = P.qz 2 ^ 2 - 1 by linear_combination -hc] at e
    have hside : C.side 1 = 1 := by
      apply mul_right_cancel₀ (pow_ne_zero 2 h2)
      linear_combination e
    rw [hside, hd] at hsum
    norm_num at hsum
    rw [hd]
    linear_combination 2 * hsum
  · have e := C.out_mul_eq h2 h1 (m := m) (by omega) (by omega)
    have hz := zpow_ne_zero (m : ℤ) hq
    have hc := P.qz_cassini (m : ℤ)
    have hne : P.qz ((m : ℤ) - 1) * P.qz ((m : ℤ) + 1) ≠ 0 := by
      refine mul_ne_zero ?_ ?_
      · have := C.qz_ne_zero h2 h1 (j := m - 1) (by omega) (by omega)
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
      · simpa using C.qz_ne_zero h2 h1 (j := m + 1) (by omega) le_rfl
    rw [colPoly_up, up_sub_down, up_sub_side, hE, hE, hE, Nat.cast_succ,
      show 1 - 2 * (m : ℤ) + ((m : ℤ) + 1) - 1 = -((m : ℤ) - 1) by ring,
      show -2 * (m : ℤ) + ((m : ℤ) + 1) - 1 = -(m : ℤ) by ring,
      show 1 - (m : ℤ) + ((m : ℤ) + 1) - 1 = 1 by ring, qz_neg, qz_neg, qz_one] at e
    apply mul_right_cancel₀ hne
    rcases hsgn with rfl | rfl <;>
      · rw [hd]
        field_simp at e
        grobner

include C h2 h1 in
/-- **A symplectic column determines the parameters of a symplectic group.** -/
theorem symplectic_bound (ho : C.out N = 0) (hs : C.side N ≠ 0) :
    (P.r : k) = -(P.q : k) ^ (2 * (N : ℤ) + 1) ∧ P.d = 1 - P.qz (2 * (N : ℤ) + 1) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 2 * N + 1 → P.qz j ≠ 0 := by
  obtain ⟨hE2, -⟩ := C.shifted_two_add_one_ne h2 h1
  have hE := C.shifted_ne_of_symplectic h2 h1 ho hs
  have hN := C.two_le
  have hqN := C.qz_ne_zero h2 h1 (j := N) (by omega) le_rfl
  have hP : P.colPoly N P.q ≠ 0 := by
    rw [colPoly_side]
    simp [mul_eq_zero, hE, hE2, hqN, P.q.ne_zero, P.r.ne_zero]
  have g := C.gen N (by omega) le_rfl
  have hqN1 : P.qz (N + 1) ≠ 0 := fun hz => hP (g.colPoly_side_eq_zero_of_eq_up (by
    rw [eq_comm, ← sub_eq_zero, up_sub_side, hz, mul_zero, neg_zero]))
  rw [g.val_eq hP, ho] at g
  have eY := g.eq_colPoly (P.up N)
  rw [sub_self, colPoly_up] at eY
  have hm1 : P.shifted (-2 * N) = -1 := by
    simp only [mul_zero, zero_mul, add_zero, eq_comm (a := (0 : k)), neg_eq_zero, mul_eq_zero,
      inv_eq_zero, P.r.ne_zero, zpow_ne_zero _ P.q.ne_zero, hE, or_false, false_or] at eY
    exact eq_neg_of_add_eq_zero_left eY
  have hcas := P.shifted_cassini (-2 * N)
  rw [hm1, neg_one_sq, sub_self, eq_comm, mul_eq_zero] at hcas
  rcases hcas with h | h
  · obtain ⟨s, -, hr, hE'⟩ := P.exists_sign_of_shifted_eq_zero h
    have hs1 : s = -1 := by
      have := hE' (-2 * (N : ℤ))
      rw [hm1, sub_sub_cancel, qz_one, mul_one] at this
      exact this.symm
    subst hs1
    refine ⟨?_, ?_, fun j hj hjN hz => ?_⟩
    · rw [hr, neg_one_mul, show -(-2 * (N : ℤ) - 1) = 2 * (N : ℤ) + 1 by ring]
    · have := hE' 0
      rw [shifted_zero, show (0 : ℤ) - (-2 * N - 1) = 2 * (N : ℤ) + 1 by ring] at this
      linear_combination this
    · rcases le_or_gt j (N + 1) with h' | h'
      · rcases Nat.lt_or_eq_of_le h' with h'' | rfl
        · exact C.qz_ne_zero h2 h1 hj (by omega) hz
        · exact hqN1 (by simpa using hz)
      · have hi : ((2 * N + 2 - j : ℕ) : ℤ) = 2 * (N : ℤ) + 2 - j := by omega
        have key : P.shifted (1 - ((2 * N + 2 - j : ℕ) : ℤ)) = 0 := by
          rw [hE', hi, show 1 - (2 * (N : ℤ) + 2 - j) - (-2 * N - 1) = j by ring, hz, mul_zero]
        rcases Nat.lt_or_eq_of_le (show 2 * N + 2 - j ≤ N by omega) with h'' | h''
        · exact (C.ne_zero_below h2 h1 (by omega) h'').2 key
        · exact hE (by rw [h''] at key; exact key)
  · exfalso
    obtain ⟨s, -, -, hE'⟩ := P.exists_sign_of_shifted_eq_zero h
    have hs1 : s = 1 := by
      have := hE' (-2 * (N : ℤ))
      rw [hm1, show -2 * (N : ℤ) - (-2 * N + 1) = -1 by ring, qz_neg, qz_one] at this
      linear_combination this
    subst hs1
    have hd : P.d = 1 + P.qz (2 * N - 1) := by
      have := hE' 0
      rw [shifted_zero, show (0 : ℤ) - (-2 * N + 1) = 2 * (N : ℤ) - 1 by ring] at this
      linear_combination this
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    have eb := C.out_mul_eq h2 h1 (m := m) (by omega) (by omega)
    have eT := g.eq_colPoly (P.q : k)
    have hsum := g.sum_eq
    have hb := C.out_ne m (by omega)
    have hK := P.double_length_identity ((m + 1 : ℕ) : ℤ)
    have hq := P.q.ne_zero
    have hr0 := P.r.ne_zero
    have hz := zpow_ne_zero (m : ℤ) hq
    have hz1 := zpow_ne_zero (((m + 1 : ℕ)) : ℤ) hq
    rw [sub_self, mul_zero, mul_zero, zero_add, zero_add, colPoly_side, side_sub_down,
      show (P.q : k) - P.up (m + 1) =
        P.q / (P.q : k) ^ ((m + 1 : ℕ) : ℤ) * P.qz (((m + 1 : ℕ) : ℤ) + 1) by
          rw [← neg_sub, up_sub_side, neg_neg], hE', hE', hE',
      show (2 : ℤ) - ((m + 1 : ℕ) : ℤ) - (-2 * ((m + 1 : ℕ) : ℤ) + 1) =
        ((m + 1 : ℕ) : ℤ) + 1 by ring,
      show (2 : ℤ) - (-2 * ((m + 1 : ℕ) : ℤ) + 1) = 2 * ((m + 1 : ℕ) : ℤ) + 1 by ring,
      show 1 - ((m + 1 : ℕ) : ℤ) - (-2 * ((m + 1 : ℕ) : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by ring]
      at eT
    rw [colPoly_up, up_sub_down, up_sub_side, hE', hE', hE',
      show 1 - 2 * (m : ℤ) - (-2 * ((m + 1 : ℕ) : ℤ) + 1) = 2 by push_cast; ring,
      show -2 * (m : ℤ) - (-2 * ((m + 1 : ℕ) : ℤ) + 1) = 1 by push_cast; ring,
      show 1 - (m : ℤ) - (-2 * ((m + 1 : ℕ) : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) + 1 by push_cast; ring,
      show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring, qz_one] at eb
    rw [Nat.add_sub_cancel, add_zero, hd] at hsum
    generalize ((m + 1 : ℕ) : ℤ) = M at *
    generalize hA : P.qz (M + 1) = A at *
    generalize hB : P.qz M = B at *
    have hs' : C.side (m + 1) * A ^ 2 = (P.qz (2 * M + 1) + 1) * B ^ 2 := by
      field_simp at eT
      linear_combination eT
    have hb' : C.out m * P.qz 2 * B = 2 * A := by
      field_simp at eb
      linear_combination -eb
    have hne : P.qz 2 * B * A ≠ 0 := mul_ne_zero (mul_ne_zero h2 hqN) hqN1
    have h4 : (C.out m)⁻¹ * A ^ 2 = P.qz 2 * B * A := by
      linear_combination A ^ 2 * hsum + hK - hs'
    field_simp at h4
    exact absurd (show A = 0 by linear_combination -(h4 + hb')) hqN1

end Column

end TubaWenzl
