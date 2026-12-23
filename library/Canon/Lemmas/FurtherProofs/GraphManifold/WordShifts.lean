/-
Shifts from one column of a line to another.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.WordGraphs
import Canon.Lemmas.FurtherProofs.GraphManifold.WordRays
import Mathlib.Data.Fin.VecNotation

/-!
# Shifts

The steps of a line that lead to another column of squares cross this column in some height.  The
differences of the columns and heights of two such steps, in their order, are the shifts of the
line.  They tell over which graphs the line passes, and a shift over several columns can be cut at
the columns in between.

## Main definitions

* `Words.column`, `Words.shifts`: the columns and the shifts.
* `Words.IsWide`: lines that change the column again and again.

## Main results

* `Words.IsGraph.passes_iff_shifts`: passages over a graph.
* `Words.shifts_split_of_pos`: shifts are cut.
* `Words.exists_finset_shifts`: the shifts of a periodic line.
* `Words.exists_pair_of_max`: the shifts that go furthest to the right.
* `Words.isTurning_of_shifts`: lines that stay at one corner.
-/

namespace FurtherProofs.GraphManifold.Words

/-- The column at the step `n`, if this leads to another column of squares. -/
def column (a : ℤ → ZMod 4) (n : ℤ) : ℤ :=
  max (lineX a n) (lineX a (n + 1))

/-- The shifts from one column of a line to a later one. -/
def shifts (a : ℤ → ZMod 4) : Set (ℤ × ℤ) :=
  {v | ∃ n n', n < n' ∧ IsLevel (a n) ∧ IsLevel (a n') ∧
    v = (column a n' - column a n, lineY a n' - lineY a n)}

/-- Passages over a graph in terms of shifts. -/
theorem IsGraph.passes_iff_shifts {c : ℤ → ℤ} {b : ℤ → ZMod 4} {u v : ℤ → ℤ} (h : IsGraph c b u v)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {a : ℤ → ZMod 4} (hr : IsReducedLine a)
    (hl : ∀ n, (∃ d : ℕ, IsLevel (a (n + d))) ∧ ∃ d : ℕ, IsLevel (a (n - d))) :
    Passes σ a b ↔ ∃ l j, (l, j) ∈ shifts a ∧ ∃ s, σ * (c (s + l) - c s) + 2 ≤ σ * j := by
  rw [h.passes_iff hσ (isWalk_line a) hr hl]
  constructor
  · rintro ⟨n, n', hn, h1, h2, s, h3⟩
    exact ⟨_, _, ⟨n, n', hn, h1, h2, rfl⟩, s, h3⟩
  · rintro ⟨l, j, ⟨n, n', hn, h1, h2, h4⟩, s, h3⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
    exact ⟨n, n', hn, h1, h2, s, h3⟩

/-- A property that starts to hold does so at some step. -/
theorem exists_step {P : ℤ → Prop} {n n' : ℤ} (hn : n ≤ n') (h : ¬ P n) (h' : P n') :
    ∃ m, n ≤ m ∧ m < n' ∧ ¬ P m ∧ P (m + 1) := by
  obtain ⟨d, rfl⟩ := Int.le.dest hn
  induction d with
  | zero => simp at h'; exact absurd h' h
  | succ d ih =>
    by_cases hd : P (n + d)
    · obtain ⟨m, h1, h2, h3⟩ := ih (by omega) hd
      exact ⟨m, h1, by push_cast; omega, h3⟩
    · exact ⟨n + d, by omega, by push_cast; omega, hd, by rwa [add_assoc, ← Nat.cast_succ]⟩

/-- A shift to the right is cut at a column in between. -/
theorem shifts_split_of_pos {a : ℤ → ZMod 4} {l j L : ℤ} (h : (l, j) ∈ shifts a) (hL : 0 < L)
    (hl : L < l) : ∃ j', (L, j') ∈ shifts a ∧ (l - L, j - j') ∈ shifts a := by
  obtain ⟨n, n', hn, h1, h2, h3⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
  have ha := isWalk_line a
  have e1 : lineX a (n + 1) ≤ column a n := le_max_right _ _
  have e2 : column a n' - 1 ≤ lineX a n' := by
    rcases h2 with h2 | h2
    · have := (ha.of_one h2).1
      unfold column; omega
    · have := (ha.of_three h2).1
      unfold column; omega
  obtain ⟨m, h4, h5, h6, h7⟩ := exists_step (P := fun m => column a n + L ≤ lineX a m)
    (n := n + 1) (n' := n') hn (by omega) (by omega)
  have h8 : a m = 3 ∧ column a m = column a n + L := by
    have e3 := ha.x_succ m
    unfold column
    rcases direction_cases (a m) with e | e | e | e
    · have := (ha.of_zero e).1; omega
    · have := (ha.of_one e).1; omega
    · have := (ha.of_two e).1; omega
    · have := (ha.of_three e).1
      exact ⟨e, by unfold column at *; omega⟩
  refine ⟨lineY a m - lineY a n, ⟨n, m, by omega, h1, Or.inr h8.1, ?_⟩,
    ⟨m, n', h5, Or.inr h8.1, h2, ?_⟩⟩
  · rw [h8.2, add_sub_cancel_left]
  · rw [h8.2]; congr 1 <;> ring

/-- The values of the sums from zero on of a function of the other sign. -/
theorem primitive_neg (f : ℤ → ℤ) (n : ℤ) : primitive (fun i => -f i) n = -primitive f n := by
  rcases n with n | n <;> simp [primitive]

/-- The columns of the line reflected in a vertical line. -/
theorem column_neg {a : ℤ → ZMod 4} {n : ℤ} (h : IsLevel (a n)) :
    column (-a) n = 1 - column a n := by
  have e : ∀ n, lineX (-a) n = -lineX a n := fun n => by
    have key : ∀ d : ZMod 4, stepX (-d) = -stepX d := by decide
    simp only [lineX, Pi.neg_apply, key, primitive_neg]
  unfold column
  rw [e, e]
  rcases h with h | h
  · have := ((isWalk_line a).of_one h).1
    omega
  · have := ((isWalk_line a).of_three h).1
    omega

/-- Steps to another column of the reflected line. -/
theorem isLevel_neg {d : ZMod 4} : IsLevel (-d) ↔ IsLevel d := by
  unfold IsLevel
  revert d; decide

/-- The shifts of the line reflected in a vertical line. -/
theorem mem_shifts_neg {a : ℤ → ZMod 4} {l j : ℤ} :
    (l, j) ∈ shifts (-a) ↔ (-l, j) ∈ shifts a := by
  have e : ∀ n, lineY (-a) n = lineY a n := fun n => by
    have key : ∀ d : ZMod 4, stepY (-d) = stepY d := by decide
    simp only [lineY, Pi.neg_apply, key]
  refine exists_congr fun n => exists_congr fun n' => and_congr_right fun _ => ?_
  rw [Pi.neg_apply, Pi.neg_apply, isLevel_neg, isLevel_neg]
  refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
  rw [column_neg h1, column_neg h2, e, e, Prod.mk.injEq, Prod.mk.injEq]
  refine and_congr_left fun _ => ?_
  omega

/-- A shift to the left is cut at a column in between. -/
theorem shifts_split_of_neg {a : ℤ → ZMod 4} {l j L : ℤ} (h : (l, j) ∈ shifts a) (hL : L < 0)
    (hl : l < L) : ∃ j', (L, j') ∈ shifts a ∧ (l - L, j - j') ∈ shifts a := by
  obtain ⟨j', h1, h2⟩ := shifts_split_of_pos (a := -a) (l := -l) (L := -L)
    (mem_shifts_neg.2 (by rwa [neg_neg])) (by omega) (by omega)
  rw [mem_shifts_neg] at h1 h2
  exact ⟨j', by rwa [neg_neg] at h1, by rwa [show -(-l - -L) = l - L by ring] at h2⟩

section periodic

variable {a : ℤ → ZMod 4} {N : ℤ} (ha : Function.Periodic a N)

include ha

/-- The columns move on by a period. -/
theorem column_add_mul_period (n b : ℤ) :
    column a (n + b * N) = column a n + b * lineX a N := by
  have h1 := primitive_add_mul_period ha stepX n b
  have h2 := primitive_add_mul_period ha stepX (n + 1) b
  unfold column lineX
  rw [add_right_comm, h1, h2]
  omega

/-- Shifts may be prolonged by periods. -/
theorem add_period_mem_shifts (hN : 0 < N) {l j : ℤ} (h : (l, j) ∈ shifts a) (b : ℕ) :
    (l + b * lineX a N, j + b * lineY a N) ∈ shifts a := by
  obtain ⟨n, n', hn, h1, h2, h3⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
  refine ⟨n, n' + b * N, ?_, h1, ?_, ?_⟩
  · have : 0 ≤ (b : ℤ) * N := by positivity
    omega
  · rwa [apply_add_mul_period ha]
  · rw [column_add_mul_period ha, lineY_add_mul_period ha]
    congr 1 <;> ring

/-- What remains of several periods after a shift is a shift. -/
theorem sub_mem_shifts (hN : 0 < N) {l j : ℤ} (h : (l, j) ∈ shifts a) :
    ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → (b * lineX a N - l, b * lineY a N - j) ∈ shifts a := by
  obtain ⟨n, n', hn, h1, h2, h3⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
  refine ⟨(n' - n + 1).toNat, fun b hb => ⟨n', n + b * N, ?_, h2, ?_, ?_⟩⟩
  · have h4 : (b : ℤ) ≤ b * N := le_mul_of_one_le_right (by positivity) (by omega)
    omega
  · rwa [apply_add_mul_period ha]
  · rw [column_add_mul_period ha, lineY_add_mul_period ha]
    congr 1 <;> ring

/-- Up to periods there are finitely many shifts. -/
theorem exists_finset_shifts (hN : 0 < N) : ∃ F : Finset (ℤ × ℤ), (∀ v ∈ F, v ∈ shifts a) ∧
    ∀ l j, (l, j) ∈ shifts a →
      ∃ v ∈ F, ∃ b : ℕ, l = v.1 + b * lineX a N ∧ j = v.2 + b * lineY a N := by
  classical
  lift N to ℕ using hN.le
  refine ⟨(((Finset.range N) ×ˢ (Finset.range N)).filter fun p =>
    IsLevel (a p.1) ∧ IsLevel (a (p.1 + (p.2 + 1 : ℕ)))).image fun p =>
      (column a (p.1 + (p.2 + 1 : ℕ)) - column a p.1, lineY a (p.1 + (p.2 + 1 : ℕ)) - lineY a p.1),
    fun v hv => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hp
    exact ⟨p.1, p.1 + (p.2 + 1 : ℕ), by omega, h1, h2, rfl⟩
  · rintro l j ⟨n, n', hn, h1, h2, h3⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
    have h4 := Int.emod_nonneg n hN.ne'
    have h5 := Int.emod_lt_of_pos n hN
    have h6 := Int.emod_nonneg (n' - n - 1) hN.ne'
    have h7 := Int.emod_lt_of_pos (n' - n - 1) hN
    have h8 := Int.mul_ediv_add_emod n N
    have h9 := Int.mul_ediv_add_emod (n' - n - 1) N
    have h10 : 0 ≤ (n' - n - 1) / (N : ℤ) := Int.ediv_nonneg (by omega) hN.le
    set p := n % N
    set p' := (n' - n - 1) % N
    set q := n / (N : ℤ)
    set q' := (n' - n - 1) / (N : ℤ)
    have e1 : n = p + q * N := by rw [mul_comm]; omega
    have e2 : n' = p + (p' + 1) + (q + q') * N := by rw [add_mul, mul_comm q, mul_comm q']; omega
    have e3 : ((p.toNat : ℕ) : ℤ) = p := Int.toNat_of_nonneg h4
    have e4 : ((p'.toNat + 1 : ℕ) : ℤ) = p' + 1 := by push_cast; rw [Int.toNat_of_nonneg h6]
    refine ⟨_, Finset.mem_image.2 ⟨(p.toNat, p'.toNat), Finset.mem_filter.2 ⟨?_, ?_, ?_⟩, rfl⟩,
      q'.toNat, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]; omega
    · rw [e3]
      rw [e1, apply_add_mul_period ha] at h1
      exact h1
    · rw [e3, e4]
      rw [e2, apply_add_mul_period ha] at h2
      exact h2
    · have h11 := column_add_mul_period ha p q
      have h12 := lineY_add_mul_period ha p q
      have h13 := column_add_mul_period ha (p + (p' + 1)) (q + q')
      have h14 := lineY_add_mul_period ha (p + (p' + 1)) (q + q')
      rw [← e1] at h11 h12
      rw [← e2] at h13 h14
      rw [e3, e4, Int.toNat_of_nonneg h10, h11, h12, h13, h14]
      constructor <;> ring

end periodic

/-! ### Vertical runs -/

/-- The line changes the column again and again. -/
def IsWide (a : ℤ → ZMod 4) : Prop :=
  ∀ n, (∃ d : ℕ, IsLevel (a (n + d))) ∧ ∃ d : ℕ, IsLevel (a (n - d))

variable {a : ℤ → ZMod 4}

/-- The next change of the column. -/
theorem IsWide.exists_next (h : IsWide a) (n : ℤ) :
    ∃ m, n < m ∧ IsLevel (a m) ∧ ∀ i, n < i → i < m → ¬ IsLevel (a i) := by
  classical
  have h1 := (h (n + 1)).1
  refine ⟨n + 1 + Nat.find h1, by omega, Nat.find_spec h1, fun i hi hi' h2 => ?_⟩
  obtain ⟨d, rfl⟩ := Int.le.dest (Int.add_one_le_of_lt hi)
  exact Nat.find_min h1 (by omega) h2

/-- The last change of the column. -/
theorem IsWide.exists_prev (h : IsWide a) (n : ℤ) :
    ∃ m < n, IsLevel (a m) ∧ ∀ i, m < i → i < n → ¬ IsLevel (a i) := by
  classical
  have h1 := (h (n - 1)).2
  refine ⟨n - 1 - Nat.find h1, by omega, Nat.find_spec h1, fun i hi hi' h2 => ?_⟩
  obtain ⟨d, hd⟩ := Int.le.dest (Int.le_sub_one_of_lt hi')
  obtain rfl : i = n - 1 - d := by omega
  exact Nat.find_min h1 (by omega) h2

/-- Between two changes of the column the line goes up or down. -/
theorem IsReducedLine.run (hr : IsReducedLine a) {m n : ℤ} (hmn : m < n)
    (h : ∀ i, m < i → i < n → ¬ IsLevel (a i)) : lineX a n = lineX a (m + 1) ∧
      ∃ e : ZMod 4, (e = 0 ∨ e = 2) ∧ (∀ i, m < i → i < n → a i = e) ∧
        lineY a n = lineY a (m + 1) + (n - m - 1) * stepY e := by
  obtain ⟨d, rfl⟩ := Int.le.dest (Int.add_one_le_of_lt hmn)
  have ha := isWalk_line a
  induction d with
  | zero => exact ⟨by simp, 0, Or.inl rfl, fun i hi hi' => by simp at hi'; omega, by simp⟩
  | succ d ih =>
    obtain ⟨h1, e, he, h2, h3⟩ := ih (by omega) fun i hi hi' => h i hi (by push_cast; omega)
    have h4 := h (m + 1 + d) (by omega) (by push_cast; omega)
    have h5 : a (m + 1 + d) = 0 ∨ a (m + 1 + d) = 2 := by
      unfold IsLevel at h4
      rcases direction_cases (a (m + 1 + d)) with h | h | h | h <;> simp_all
    have e1 : m + 1 + ((d + 1 : ℕ) : ℤ) = m + 1 + d + 1 := by push_cast; ring
    rw [e1, ha.x_succ, ha.y_succ, h1]
    refine ⟨by rcases h5 with h5 | h5 <;> rw [h5] <;> exact add_zero _, a (m + 1 + d), h5,
      fun i hi hi' => ?_, ?_⟩
    · rcases (Int.lt_add_one_iff.1 hi').lt_or_eq with h6 | rfl
      · have h7 := hr (m + 1 + d - 1)
        rw [sub_add_cancel, h2 (m + 1 + d - 1) (by omega) (by omega)] at h7
        rw [h2 i hi h6]
        rcases he with rfl | rfl <;> rcases h5 with h5 | h5 <;> rw [h5] at h7 ⊢ <;>
          exact absurd rfl h7
      · rfl
    · rw [h3]
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp only [Nat.cast_zero, add_zero]
        ring
      · have h7 := hr (m + 1 + d - 1)
        rw [sub_add_cancel, h2 (m + 1 + d - 1) (by omega) (by omega)] at h7
        have h8 : a (m + 1 + d) = e := by
          rcases he with rfl | rfl <;> rcases h5 with h5 | h5 <;> rw [h5] at h7 ⊢ <;>
            exact absurd rfl h7
        rw [h8]
        ring

/-- A periodic line that changes the column does so again and again. -/
theorem isWide_of_periodic {N : ℤ} (hN : 0 < N) (ha : Function.Periodic a N) {m : ℤ}
    (hm : IsLevel (a m)) : IsWide a := fun n => by
  have h : |m - n| ≤ |m - n| * N := le_mul_of_one_le_right (abs_nonneg _) hN
  have h1 := neg_abs_le (m - n)
  have h2 := le_abs_self (m - n)
  constructor
  · refine ⟨(m + |m - n| * N - n).toNat, ?_⟩
    rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel, apply_add_mul_period ha]
  · refine ⟨(n - (m + -|m - n| * N)).toNat, ?_⟩
    rwa [Int.toNat_of_nonneg (by rw [neg_mul]; omega), sub_sub_cancel, apply_add_mul_period ha]

/-- The lines that never change the column are vertical. -/
theorem IsLine.isWide_or {d : Fin 2 → ℤ} (h : IsLine d a) :
    IsWide a ∨ ∃ v : Fin 2 → ℤ, v 1 = 0 ∧ IsStraight v a := by
  obtain ⟨hr, N, hN, ha, -⟩ := h
  by_cases h : ∃ m, IsLevel (a m)
  · obtain ⟨m, hm⟩ := h
    exact Or.inl (isWide_of_periodic hN ha hm)
  push Not at h
  have h1 : ∀ n, a n = a 0 := fun n => by
    have key : ∀ d e : ZMod 4, ¬ IsLevel d → ¬ IsLevel e → e ≠ d + 2 → e = d := by
      unfold IsLevel
      decide
    induction n using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [← ih, key _ _ (h n) (h (n + 1)) (hr n)]
    | pred n ih =>
      have := key _ _ (h (-n - 1)) (h (-n - 1 + 1)) (hr (-n - 1))
      rw [← this, sub_add_cancel, ih]
  have h2 := h 0
  refine Or.inr ?_
  rcases direction_cases (a 0) with h3 | h3 | h3 | h3
  · refine ⟨![-1, 0], rfl, isCoprime_one_left.neg_left, 0, fun n => ?_⟩
    rw [h1, h3]
    simp [ray]
  · exact absurd (Or.inl h3) h2
  · refine ⟨![1, 0], rfl, isCoprime_one_left, 0, fun n => ?_⟩
    rw [h1, h3]
    simp [ray]
  · exact absurd (Or.inr h3) h2

/-- The column of a step to the right. -/
theorem column_of_three {n : ℤ} (h : a n = 3) : column a n = lineX a n + 1 := by
  have := ((isWalk_line a).of_three h).1
  unfold column
  omega

/-- The column of a step to the left. -/
theorem column_of_one {n : ℤ} (h : a n = 1) : column a n = lineX a n := by
  have := ((isWalk_line a).of_one h).1
  unfold column
  omega

/-- A line that comes to the right of a column crosses it. -/
theorem exists_three {n n' k : ℤ} (hn : n ≤ n') (h : lineX a n < k) (h' : k ≤ lineX a n') :
    ∃ m, n ≤ m ∧ m < n' ∧ a m = 3 ∧ column a m = k := by
  obtain ⟨m, h1, h2, h3, h4⟩ := exists_step (P := fun m => k ≤ lineX a m) hn (by omega) h'
  have ha := isWalk_line a
  have h5 : a m = 3 := by
    rcases direction_cases (a m) with e | e | e | e
    · have := (ha.of_zero e).1; omega
    · have := (ha.of_one e).1; omega
    · have := (ha.of_two e).1; omega
    · exact e
  have h6 := (ha.of_three h5).1
  exact ⟨m, h1, h2, h5, by rw [column_of_three h5]; omega⟩

/-- A line turns back between two steps in opposite directions. -/
theorem IsReducedLine.exists_turn (hr : IsReducedLine a) {m n : ℤ} (hmn : m < n)
    (h : ∀ i, m < i → i < n → ¬ IsLevel (a i)) (hm : IsLevel (a m)) (hn : a n = a m + 2)
    (h0 : ∀ j, (0, j) ∈ shifts a → |j| ≤ 1) :
    column a n = column a m ∧ (lineY a n = lineY a m + 1 ∨ lineY a n = lineY a m - 1) := by
  have ha := isWalk_line a
  obtain ⟨h1, e, he, -, h2⟩ := hr.run hmn h
  have h3 : n ≠ m + 1 := by
    rintro rfl
    exact hr m hn
  have h4 : column a n = column a m ∧ lineY a (m + 1) = lineY a m ∧ IsLevel (a n) := by
    rcases hm with hm | hm <;> rw [hm] at hn
    · rw [column_of_three hn, column_of_one hm, h1, (ha.of_one hm).1, (ha.of_one hm).2]
      exact ⟨by ring, rfl, Or.inr hn⟩
    · rw [column_of_one hn, column_of_three hm, h1, (ha.of_three hm).1, (ha.of_three hm).2]
      exact ⟨by ring, rfl, Or.inl hn⟩
  refine ⟨h4.1, ?_⟩
  have h5 := h0 (lineY a n - lineY a m) ⟨m, n, hmn, hm, h4.2.2, by rw [h4.1, sub_self]⟩
  rw [abs_le] at h5
  rcases he with rfl | rfl
  · rw [show stepY 0 = -1 from rfl] at h2
    omega
  · rw [show stepY 2 = 1 from rfl] at h2
    omega

/-- Where the columns of a line go furthest to the right it turns back at both ends. -/
theorem exists_pair_of_max (hr : IsReducedLine a) (hw : IsWide a) {L j : ℤ} (hL : 0 < L)
    (h : (L, j) ∈ shifts a) (hmax : ∀ l j, (l, j) ∈ shifts a → l ≤ L)
    (h0 : ∀ j, (0, j) ∈ shifts a → |j| ≤ 1) :
    ∃ j, (L, j) ∈ shifts a ∧ (L, j + 2) ∈ shifts a := by
  have ha := isWalk_line a
  -- the steps at both ends go to the right
  obtain ⟨n, n', hn, h1, h2, h3⟩ : ∃ n n', n < n' ∧ a n = 3 ∧ a n' = 3 ∧
      column a n' = column a n + L := by
    obtain ⟨n, n', hn, h1, h2, h3⟩ := h
    have h4 := (Prod.mk.inj h3).1
    have h5 : lineX a (n + 1) ≤ column a n := le_max_right _ _
    have h6 : column a n' ≤ lineX a n' + 1 := by
      rcases h2 with h2 | h2
      · rw [column_of_one h2]; omega
      · rw [column_of_three h2]
    obtain ⟨m, hm, hm', h7, h8⟩ : ∃ m, n ≤ m ∧ m < n' ∧ a m = 3 ∧ column a m = column a n := by
      rcases h1 with h1 | h1
      · have h9 := (ha.of_one h1).1
        obtain ⟨m, hm, h10⟩ := exists_three (a := a) (n := n + 1) (n' := n') (k := column a n) hn
          (by rw [column_of_one h1]; omega) (by omega)
        exact ⟨m, by omega, h10⟩
      · exact ⟨n, le_rfl, hn, h1, rfl⟩
    rcases h2 with h2 | h2
    · have h9 := (ha.of_three h7).1
      have h10 := column_of_three h7
      obtain ⟨m', hm1, hm2, h11, h12⟩ := exists_three (a := a) (n := m + 1) (n' := n')
        (k := column a n') hm' (by omega) (by rw [column_of_one h2])
      exact ⟨m, m', by omega, h7, h11, by omega⟩
    · exact ⟨m, n', hm', h7, h2, by omega⟩
  -- there the line turns back
  obtain ⟨m, hm, hm1, hm2⟩ := hw.exists_prev n
  obtain ⟨m', hm', hm1', hm2'⟩ := hw.exists_next n'
  have e1 : a m = 1 := hm1.resolve_right fun e => by
    have h4 := (hr.run hm hm2).1
    have h5 := (ha.of_three e).1
    have h6 := column_of_three h1
    have h7 := column_of_three e
    have := hmax _ _ ⟨m, n', by omega, hm1, Or.inr h2, rfl⟩
    omega
  have e2 : a m' = 1 := hm1'.resolve_right fun e => by
    have h4 := (hr.run hm' hm2').1
    have h5 := (ha.of_three h2).1
    have h6 := column_of_three h2
    have h7 := column_of_three e
    have := hmax _ _ ⟨n, m', by omega, Or.inr h1, hm1', rfl⟩
    omega
  obtain ⟨c1, y1⟩ := hr.exists_turn hm hm2 hm1 (by rw [h1, e1]; rfl) h0
  obtain ⟨c2, y2⟩ := hr.exists_turn hm' hm2' (Or.inr h2) (by rw [h2, e2]; rfl) h0
  have s1 : (L, lineY a n' - lineY a n) ∈ shifts a :=
    ⟨n, n', hn, Or.inr h1, Or.inr h2, by rw [h3, add_sub_cancel_left]⟩
  have s2 : (L, lineY a n' - lineY a m) ∈ shifts a :=
    ⟨m, n', by omega, hm1, Or.inr h2, by rw [h3, c1, add_sub_cancel_left]⟩
  have s3 : (L, lineY a m' - lineY a n) ∈ shifts a :=
    ⟨n, m', by omega, Or.inr h1, hm1', by rw [c2, h3, add_sub_cancel_left]⟩
  have s4 : (L, lineY a m' - lineY a m) ∈ shifts a :=
    ⟨m, m', by omega, hm1, hm1', by rw [c2, h3, c1, add_sub_cancel_left]⟩
  rcases y1 with y1 | y1 <;> rcases y2 with y2 | y2 <;> rw [y1] at s1 s3 <;> rw [y2] at s3 s4
  · exact ⟨_, s1, by convert s4 using 2; ring⟩
  · exact ⟨_, s3, by convert s2 using 2; ring⟩
  · exact ⟨_, s2, by convert s3 using 2; ring⟩
  · exact ⟨_, s4, by convert s1 using 2; ring⟩

/-- A line without shifts to another column or over two rows turns round a corner. -/
theorem isTurning_of_shifts (hr : IsReducedLine a) (hw : IsWide a)
    (h : ∀ l j, (l, j) ∈ shifts a → l = 0 ∧ |j| ≤ 1) : IsTurning a := by
  have ha := isWalk_line a
  have h0 : ∀ j, (0, j) ∈ shifts a → |j| ≤ 1 := fun j hj => (h _ _ hj).2
  have key : ∀ m, IsLevel (a m) → ¬ IsLevel (a (m + 1)) ∧ a (m + 2) = a m + 2 ∧
      lineY a (m + 2) = lineY a m + stepY (a (m + 1)) := fun m hm => by
    obtain ⟨n, hmn, hn, hn'⟩ := hw.exists_next m
    obtain ⟨h1, e, he, h2, h3⟩ := hr.run hmn hn'
    have h4 := (h _ _ ⟨m, n, hmn, hm, hn, rfl⟩).1
    have h5 : a n = a m + 2 := by
      rcases hm with hm | hm <;> rcases hn with hn | hn <;> rw [hm, hn]
      · rw [column_of_one hm, column_of_one hn, h1, (ha.of_one hm).1] at h4
        omega
      · rfl
      · rfl
      · rw [column_of_three hm, column_of_three hn, h1, (ha.of_three hm).1] at h4
        omega
    have h6 : n ≠ m + 1 := by
      rintro rfl
      exact hr m h5
    have h7 := (hr.exists_turn hmn hn' hm h5 h0).2
    have h8 : lineY a (m + 1) = lineY a m := by
      rcases hm with hm | hm
      exacts [(ha.of_one hm).2, (ha.of_three hm).2]
    obtain rfl : n = m + 2 := by
      rcases he with rfl | rfl
      · rw [show stepY 0 = -1 from rfl] at h3
        omega
      · rw [show stepY 2 = 1 from rfl] at h3
        omega
    rw [h2 (m + 1) (by omega) (by omega)]
    refine ⟨?_, h5, by rw [h3, h8]; ring⟩
    unfold IsLevel
    rcases he with rfl | rfl <;> decide
  have key2 : ∀ m, IsLevel (a m) → a (m + 3) = a (m + 1) + 2 := fun m hm => by
    obtain ⟨h1, h2, h3⟩ := key m hm
    have hm2 : IsLevel (a (m + 2)) := by
      rw [h2]
      rcases hm with hm | hm <;> rw [hm]
      exacts [Or.inr rfl, Or.inl rfl]
    obtain ⟨h4, h5, h6⟩ := key _ hm2
    have h7 := (h _ _ ⟨m, m + 2 + 2, by omega, hm, by rwa [h5, h2, add_two_add_two], rfl⟩).2
    rw [h6, h3, show m + 2 + 1 = m + 3 by ring] at h7
    rw [show m + 2 + 1 = m + 3 by ring] at h4
    have key3 : ∀ d e : ZMod 4, ¬ IsLevel d → ¬ IsLevel e → |stepY d + stepY e| ≤ 1 →
        e = d + 2 := by
      unfold IsLevel
      decide
    exact key3 _ _ h1 h4 (by convert h7 using 2; ring)
  have hstep : ∀ n, a (n + 1 + 1) - a (n + 1) = a (n + 1) - a n ∧
      (a (n + 1) - a n = 1 ∨ a (n + 1) - a n = -1) := fun n => by
    have key4 : ∀ d e : ZMod 4, IsLevel d → ¬ IsLevel e → d + 2 - e = e - d ∧
        e + 2 - (d + 2) = d + 2 - e ∧ (e - d = 1 ∨ e - d = -1) := by
      unfold IsLevel
      decide
    obtain ⟨m, hm, hm1, hm2⟩ := hw.exists_prev (n + 1)
    obtain ⟨h1, h2, -⟩ := key m hm1
    obtain ⟨h3, h4, h5⟩ := key4 _ _ hm1 h1
    obtain rfl | rfl : n = m ∨ n = m + 1 := by
      by_contra hne
      push Not at hne
      refine hm2 (m + 2) (by omega) (by omega) ?_
      rw [h2]
      rcases hm1 with hm | hm <;> rw [hm]
      exacts [Or.inr rfl, Or.inl rfl]
    · rw [show n + 1 + 1 = n + 2 by ring, h2]
      exact ⟨h3, h5⟩
    · rw [show m + 1 + 1 + 1 = m + 3 by ring, show m + 1 + 1 = m + 2 by ring, key2 m hm1, h2]
      exact ⟨h4, by rwa [h3]⟩
  have hall : ∀ n, a (n + 1) - a n = a 1 - a 0 := fun n => by
    induction n using Int.induction_on with
    | zero => rw [zero_add]
    | succ n ih => rw [(hstep n).1, ih]
    | pred n ih =>
      have := (hstep (-n - 1)).1
      rw [sub_add_cancel, ih] at this
      rw [sub_add_cancel, this]
  have h1 := (hstep 0).2
  rw [zero_add] at h1
  rcases h1 with h1 | h1
  · exact Or.inl fun n => by rw [← h1, ← hall n]; ring
  · exact Or.inr fun n => by rw [sub_eq_add_neg, ← h1, ← hall n]; ring

end FurtherProofs.GraphManifold.Words
