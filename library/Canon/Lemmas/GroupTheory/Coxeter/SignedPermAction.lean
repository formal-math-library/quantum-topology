/-
Type B relations and signed permutations.
-/
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Group

/-!
# The Coxeter relations of type B present the signed permutations

Let `τ 0, …, τ (g - 1)` satisfy the Coxeter relations of type B and act on a family of points
`p (i, b)`, `i < g`, `b : Bool`, as the sign change of the first place and the exchanges of
neighbouring places.  Then the subgroup they generate acts faithfully on these points: by
induction on `g`, every element is a coset representative times an element of the subgroup of the
first `g - 1` generators, and the representative is read from the image of the last point.

## Main results

* `SignedPermAction.eq_one_of_forall_smul_eq`
-/

namespace SignedPermAction

variable {Q α : Type*} [Group Q] [MulAction Q α]

/-- The Coxeter relations of type B on `τ 0, …, τ (g - 1)` and their action on the points. -/
structure Data (τ : ℕ → Q) (p : ℕ × Bool → α) (g : ℕ) : Prop where
  /-- The generators are involutions. -/
  sq : ∀ k, k < g → τ k * τ k = 1
  /-- The first two generators satisfy the relation of order four. -/
  four : 1 < g → τ 0 * τ 1 * τ 0 * τ 1 = τ 1 * τ 0 * τ 1 * τ 0
  /-- The other neighbours braid. -/
  braid : ∀ k, 1 ≤ k → k + 1 < g → τ k * τ (k + 1) * τ k = τ (k + 1) * τ k * τ (k + 1)
  /-- Generators that are not neighbours commute. -/
  comm : ∀ j k, j + 2 ≤ k → k < g → τ j * τ k = τ k * τ j
  /-- The first generator changes the sign of the first place only. -/
  smul_zero : ∀ i b, i < g → τ 0 • p (i, b) = p (i, if i = 0 then !b else b)
  /-- The other generators exchange neighbouring places. -/
  smul_succ : ∀ k i b, k + 1 < g → i < g → τ (k + 1) • p (i, b) = p (Equiv.swap k (k + 1) i, b)
  /-- Different signed places are different points. -/
  inj : ∀ i j b c, i < g → j < g → p (i, b) = p (j, c) → i = j ∧ b = c

/-- The product `τ i * τ (i + 1) * ⋯` of `m` factors. -/
def asc (τ : ℕ → Q) : ℕ → ℕ → Q
  | _, 0 => 1
  | i, m + 1 => τ i * asc τ (i + 1) m

/-- The product `τ i * ⋯ * τ 1 * τ 0 * τ 1 * ⋯ * τ i`. -/
def turn (τ : ℕ → Q) : ℕ → Q
  | 0 => τ 0
  | i + 1 => τ (i + 1) * turn τ i * τ (i + 1)

/-- The representative carrying the last of `n + 1` places to the signed place `(i, b)`. -/
def rep (τ : ℕ → Q) (n : ℕ) (q : ℕ × Bool) : Q :=
  if q.2 then asc τ (q.1 + 1) (n - q.1) else turn τ q.1 * asc τ (q.1 + 1) (n - q.1)

variable {τ : ℕ → Q} {p : ℕ × Bool → α} {g : ℕ}

/-- An ascending product with one more factor at the front. -/
theorem asc_sub {i n : ℕ} (h : i < n) :
    asc τ (i + 1) (n - i) = τ (i + 1) * asc τ (i + 1 + 1) (n - (i + 1)) := by
  rw [show n - i = n - (i + 1) + 1 by omega, asc]

/-- The relations of fewer generators. -/
theorem Data.pred (D : Data τ p (g + 1)) : Data τ p g where
  sq k hk := D.sq k (by omega)
  four h := D.four (by omega)
  braid k h h' := D.braid k h (by omega)
  comm j k h h' := D.comm j k h (by omega)
  smul_zero i b hi := D.smul_zero i b (by omega)
  smul_succ k i b hk hi := D.smul_succ k i b (by omega) (by omega)
  inj i j b c hi hj := D.inj i j b c (by omega) (by omega)

/-- A generator commutes with an ascending product two or more beyond it. -/
theorem Data.asc_comm_of_lt (D : Data τ p g) :
    ∀ {m i k : ℕ}, k + 2 ≤ i → i + m ≤ g → τ k * asc τ i m = asc τ i m * τ k
  | 0, _, _, _, _ => by simp [asc]
  | m + 1, i, k, hk, hm => by
    rw [asc, ← mul_assoc, D.comm k i hk (by omega), mul_assoc,
      D.asc_comm_of_lt (by omega) (by omega), mul_assoc]

/-- A generator inside an ascending product moves through it, losing one. -/
theorem Data.asc_shift (D : Data τ p g) :
    ∀ {m i k : ℕ}, 1 ≤ i → i < k → k < i + m → i + m ≤ g →
      τ k * asc τ i m = asc τ i m * τ (k - 1)
  | 0, _, _, _, _, _, _ => by omega
  | m + 1, i, k, hi, hik, hkm, hm => by
    rcases Nat.lt_or_ge (i + 1) k with h | h
    · rw [asc, ← mul_assoc, ← D.comm i k (by omega) (by omega), mul_assoc,
        D.asc_shift (by omega) h (by omega) (by omega), mul_assoc]
    · obtain rfl : k = i + 1 := by omega
      obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
      rw [asc, asc, Nat.add_sub_cancel, ← mul_assoc (τ i), ← mul_assoc, ← mul_assoc,
        ← D.braid i hi (by omega), mul_assoc, D.asc_comm_of_lt le_rfl (by omega), ← mul_assoc]

/-- A generator beyond a turn commutes with it. -/
theorem Data.turn_comm_of_gt (D : Data τ p g) :
    ∀ {i k : ℕ}, i + 2 ≤ k → k < g → τ k * turn τ i = turn τ i * τ k
  | 0, k, h, hk => (D.comm 0 k h hk).symm
  | i + 1, k, h, hk => by
    have h1 := D.comm (i + 1) k h hk
    rw [turn, ← mul_assoc, ← mul_assoc, ← h1, mul_assoc (τ (i + 1)) (τ k),
      D.turn_comm_of_gt (by omega) hk]
    simp only [mul_assoc]
    rw [h1]

/-- A generator inside a turn commutes with it. -/
theorem Data.turn_comm (D : Data τ p g) :
    ∀ {i k : ℕ}, k < i → i < g → τ k * turn τ i = turn τ i * τ k
  | 0, _, h, _ => by omega
  | i + 1, k, hk, hi => by
    rcases Nat.lt_or_ge k i with h | h
    · have h1 := D.comm k (i + 1) (by omega) hi
      rw [turn, ← mul_assoc, ← mul_assoc, h1, mul_assoc (τ (i + 1)) (τ k),
        D.turn_comm h (by omega)]
      simp only [mul_assoc]
      rw [h1]
    · obtain rfl : k = i := by omega
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · have h4 := D.four (by omega)
        simp only [turn]
        rw [← mul_assoc, ← mul_assoc, h4]
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hb := D.braid (j + 1) (by omega) (by omega)
        have hc := D.turn_comm_of_gt (i := j) (k := j + 1 + 1) le_rfl (by omega)
        set a := τ (j + 1)
        set b := τ (j + 1 + 1)
        set T := turn τ j
        show a * (b * (a * T * a) * b) = b * (a * T * a) * b * a
        calc a * (b * (a * T * a) * b) = a * b * a * T * (a * b) := by group
          _ = b * a * (b * T) * (a * b) := by rw [hb]; group
          _ = b * a * (T * b) * (a * b) := by rw [hc]
          _ = b * a * T * (b * a * b) := by group
          _ = b * (a * T * a) * b * a := by rw [← hb]; group

/-- An ascending product carries its last place to its first. -/
theorem Data.smul_asc (D : Data τ p g) :
    ∀ {m i : ℕ}, i + m < g → ∀ b, asc τ (i + 1) m • p (i + m, b) = p (i, b)
  | 0, i, _, b => by simp [asc]
  | m + 1, i, h, b => by
    rw [asc, mul_smul, show i + (m + 1) = i + 1 + m by omega, D.smul_asc (by omega),
      D.smul_succ i (i + 1) b (by omega) (by omega), Equiv.swap_apply_right]

/-- A turn changes the sign of its place. -/
theorem Data.smul_turn (D : Data τ p g) : ∀ {i : ℕ}, i < g → ∀ b, turn τ i • p (i, b) = p (i, !b)
  | 0, h, b => by simpa [turn] using D.smul_zero 0 b h
  | i + 1, h, b => by
    rw [turn, mul_smul, mul_smul, D.smul_succ i (i + 1) b h h, Equiv.swap_apply_right,
      D.smul_turn (by omega), D.smul_succ i i _ h (by omega), Equiv.swap_apply_left]

/-- The representative carries the last place to its signed place. -/
theorem Data.smul_rep {n : ℕ} (D : Data τ p (n + 1)) {i : ℕ} (hi : i ≤ n) (b : Bool) :
    rep τ n (i, b) • p (n, true) = p (i, b) := by
  have h : asc τ (i + 1) (n - i) • p (n, true) = p (i, true) := by
    have := D.smul_asc (i := i) (m := n - i) (by omega) true
    rwa [show i + (n - i) = n by omega] at this
  cases b
  · simp [rep, mul_smul, h, D.smul_turn (Nat.lt_succ_of_le hi)]
  · simpa [rep] using h

/-- A generator times a representative is a representative times one of the earlier
generators or one. -/
theorem Data.exists_mul_rep {n : ℕ} (D : Data τ p (n + 1)) {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n)
    (b : Bool) : ∃ j c, j ≤ n ∧
      (τ k * rep τ n (i, b) = rep τ n (j, c) ∨
        ∃ l, l < n ∧ τ k * rep τ n (i, b) = rep τ n (j, c) * τ l) := by
  rcases Nat.lt_or_ge k i with hki | hki
  · -- the generator moves through the representative
    refine ⟨i, b, hi, .inr ⟨k, by omega, ?_⟩⟩
    have ha := D.asc_comm_of_lt (m := n - i) (i := i + 1) (k := k) (by omega) (by omega)
    cases b
    · simp only [rep, Bool.false_eq_true, if_false]
      rw [← mul_assoc, D.turn_comm hki (by omega), mul_assoc, ha, mul_assoc]
    · simpa [rep] using ha
  rcases eq_or_lt_of_le hki with rfl | hki
  · -- the generator lengthens or shortens it
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · refine ⟨0, !b, Nat.zero_le _, .inl ?_⟩
      cases b <;> simp [rep, turn, ← mul_assoc, D.sq 0 (by omega)]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      refine ⟨j, b, by omega, .inl ?_⟩
      cases b
      · simp only [rep, Bool.false_eq_true, if_false, turn]
        rw [asc_sub (show j < n by omega)]
        simp only [← mul_assoc, D.sq (j + 1) (by omega), one_mul]
      · simp only [rep, if_true]
        rw [asc_sub (show j < n by omega)]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hki) with rfl | hki'
  · refine ⟨i + 1, b, hk, .inl ?_⟩
    cases b
    · simp only [rep, Bool.false_eq_true, if_false, turn]
      rw [asc_sub (show i < n by omega)]
      simp only [← mul_assoc]
    · simp only [rep, if_true]
      rw [asc_sub (show i < n by omega), ← mul_assoc, D.sq (i + 1) (by omega), one_mul]
  · refine ⟨i, b, hi, .inr ⟨k - 1, by omega, ?_⟩⟩
    have ha := D.asc_shift (m := n - i) (i := i + 1) (k := k) (by omega) (by omega) (by omega)
      (by omega)
    cases b
    · simp only [rep, Bool.false_eq_true, if_false]
      rw [← mul_assoc, D.turn_comm_of_gt (by omega) (by omega), mul_assoc, ha, mul_assoc]
    · simpa [rep] using ha

/-- An element fixed on every point by the generators is trivial: the subgroup generated by the
generators acts faithfully on the signed places. -/
theorem eq_one_of_forall_smul_eq :
    ∀ {g : ℕ}, Data τ p g → ∀ {q : Q}, q ∈ Subgroup.closure (τ '' Set.Iio g) →
      (∀ i b, i < g → q • p (i, b) = p (i, b)) → q = 1
  | 0, _, q, hq, _ => by simpa using hq
  | n + 1, D, q, hq, hfix => by
    set K := Subgroup.closure (τ '' Set.Iio n)
    have hmem : ∀ l, l < n → τ l ∈ K := fun l hl => Subgroup.subset_closure ⟨l, hl, rfl⟩
    have hK : ∀ h ∈ K, h • p (n, true) = p (n, true) := by
      intro h hh
      induction hh using Subgroup.closure_induction with
      | mem y hy =>
        obtain ⟨k, hk, rfl⟩ := hy
        rcases k with _ | k
        · rw [D.smul_zero n true (by omega), if_neg (Nat.pos_iff_ne_zero.1 hk)]
        · rw [D.smul_succ k n true (Nat.succ_lt_succ (Nat.lt_of_succ_lt hk)) (by omega),
            Equiv.swap_apply_of_ne_of_ne (Nat.ne_of_gt (Nat.lt_of_succ_lt hk))
              (Nat.ne_of_gt hk)]
      | one => exact one_smul _ _
      | mul a b _ _ ha hb => rw [mul_smul, hb, ha]
      | inv a _ ha => rw [inv_smul_eq_iff, ha]
    obtain ⟨i, b, hi, h, hh, rfl⟩ :
        ∃ i b, i ≤ n ∧ ∃ h ∈ K, q = rep τ n (i, b) * h := by
      clear hfix
      induction hq using Subgroup.closure_induction_left with
      | one => exact ⟨n, true, le_rfl, 1, K.one_mem, by simp [rep, asc]⟩
      | mul_left x hx y _ ih =>
        obtain ⟨k, hk, rfl⟩ := hx
        obtain ⟨i, b, hi, h, hh, rfl⟩ := ih
        obtain ⟨j, c, hj, he | ⟨l, hl, he⟩⟩ :=
          D.exists_mul_rep hi (Nat.le_of_lt_succ hk) b
        · exact ⟨j, c, hj, h, hh, by rw [← mul_assoc, he]⟩
        · exact ⟨j, c, hj, τ l * h, K.mul_mem (hmem l hl) hh,
            by rw [← mul_assoc, he, mul_assoc]⟩
      | inv_mul_cancel x hx y _ ih =>
        obtain ⟨k, hk, rfl⟩ := hx
        obtain ⟨i, b, hi, h, hh, rfl⟩ := ih
        rw [inv_eq_of_mul_eq_one_left (D.sq k hk)]
        obtain ⟨j, c, hj, he | ⟨l, hl, he⟩⟩ :=
          D.exists_mul_rep hi (Nat.le_of_lt_succ hk) b
        · exact ⟨j, c, hj, h, hh, by rw [← mul_assoc, he]⟩
        · exact ⟨j, c, hj, τ l * h, K.mul_mem (hmem l hl) hh,
            by rw [← mul_assoc, he, mul_assoc]⟩
    have h1 := hfix n true (by omega)
    rw [mul_smul, hK h hh, D.smul_rep hi] at h1
    obtain ⟨rfl, rfl⟩ := D.inj i n b true (by omega) (by omega) h1
    have hr : rep τ i (i, true) = 1 := by simp [rep, asc]
    rw [hr, one_mul] at hfix ⊢
    exact eq_one_of_forall_smul_eq D.pred hh fun j c hj => hfix j c (by omega)

end SignedPermAction
