import Canon.Lemmas.RAM.Code

/-!
# Moving numbers in the memory of the machine

The program of this folder finds its input in the first cells of the memory and has to leave its
output there. This file provides the code that moves the input out of the way of the variables and
the output back.
-/

namespace FurtherTheorems.BandWordProblem

open RAM

/-- While the cell `0` holds at least `h`, a number is copied from the cell whose address is in the
cell `y` to the cell whose address is in the cell `x`, and the numbers in the cells `0` and `1` are
lowered by one. -/
def moveDown (h x y : ℕ) : Code :=
  Code.loop Cmp.ge (Sum.inr (0, false)) (Sum.inl (h : ℤ))
    (Code.seq (Code.op Op.add (x, true) (Sum.inr (y, true)) (Sum.inl 0))
      (Code.seq (Code.op Op.sub (0, false) (Sum.inr (0, false)) (Sum.inl 1))
        (Code.op Op.sub (1, false) (Sum.inr (1, false)) (Sum.inl 1))))

/-- `moveDown` moves `D` numbers from the cells `h + p, …` to the cells `h + q, …`, where one of `p`
and `q` is `0` and the other one is at least `D`. -/
theorem exec_moveDown {B h D S p q x y : ℕ} {m : ℕ → ℤ} (hh : 2 ≤ h) (hS : D ≤ S)
    (hxy : (x = 1 ∧ y = 0 ∧ p = 0 ∧ q = S) ∨ (x = 0 ∧ y = 1 ∧ p = S ∧ q = 0))
    (h0 : m 0 = (h : ℤ) + D - 1) (h1 : m 1 = (h : ℤ) + D - 1 + S) (hm : Bounded B m)
    (hB : h + D + S ≤ B) :
    ∃ m' t, Exec B (moveDown h x y) m t m' ∧ t ≤ 5 * D + 1 ∧ m' 0 = (h : ℤ) - 1 ∧
      m' 1 = (h : ℤ) - 1 + S ∧ (∀ j < D, m' (h + j + q) = m (h + j + p)) ∧
      ∀ a, 2 ≤ a → (a < h + q ∨ h + q + D ≤ a) → m' a = m a := by
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun i m' =>
    m' 0 = (h : ℤ) + D - i - 1 ∧ m' 1 = (h : ℤ) + D - i - 1 + S ∧
      (∀ j < D, D ≤ j + i → m' (h + j + q) = m (h + j + p)) ∧
      (∀ a, 2 ≤ a → (a + i < h + q + D ∨ h + q + D ≤ a) → m' a = m a) ∧ Bounded B m'
  have key : ∃ m' t, Exec B (moveDown h x y) m t m' ∧ t ≤ D * (3 + 2) + 1 ∧ Inv D m' := by
    refine Exec.loop_count Inv D 3 ?_ ?_ m ?_
    · rintro i hi m' ⟨h0', h1', hc, hr, hm'⟩
      obtain ⟨a, ha⟩ : ∃ a, h + D = a + i + 1 := ⟨h + D - i - 1, by omega⟩
      have e0 : m' 0 = (a : ℤ) := by omega
      have e1 : m' 1 = ((a + S : ℕ) : ℤ) := by omega
      have ex : m' x = ((a + q : ℕ) : ℤ) := by
        rcases hxy with ⟨rfl, -, -, rfl⟩ | ⟨rfl, -, -, rfl⟩
        · exact e1
        · exact e0
      have ey : m' y = ((a + p : ℕ) : ℤ) := by
        rcases hxy with ⟨-, rfl, rfl, -⟩ | ⟨-, rfl, rfl, -⟩
        · exact e0
        · exact e1
      have hsrc : m' (a + p) = m (a + p) := hr _ (by omega) (by omega)
      have o₁ : Exec B (Code.op Op.add (x, true) (Sum.inr (y, true)) (Sum.inl 0)) m' 1
          (write m' (a + q) (m (a + p))) :=
        Exec.op' (value_indirect m' y ey) rfl (address_indirect m' x ex) rfl
          (by change m' (a + p) + 0 = _; rw [add_zero, hsrc]) (hm _)
      have o₂ : Exec B (Code.op Op.sub (0, false) (Sum.inr (0, false)) (Sum.inl 1))
          (write m' (a + q) (m (a + p))) 1
          (write (write m' (a + q) (m (a + p))) 0 ((a : ℤ) - 1)) :=
        Exec.op' (value_direct _ 0) rfl (address_direct _ 0) rfl
          (by
            change write m' (a + q) _ 0 - 1 = _
            rw [write_apply_ne _ _ (by omega), e0]) (by omega)
      have o₃ : Exec B (Code.op Op.sub (1, false) (Sum.inr (1, false)) (Sum.inl 1))
          (write (write m' (a + q) (m (a + p))) 0 ((a : ℤ) - 1)) 1
          (write (write (write m' (a + q) (m (a + p))) 0 ((a : ℤ) - 1)) 1
            (((a + S : ℕ) : ℤ) - 1)) :=
        Exec.op' (value_direct _ 1) rfl (address_direct _ 1) rfl
          (by
            change write (write m' (a + q) _) 0 _ 1 - 1 = _
            rw [write_apply_ne _ _ (by omega), write_apply_ne _ _ (by omega), e1]) (by omega)
      refine ⟨_, _, value_direct m' 0, rfl, by rw [h0']; exact decide_eq_true (by omega), _, _,
        Exec.seq o₁ (Exec.seq o₂ o₃), le_rfl, ?_, ?_, fun j hj hji => ?_, fun b hb hb' => ?_, ?_⟩
      · rw [write_apply_ne _ _ (by omega), write_apply_same]
        omega
      · rw [write_apply_same]
        omega
      · rw [write_apply_ne _ _ (by omega), write_apply_ne _ _ (by omega)]
        by_cases hja : h + j = a
        · rw [hja, write_apply_same]
        · rw [write_apply_ne _ _ (by omega), hc j hj (by omega)]
      · rw [write_apply_ne _ _ (by omega), write_apply_ne _ _ (by omega),
          write_apply_ne _ _ (by omega), hr b hb (by omega)]
      · exact ((hm'.write _ (hm _)).write _ (by omega)).write _ (by omega)
    · rintro m' ⟨h0', -⟩
      exact ⟨_, _, value_direct m' 0, rfl, by rw [h0']; exact decide_eq_false (by omega)⟩
    · exact ⟨by rw [h0]; simp, by rw [h1]; simp, fun j hj hj' => absurd hj' (by omega),
        fun _ _ _ => rfl, hm⟩
  obtain ⟨m', t, he, ht, hi⟩ := key
  refine ⟨m', t, he, by omega, by rw [hi.1]; ring, by rw [hi.2.1]; ring,
    fun j hj => hi.2.2.1 j hj (by omega), fun a ha ha' => hi.2.2.2.1 a ha (by omega)⟩

/-- The rule for an arithmetic instruction that is followed by more code. -/
theorem exec_op_seq {B t a : ℕ} {o : Op} {γ : ℕ × Bool} {α β : ℤ ⊕ ℕ × Bool} {c : Code}
    {m : ℕ → ℤ} {x y : ℤ} {Q : (ℕ → ℤ) → Prop} (v : ℤ) (hx : value m α = some x)
    (hy : value m β = some y) (ha : address m γ = some a) (hdef : o.defined x y = true)
    (hv : o.eval x y = v) (hB : v.natAbs ≤ B) (h : ∃ m', Exec B c (write m a v) t m' ∧ Q m') :
    ∃ m', Exec B (Code.seq (Code.op o γ α β) c) m (t + 1) m' ∧ Q m' := by
  obtain ⟨m', h, hQ⟩ := h
  exact ⟨m', add_comm 1 t ▸ Exec.seq (Exec.op' hx hy ha hdef hv hB) h, hQ⟩

/-- For one word: the numbers `n` and `0` are saved behind the `3 * N` numbers of the word, and the
cells `0` and `1` receive the addresses for `moveDown`. -/
def saveOne : Code :=
  Code.seq (Code.op Op.mul (1, false) (Sum.inr (1, false)) (Sum.inl 3))
    (Code.seq (Code.op Op.add (1, false) (Sum.inr (1, false)) (Sum.inl 40))
      (Code.seq (Code.op Op.add (1, true) (Sum.inr (0, false)) (Sum.inl 0))
        (Code.seq (Code.op Op.add (1, false) (Sum.inr (1, false)) (Sum.inl 1))
          (Code.seq (Code.op Op.add (1, true) (Sum.inl 0) (Sum.inl 0))
            (Code.seq (Code.op Op.sub (0, false) (Sum.inr (1, false)) (Sum.inl 40))
              (Code.seq (Code.op Op.add (1, false) (Sum.inr (1, false)) (Sum.inr (0, false)))
                Code.skip))))))

/-- The effect of `saveOne`. -/
theorem exec_saveOne {B n N : ℕ} {m : ℕ → ℤ} (h0 : m 0 = n) (h1 : m 1 = N) (hn : n ≤ B)
    (hB : 6 * N + 42 ≤ B) :
    ∃ m', Exec B saveOne m 7 m' ∧ m' 0 = ((3 * N + 1 : ℕ) : ℤ) ∧ m' 1 = ((6 * N + 42 : ℕ) : ℤ) ∧
      m' (3 * N + 40) = n ∧ m' (3 * N + 41) = 0 ∧ ∀ a, 2 ≤ a → a < 3 * N + 40 → m' a = m a := by
  refine exec_op_seq (B := B) (3 * N : ℕ) (value_direct _ 1) rfl (address_direct _ 1) rfl ?_
    (by omega) ?_
  · simp only [Op.eval, h1]
    omega
  refine exec_op_seq (B := B) (3 * N + 40 : ℕ) (value_direct _ 1) rfl (address_direct _ 1) rfl ?_
    (by omega) ?_
  · simp only [Op.eval, write, ↓reduceIte]
    omega
  refine exec_op_seq (B := B) n (value_direct _ 0) rfl
    (address_indirect _ 1 (write_apply_same _ _ _)) rfl ?_ (by omega) ?_
  · simp [Op.eval, write, h0]
  refine exec_op_seq (B := B) (3 * N + 41 : ℕ) (value_direct _ 1) rfl (address_direct _ 1) rfl ?_
    (by omega) ?_
  · simp only [Op.eval, write, ↓reduceIte]
    split_ifs <;> omega
  refine exec_op_seq (B := B) 0 rfl rfl (address_indirect _ 1 (write_apply_same _ _ _)) rfl ?_
    (by omega) ?_
  · rfl
  refine exec_op_seq (B := B) (3 * N + 1 : ℕ) (value_direct _ 1) rfl (address_direct _ 0) rfl ?_
    (by omega) ?_
  · simp only [Op.eval, write, ↓reduceIte]
    split_ifs <;> omega
  refine exec_op_seq (B := B) (6 * N + 42 : ℕ) (value_direct _ 1) (value_direct _ 0)
    (address_direct _ 1) rfl ?_ (by omega) ⟨_, Exec.skip, ?_, ?_, ?_, ?_, fun a ha ha' => ?_⟩
  · simp only [Op.eval, write, ↓reduceIte]
    rw [if_neg (by omega), if_neg (by omega)]
    omega
  all_goals
    simp only [write, ↓reduceIte]
    repeat rw [if_neg (by omega)]

/-- For two words: the numbers `n` and `v`, the length of the first word, are saved behind the
`3 * N` numbers of the words, and the cells `0` and `1` receive the addresses for `moveDown`. -/
def saveTwo : Code :=
  Code.seq (Code.op Op.add (2, false) (Sum.inr (2, false)) (Sum.inr (1, false)))
    (Code.seq (Code.op Op.mul (2, false) (Sum.inr (2, false)) (Sum.inl 3))
      (Code.seq (Code.op Op.add (2, false) (Sum.inr (2, false)) (Sum.inl 40))
        (Code.seq (Code.op Op.add (2, true) (Sum.inr (0, false)) (Sum.inl 0))
          (Code.seq (Code.op Op.add (2, false) (Sum.inr (2, false)) (Sum.inl 1))
            (Code.seq (Code.op Op.add (2, true) (Sum.inr (1, false)) (Sum.inl 0))
              (Code.seq (Code.op Op.sub (0, false) (Sum.inr (2, false)) (Sum.inl 39))
                (Code.seq (Code.op Op.add (1, false) (Sum.inr (2, false)) (Sum.inr (0, false)))
                  Code.skip)))))))

/-- The effect of `saveTwo`. -/
theorem exec_saveTwo {B n v w N : ℕ} {m : ℕ → ℤ} (hN : N = v + w) (h0 : m 0 = n) (h1 : m 1 = v)
    (h2 : m 2 = w) (hn : n ≤ B) (hB : 6 * N + 43 ≤ B) :
    ∃ m', Exec B saveTwo m 8 m' ∧ m' 0 = ((3 * N + 2 : ℕ) : ℤ) ∧ m' 1 = ((6 * N + 43 : ℕ) : ℤ) ∧
      m' (3 * N + 40) = n ∧ m' (3 * N + 41) = v ∧ ∀ a, 3 ≤ a → a < 3 * N + 40 → m' a = m a := by
  refine exec_op_seq (B := B) (N : ℤ) (value_direct _ 2) (value_direct _ 1) (address_direct _ 2) rfl
    ?_ (by omega) ?_
  · simp only [Op.eval, h1, h2]
    omega
  refine exec_op_seq (B := B) (3 * N : ℕ) (value_direct _ 2) rfl (address_direct _ 2) rfl ?_
    (by omega) ?_
  · simp only [Op.eval, write, ↓reduceIte]
    omega
  refine exec_op_seq (B := B) (3 * N + 40 : ℕ) (value_direct _ 2) rfl (address_direct _ 2) rfl ?_
    (by omega) ?_
  · simp only [Op.eval, write, ↓reduceIte]
    omega
  refine exec_op_seq (B := B) n (value_direct _ 0) rfl
    (address_indirect _ 2 (write_apply_same _ _ _)) rfl ?_ (by omega) ?_
  · simp [Op.eval, write, h0]
  refine exec_op_seq (B := B) (3 * N + 41 : ℕ) (value_direct _ 2) rfl (address_direct _ 2) rfl ?_
    (by omega) ?_
  · simp only [Op.eval, write, ↓reduceIte]
    rw [if_neg (by omega)]
    omega
  refine exec_op_seq (B := B) v (value_direct _ 1) rfl
    (address_indirect _ 2 (write_apply_same _ _ _)) rfl ?_ (by omega) ?_
  · simp only [Op.eval, write, h1]
    repeat rw [if_neg (by omega)]
    exact add_zero _
  refine exec_op_seq (B := B) (3 * N + 2 : ℕ) (value_direct _ 2) rfl (address_direct _ 0) rfl ?_
    (by omega) ?_
  · simp only [Op.eval, write, ↓reduceIte]
    rw [if_neg (by omega)]
    omega
  refine exec_op_seq (B := B) (6 * N + 43 : ℕ) (value_direct _ 2) (value_direct _ 0)
    (address_direct _ 1) rfl ?_ (by omega) ⟨_, Exec.skip, ?_, ?_, ?_, ?_, fun a ha ha' => ?_⟩
  · simp only [Op.eval, write, ↓reduceIte]
    rw [if_neg (by omega), if_neg (by omega)]
    omega
  all_goals
    simp only [write, ↓reduceIte]
    repeat rw [if_neg (by omega)]

/-- When `moveDown h 1 0` has moved the words, the variables are set from the numbers saved behind
them: `n` and `N` go to the variables `0` and `1`, and `v` to the variable `22`; the cell `24`
receives the address of the array `0`, and the cell `0` the size `(N + 2) * (n + 2) ^ 2` of the
arrays. -/
def setUp (h : ℕ) : Code :=
  Code.seq (Code.op Op.add (24, false) (Sum.inr (1, false)) (Sum.inl 1))
    (Code.seq (Code.op Op.sub (2, false) (Sum.inr (1, false)) (Sum.inl (h : ℤ)))
      (Code.seq (Code.op Op.add (1, false) (Sum.inr (2, true)) (Sum.inl 0))
        (Code.seq (Code.op Op.add (0, false) (Sum.inr (2, false)) (Sum.inl 1))
          (Code.seq (Code.op Op.add (23, false) (Sum.inr (0, true)) (Sum.inl 0))
            (Code.seq (Code.op Op.sub (2, false) (Sum.inr (2, false)) (Sum.inl 40))
              (Code.seq (Code.op Op.div (2, false) (Sum.inr (2, false)) (Sum.inl 3))
                (Code.seq (Code.op Op.add (3, false) (Sum.inr (1, false)) (Sum.inl 2))
                  (Code.seq (Code.op Op.add (0, false) (Sum.inr (2, false)) (Sum.inl 2))
                    (Code.seq (Code.op Op.mul (0, false) (Sum.inr (0, false)) (Sum.inr (3, false)))
                      (Code.seq (Code.op Op.mul (0, false) (Sum.inr (0, false))
                        (Sum.inr (3, false))) Code.skip))))))))))

/-- The effect of `setUp`. -/
theorem exec_setUp {B h n v N : ℕ} {m : ℕ → ℤ} (h1 : m 1 = ((3 * N + 40 + h : ℕ) : ℤ))
    (hn : m (3 * N + 40) = n) (hv : m (3 * N + 41) = v) (hnB : n + 2 ≤ B) (hvB : v ≤ B)
    (hB : 3 * N + 41 + h ≤ B) (hK : (N + 2) * (n + 2) ^ 2 ≤ B) :
    ∃ m', Exec B (setUp h) m 11 m' ∧ m' 0 = (((N + 2) * (n + 2) ^ 2 : ℕ) : ℤ) ∧ m' 1 = n ∧
      m' 2 = N ∧ m' 23 = v ∧ m' 24 = ((3 * N + 41 + h : ℕ) : ℤ) ∧ ∀ a, 25 ≤ a → m' a = m a := by
  have hK1 : (N + 2) * (n + 2) ≤ (N + 2) * (n + 2) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero _)
  have hK2 : N + 2 ≤ (N + 2) * (n + 2) := Nat.le_mul_of_pos_right _ (by omega)
  refine exec_op_seq (B := B) (3 * N + 41 + h : ℕ) (value_direct _ 1) rfl (address_direct _ 24) rfl
    ?_ (by omega) ?_
  · simp only [Op.eval, h1]
    omega
  refine exec_op_seq (B := B) (3 * N + 40 : ℕ) (value_direct _ 1) rfl (address_direct _ 2) rfl ?_
    (by omega) ?_
  · simp only [Op.eval, write]
    rw [if_neg (by omega), h1]
    omega
  refine exec_op_seq (B := B) n (value_indirect _ 2 (write_apply_same _ _ _)) rfl
    (address_direct _ 1) rfl ?_ (by omega) ?_
  · simp only [Op.eval, write]
    rw [if_neg (by omega), if_neg (by omega), hn, add_zero]
  refine exec_op_seq (B := B) (3 * N + 41 : ℕ) (value_direct _ 2) rfl (address_direct _ 0) rfl ?_
    (by omega) ?_
  · simp only [Op.eval, write, ↓reduceIte]
    rw [if_neg (by omega)]
    omega
  refine exec_op_seq (B := B) v (value_indirect _ 0 (write_apply_same _ _ _)) rfl
    (address_direct _ 23) rfl ?_ (by omega) ?_
  · simp only [Op.eval, write]
    repeat rw [if_neg (by omega)]
    rw [hv, add_zero]
  refine exec_op_seq (B := B) (3 * N : ℕ) (value_direct _ 2) rfl (address_direct _ 2) rfl ?_
    (by omega) ?_
  · simp only [Op.eval, write, ↓reduceIte]
    repeat rw [if_neg (by omega)]
    omega
  refine exec_op_seq (B := B) N (value_direct _ 2) rfl (address_direct _ 2) rfl ?_
    (by omega) ?_
  · simp only [Op.eval, write, ↓reduceIte]
    rw [Nat.cast_mul]
    exact Int.mul_fdiv_cancel_left _ (by norm_num)
  refine exec_op_seq (B := B) (n + 2 : ℕ) (value_direct _ 1) rfl (address_direct _ 3) rfl ?_
    (by omega) ?_
  · simp only [Op.eval, write, ↓reduceIte]
    repeat rw [if_neg (by omega)]
    omega
  refine exec_op_seq (B := B) (N + 2 : ℕ) (value_direct _ 2) rfl (address_direct _ 0) rfl ?_
    (by omega) ?_
  · simp only [Op.eval, write, ↓reduceIte]
    repeat rw [if_neg (by omega)]
    omega
  refine exec_op_seq (B := B) ((N + 2) * (n + 2) : ℕ) (value_direct _ 0) (value_direct _ 3)
    (address_direct _ 0) rfl ?_ (by omega) ?_
  · simp only [Op.eval, write, ↓reduceIte]
    repeat rw [if_neg (by omega)]
    push_cast
    ring
  refine exec_op_seq (B := B) ((N + 2) * (n + 2) ^ 2 : ℕ) (value_direct _ 0) (value_direct _ 3)
    (address_direct _ 0) rfl ?_ (by omega) ⟨_, Exec.skip, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩
  · simp only [Op.eval, write, ↓reduceIte]
    repeat rw [if_neg (by omega)]
    push_cast
    ring
  all_goals
    simp only [write, ↓reduceIte]
    repeat rw [if_neg (by omega)]

/-- The words, which begin at the cell `h`, are moved to the array `0`, and the variables and the
addresses of the arrays are set. -/
def start (h : ℕ) : Code :=
  Code.seq (moveDown h 1 0) (Code.seq (setUp h) (proPtrs 23 9))

/-- The memory after the prologue: `23` variables and `10` arrays of `K` cells each, the first of
them from the cell `b` on. -/
def layout (b K : ℕ) : Layout :=
  ⟨23, 10, fun r => b + r * K, fun _ => K⟩

/-- The arrays do not overlap. -/
theorem layout_valid {b K B : ℕ} (hb : 33 < b) (hB : b + 10 * K ≤ B) : (layout b K).Valid B := by
  refine ⟨fun r _ => ?_, fun r r' hr hr' hne => ?_, fun r hr => ?_⟩
  · change 33 < b + r * K
    omega
  · change b + r * K + K ≤ b + r' * K ∨ b + r' * K + K ≤ b + r * K
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · left
      have := Nat.mul_le_mul_right K (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      omega
    · right
      have := Nat.mul_le_mul_right K (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      omega
  · change b + r * K + K ≤ B
    have hr' : r < 10 := hr
    have := Nat.mul_le_mul_right K (Nat.succ_le_of_lt hr')
    rw [Nat.succ_mul] at this
    omega

/-- The effect of `start`. -/
theorem exec_start {B h n v N K : ℕ} {m : ℕ → ℤ} (hh : 2 ≤ h) (hm : Bounded B m)
    (h0 : m 0 = (h : ℤ) + (3 * N : ℕ) - 1) (h1 : m 1 = (h : ℤ) + (3 * N : ℕ) - 1 + (3 * N + 41 : ℕ))
    (hn : m (3 * N + 40) = n) (hv : m (3 * N + 41) = v) (hnB : n + 2 ≤ B) (hvB : v ≤ B)
    (hK : K = (N + 2) * (n + 2) ^ 2) (hB : 6 * N + 41 + h + 10 * K ≤ B) :
    ∃ m' t, Exec B (start h) m t m' ∧ t ≤ 15 * N + 21 ∧ m' 1 = n ∧ m' 2 = N ∧ m' 23 = v ∧
      (∀ r < 10, m' (24 + r) = ((3 * N + 41 + h + r * K : ℕ) : ℤ)) ∧
      ∀ i < 3 * N, m' (3 * N + 41 + h + i) = m (h + i) := by
  obtain ⟨m₁, t₁, e₁, ht₁, -, r1, rc, rr⟩ := exec_moveDown (B := B) (p := 0) (x := 1) (y := 0) hh
    (show 3 * N ≤ 3 * N + 41 by omega) (Or.inl ⟨rfl, rfl, rfl, rfl⟩) h0 h1 hm (by omega)
  obtain ⟨m₂, e₂, s0, s1, s2, s23, s24, sr⟩ := exec_setUp (B := B) (h := h) (n := n) (v := v)
    (N := N) (m := m₁) (by omega) (by rw [rr _ (by omega) (by omega), hn])
    (by rw [rr _ (by omega) (by omega), hv]) hnB hvB (by omega) (by omega)
  obtain ⟨m₃, e₃, p, pr⟩ := exec_proPtrs (B := B) (V := 23) (K := K) (b := 3 * N + 41 + h) 9
    (m := m₂) (by rw [s0, hK]) s24 (by omega)
  refine ⟨m₃, _, Exec.seq e₁ (Exec.seq e₂ e₃), by omega, ?_, ?_, ?_, fun r hr => p r (by omega),
    fun i hi => ?_⟩
  · rw [pr 1 (by omega), s1]
  · rw [pr 2 (by omega), s2]
  · rw [pr 23 (by omega), s23]
  · rw [pr _ (by omega), sr _ (by omega)]
    have := rc i hi
    rw [add_zero] at this
    rw [← this]
    congr 1
    omega

/-- The output in the array `8`, of the length in the variable `20`, is moved to the first cells. -/
def finishForm : Code :=
  Code.seq (Code.op Op.sub (0, false) (Sum.inr (21, false)) (Sum.inl 1))
    (Code.seq (Code.op Op.add (1, false) (Sum.inr (32, false)) (Sum.inr (0, false)))
      (Code.seq (moveDown 2 0 1)
        (Code.seq (Code.op Op.sub (0, false) (Sum.inr (1, false)) (Sum.inl 1))
          (Code.seq (Code.op Op.add (1, false) (Sum.inr (1, true)) (Sum.inl 0))
            (Code.op Op.add (0, false) (Sum.inr (0, true)) (Sum.inl 0))))))

/-- The effect of `finishForm`. -/
theorem exec_finishForm {B S w : ℕ} {m : ℕ → ℤ} (hm : Bounded B m) (h21 : m 21 = (2 + w : ℕ))
    (h32 : m 32 = S) (hS : 2 + w ≤ S) (hB : S + 2 + w ≤ B) :
    ∃ m' t, Exec B finishForm m t m' ∧ t ≤ 5 * w + 6 ∧ ∀ a < 2 + w, m' a = m (S + a) := by
  have o₁ : Exec B (Code.op Op.sub (0, false) (Sum.inr (21, false)) (Sum.inl 1)) m 1
      (write m 0 ((w + 1 : ℕ) : ℤ)) :=
    Exec.op' (value_direct m 21) rfl (address_direct m 0) rfl
      (by simp only [Op.eval, h21]; omega) (by omega)
  have o₂ : Exec B (Code.op Op.add (1, false) (Sum.inr (32, false)) (Sum.inr (0, false)))
      (write m 0 ((w + 1 : ℕ) : ℤ)) 1
      (write (write m 0 ((w + 1 : ℕ) : ℤ)) 1 ((S + w + 1 : ℕ) : ℤ)) :=
    Exec.op' (value_direct _ 32) (value_direct _ 0) (address_direct _ 1) rfl
      (by
        simp only [Op.eval, write, ↓reduceIte]
        rw [if_neg (by omega), h32]
        omega) (by omega)
  have hm₂ := o₂.bounded (o₁.bounded hm)
  set m₂ := write (write m 0 ((w + 1 : ℕ) : ℤ)) 1 ((S + w + 1 : ℕ) : ℤ) with hm₂'
  have hr : ∀ a, 2 ≤ a → m₂ a = m a := fun a ha => by
    rw [hm₂', write_apply_ne _ _ (by omega), write_apply_ne _ _ (by omega)]
  obtain ⟨m₃, t₃, e₃, ht₃, -, r1, rc, rr⟩ := exec_moveDown (B := B) (h := 2) (D := w) (S := S)
    (p := S) (q := 0) (x := 0) (y := 1) (m := m₂) le_rfl (by omega) (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
    (by rw [hm₂', write_apply_ne _ _ (by omega), write_apply_same]; omega)
    (by rw [hm₂', write_apply_same]; omega) hm₂ (by omega)
  have hm₃ := e₃.bounded hm₂
  have r1' : m₃ 1 = ((S + 1 : ℕ) : ℤ) := by rw [r1]; omega
  have o₄ : Exec B (Code.op Op.sub (0, false) (Sum.inr (1, false)) (Sum.inl 1)) m₃ 1
      (write m₃ 0 (S : ℤ)) :=
    Exec.op' (value_direct m₃ 1) rfl (address_direct m₃ 0) rfl
      (by simp only [Op.eval, r1']; omega) (by omega)
  have hS0 : m₃ S = m S := by rw [rr S (by omega) (by omega), hr S (by omega)]
  have hS1 : m₃ (S + 1) = m (S + 1) := by rw [rr _ (by omega) (by omega), hr _ (by omega)]
  have o₅ : Exec B (Code.op Op.add (1, false) (Sum.inr (1, true)) (Sum.inl 0)) (write m₃ 0 (S : ℤ))
      1 (write (write m₃ 0 (S : ℤ)) 1 (m (S + 1))) :=
    Exec.op' (value_indirect _ 1 (by rw [write_apply_ne _ _ (by omega), r1'])) rfl
      (address_direct _ 1) rfl
      (by simp only [Op.eval]; rw [write_apply_ne _ _ (by omega), hS1, add_zero]) (hm _)
  have o₆ : Exec B (Code.op Op.add (0, false) (Sum.inr (0, true)) (Sum.inl 0))
      (write (write m₃ 0 (S : ℤ)) 1 (m (S + 1))) 1
      (write (write (write m₃ 0 (S : ℤ)) 1 (m (S + 1))) 0 (m S)) :=
    Exec.op' (value_indirect _ 0 (by rw [write_apply_ne _ _ (by omega), write_apply_same])) rfl
      (address_direct _ 0) rfl
      (by
        simp only [Op.eval]
        rw [write_apply_ne _ _ (by omega), write_apply_ne _ _ (by omega), hS0, add_zero]) (hm _)
  refine ⟨_, _, Exec.seq o₁ (Exec.seq o₂ (Exec.seq e₃ (Exec.seq o₄ (Exec.seq o₅ o₆)))), by omega,
    fun a ha => ?_⟩
  rcases a with _ | _ | a
  · exact write_apply_same _ _ _
  · rw [write_apply_ne _ _ (by omega), write_apply_same]
  · rw [write_apply_ne _ _ (by omega), write_apply_ne _ _ (by omega), write_apply_ne _ _ (by omega)]
    have h := rc a (by omega)
    rw [hr _ (by omega), add_zero] at h
    rw [show a + 1 + 1 = 2 + a by omega, h, add_comm S]

end FurtherTheorems.BandWordProblem
