/-
The code of the signs of six vectors of space.
-/
import Canon.Lemmas.FurtherTheory.WalkerWang.SharedNode.SignTable.Configurations

/-!
# The code of six vectors

The signs of the determinants of six vectors make a code. The computations on it agree with
those on the vectors, it keeps the three-term relations, and so the search finds it.

## Main definitions

* `FurtherTheory.WalkerWang.SignTable.vectorCode`: the code of six vectors.

## Main results

* `FurtherTheory.WalkerWang.SignTable.chi_vectorCode`: it gives the signs of all determinants.
* `FurtherTheory.WalkerWang.SignTable.vectorCode_mem_completions`: the search finds it.
-/

namespace FurtherTheory.WalkerWang.SignTable

open HigherFusion.WalkerWang

/-- The code of the sign of a number. -/
noncomputable def signCode (a : ℝ) : ℕ := if 0 < a then 1 else if a < 0 then 2 else 0

/-- The code is below four. -/
theorem signCode_lt (a : ℝ) : signCode a < 4 := by
  unfold signCode
  split_ifs <;> decide

/-- The code `1` is that of the positive numbers. -/
theorem signCode_eq_one (a : ℝ) : signCode a = 1 ↔ 0 < a := by
  unfold signCode
  split_ifs with h h' <;> simp [h]

/-- The code `2` is that of the negative numbers. -/
theorem signCode_eq_two (a : ℝ) : signCode a = 2 ↔ a < 0 := by
  unfold signCode
  split_ifs with h h'
  · simp [h.le]
  · simp [h']
  · simp [h']

/-- The code `0` is that of zero. -/
theorem signCode_eq_zero (a : ℝ) : signCode a = 0 ↔ a = 0 := by
  unfold signCode
  split_ifs with h h'
  · simp [h.ne']
  · simp [h'.ne]
  · exact iff_of_true rfl (le_antisymm (not_lt.1 h) (not_lt.1 h'))

/-- The code of zero. -/
theorem signCode_zero : signCode 0 = 0 := (signCode_eq_zero 0).2 rfl

/-- The code of the opposite number. -/
theorem signCode_neg (a : ℝ) : signCode (-a) = opposite (signCode a) := by
  rcases lt_trichotomy a 0 with h | rfl | h <;> simp [signCode, opposite, *, lt_asymm]

/-- The code of a product. -/
theorem signCode_mul (a b : ℝ) : signCode (a * b) = signMul (signCode a) (signCode b) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb <;>
    simp [signCode, signMul, *, mul_pos_of_neg_of_neg, mul_neg_of_pos_of_neg,
      mul_neg_of_neg_of_pos, lt_asymm]

/-- The number with given digits to the base four. -/
def digitSum (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => digitSum s n + s n * 4 ^ n

/-- A number with `n` digits is below the power. -/
theorem digitSum_lt {s : ℕ → ℕ} (hs : ∀ i, s i < 4) (n : ℕ) : digitSum s n < 4 ^ n := by
  induction n with
  | zero => simp [digitSum]
  | succ n ih =>
    simp only [digitSum, pow_succ]
    nlinarith [hs n]

/-- The digits of the number are the given ones. -/
theorem digit_digitSum {s : ℕ → ℕ} (hs : ∀ i, s i < 4) {n i : ℕ} (hi : i < n) :
    digit (digitSum s n) i = s i := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    unfold digit
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · have hpow : 4 ^ n = 4 ^ i * (4 * 4 ^ (n - i - 1)) := by
        rw [← pow_succ', ← pow_add]
        congr 1
        omega
      rw [show digitSum s (n + 1) = digitSum s n + s n * 4 ^ n from rfl, hpow,
        show digitSum s n + s n * (4 ^ i * (4 * 4 ^ (n - i - 1))) =
          digitSum s n + 4 ^ i * (4 * (s n * 4 ^ (n - i - 1))) by ring,
        Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
      exact ih h
    · rw [show digitSum s (i + 1) = digitSum s i + s i * 4 ^ i from rfl,
        Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (digitSum_lt hs i), zero_add,
        Nat.mod_eq_of_lt (hs i)]

/-- The twenty triples in the order of their digits. -/
def triples : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4), (0, 3, 4), (1, 2, 3), (1, 2, 4),
    (1, 3, 4), (2, 3, 4), (0, 1, 5), (0, 2, 5), (0, 3, 5), (0, 4, 5), (1, 2, 5), (1, 3, 5),
    (1, 4, 5), (2, 3, 5), (2, 4, 5), (3, 4, 5)]

/-- The sign in a place of the code of six vectors. -/
noncomputable def tripleSign (V : ℕ → Fin 3 → ℝ) (i : ℕ) : ℕ :=
  signCode (det3 (V (triples.getD i (0, 0, 0)).1) (V (triples.getD i (0, 0, 0)).2.1)
    (V (triples.getD i (0, 0, 0)).2.2))

/-- The code of six vectors. -/
noncomputable def vectorCode (V : ℕ → Fin 3 → ℝ) : ℕ := digitSum (tripleSign V) 20

/-- The place of a triple in increasing order. -/
theorem tripleIndex_spec : ∀ z < 6, ∀ y < z, ∀ x < y,
    tripleIndex x y z < 20 ∧ triples.getD (tripleIndex x y z) (0, 0, 0) = (x, y, z) := by
  decide

/-- Exchanging the first two vectors changes the sign. -/
theorem det3_swap₁₂ (a b c : Fin 3 → ℝ) : det3 b a c = -det3 a b c := by
  unfold det3
  ring

/-- Exchanging the last two vectors changes the sign. -/
theorem det3_swap₂₃ (a b c : Fin 3 → ℝ) : det3 a c b = -det3 a b c := by
  unfold det3
  ring

/-- A digit of the code of six vectors. -/
theorem digit_vectorCode (V : ℕ → Fin 3 → ℝ) {i : ℕ} (hi : i < 20) :
    digit (vectorCode V) i = tripleSign V i :=
  digit_digitSum (fun _ => signCode_lt _) hi

/-- **The code gives the signs of all determinants.** -/
theorem chi_vectorCode (V : ℕ → Fin 3 → ℝ) {x y z : ℕ} (hx : x < 6) (hy : y < 6) (hz : z < 6) :
    chi (vectorCode V) x y z = signCode (det3 (V x) (V y) (V z)) := by
  have key : ∀ a b c, a < b → b < c → c < 6 →
      digit (vectorCode V) (tripleIndex a b c) = signCode (det3 (V a) (V b) (V c)) :=
    fun a b c hab hbc hc => by
      obtain ⟨h, ht⟩ := tripleIndex_spec c hc b hbc a hab
      rw [digit_vectorCode V h, tripleSign, ht]
  generalize vectorCode V = Z at key ⊢
  by_cases hxy : x = y
  · subst hxy
    rw [show det3 (V x) (V x) (V z) = 0 by unfold det3; ring, signCode_zero]
    simp [chi]
  by_cases hyz : y = z
  · subst hyz
    rw [show det3 (V x) (V y) (V y) = 0 by unfold det3; ring, signCode_zero]
    simp [chi]
  by_cases hxz : x = z
  · subst hxz
    rw [show det3 (V x) (V y) (V x) = 0 by unfold det3; ring, signCode_zero]
    simp [chi]
  have ne : ∀ {p q : ℕ}, p ≠ q → (p == q) = false := fun h => beq_eq_false_iff_ne.2 h
  have lt : ∀ {p q : ℕ}, p < q → p.blt q = true := fun h => Nat.ble_eq_true_of_le h
  have gt : ∀ {p q : ℕ}, q < p → p.blt q = false := fun h => by
    rw [← Bool.not_eq_true, Nat.blt, Nat.ble_eq]
    omega
  unfold chi
  rw [ne hxy, ne hyz, ne hxz]
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hyz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hxz with h3 | h3 <;> try omega
  · rw [lt h1, lt h2, Bool.or_self, Bool.or_self, cond_false, cond_true, cond_true]
    exact key x y z h1 h2 hz
  · rw [lt h1, gt h2, lt h3, Bool.or_self, Bool.or_self, cond_false, cond_true, cond_false,
      cond_true]
    rw [key x z y h3 h2 hy, det3_swap₂₃ (V x) (V z) (V y), signCode_neg]
  · rw [lt h1, gt h2, gt h3, Bool.or_self, Bool.or_self, cond_false, cond_true, cond_false,
      cond_false]
    rw [key z x y h3 h1 hy, det3_swap₂₃ (V x) (V z) (V y), det3_swap₁₂ (V z) (V x) (V y), neg_neg]
  · rw [gt h1, lt h3, Bool.or_self, Bool.or_self, cond_false, cond_false, cond_true]
    rw [key y x z h1 h3 hz, det3_swap₁₂ (V y) (V x) (V z), signCode_neg]
  · rw [gt h1, gt h3, lt h2, Bool.or_self, Bool.or_self, cond_false, cond_false, cond_false,
      cond_true]
    rw [key y z x h2 h3 hx, det3_swap₁₂ (V y) (V x) (V z), det3_swap₂₃ (V y) (V z) (V x), neg_neg]
  · rw [gt h1, gt h2, gt h3, Bool.or_self, Bool.or_self, cond_false, cond_false, cond_false,
      cond_false]
    rw [key z y x h2 h1 hx, det3_swap₁₂ (V y) (V x) (V z), det3_swap₂₃ (V y) (V z) (V x),
      det3_swap₁₂ (V z) (V y) (V x), neg_neg, signCode_neg]

/-- Three numbers with sum zero: one is positive exactly when one is negative. -/
theorem signs_of_add_eq_zero {s t u : ℝ} (h : s + t + u = 0) :
    ((signCode s == 1) || (signCode t == 1) || (signCode u == 1)) =
      ((signCode s == 2) || (signCode t == 2) || (signCode u == 2)) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, beq_iff_eq, signCode_eq_one, signCode_eq_two]
  constructor
  · intro h'
    by_contra hn
    simp only [not_or, not_lt] at hn
    rcases h' with (h' | h') | h' <;> linarith [hn.1.1, hn.1.2, hn.2]
  · intro h'
    by_contra hn
    simp only [not_or, not_lt] at hn
    rcases h' with (h' | h') | h' <;> linarith [hn.1.1, hn.1.2, hn.2]

/-- The code of six vectors keeps the three-term relations. -/
theorem holdsRelation_vectorCode (V : ℕ → Fin 3 → ℝ) {x a b c d : ℕ}
    (hx : x < 6) (ha : a < 6) (hb : b < 6) (hc : c < 6) (hd : d < 6) :
    holdsRelation (vectorCode V) (x, a, b, c, d) = true := by
  simp only [holdsRelation, chi_vectorCode V hx ha hb, chi_vectorCode V hx hc hd,
    chi_vectorCode V hx ha hc, chi_vectorCode V hx hb hd, chi_vectorCode V hx ha hd,
    chi_vectorCode V hx hb hc, ← signCode_neg, ← signCode_mul, beq_iff_eq]
  refine signs_of_add_eq_zero ?_
  unfold det3
  ring

/-- The digit that `chi` reads. -/
def chiIndex (x y z : ℕ) : ℕ :=
  bif x == y || y == z || x == z then 0
  else bif x.blt y then
    bif y.blt z then tripleIndex x y z
    else bif x.blt z then tripleIndex x z y else tripleIndex z x y
  else
    bif x.blt z then tripleIndex y x z
    else bif y.blt z then tripleIndex y z x else tripleIndex z y x

/-- `chi` reads one digit only. -/
theorem chi_congr {Z Z' x y z : ℕ} (h : digit Z (chiIndex x y z) = digit Z' (chiIndex x y z)) :
    chi Z x y z = chi Z' x y z := by
  unfold chi
  unfold chiIndex at h
  revert h
  cases (x == y || y == z || x == z) <;> simp only [cond_true, cond_false, implies_true]
  cases x.blt y <;> cases x.blt z <;> cases y.blt z <;> simp only [cond_true, cond_false] <;>
    intro h <;> rw [h]

/-- The six digits that a relation reads. -/
def relationIndices : ℕ × ℕ × ℕ × ℕ × ℕ → List ℕ
  | (x, a, b, c, d) => [chiIndex x a b, chiIndex x c d, chiIndex x a c, chiIndex x b d,
      chiIndex x a d, chiIndex x b c]

/-- The relations of a step read only the digits found so far and name only the six vectors. -/
theorem relations_spec : ∀ e ∈ earlyRelations.zipIdx 0 ++ lateRelations.zipIdx 5, e.2 < 10 ∧
    ∀ R ∈ e.1, R.1 < 6 ∧ R.2.1 < 6 ∧ R.2.2.1 < 6 ∧ R.2.2.2.1 < 6 ∧ R.2.2.2.2 < 6 ∧
      ∀ i ∈ relationIndices R, i < 10 + e.2 + 1 := by
  decide

/-- The cyclic order of the three ends reads only the first fifteen digits. -/
theorem ccwIndices_lt : chiIndex 0 1 5 < 15 ∧ chiIndex 1 2 5 < 15 ∧ chiIndex 2 0 5 < 15 := by
  decide

variable {V : ℕ → Fin 3 → ℝ} {par : ℕ}

/-- A step of the search keeps the beginning of the code. -/
theorem mem_step {i : ℕ} {R : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {l : List ℕ} (hi : i < 10)
    (hR : ∀ T ∈ R, T.1 < 6 ∧ T.2.1 < 6 ∧ T.2.2.1 < 6 ∧ T.2.2.2.1 < 6 ∧ T.2.2.2.2 < 6 ∧
      ∀ j ∈ relationIndices T, j < 10 + i + 1)
    (hp : if par / 2 ^ i % 2 = 1 then tripleSign V (10 + i) = 0 else tripleSign V (10 + i) ≠ 0)
    (hl : digitSum (tripleSign V) (10 + i) ∈ l) :
    digitSum (tripleSign V) (10 + i + 1) ∈ step par i R l := by
  have hs : ∀ j, tripleSign V j < 4 := fun j => signCode_lt _
  refine List.mem_filter.2 ⟨?_, List.all_eq_true.2 ?_⟩
  · by_cases hbit : par / 2 ^ i % 2 = 1
    · rw [if_pos hbit] at hp
      simpa [hbit, digitSum, hp] using hl
    · rw [if_neg hbit] at hp
      have hb : (par / 2 ^ i % 2 == 1) = false := by simpa using hbit
      simp only [hb, cond_false, List.mem_flatMap]
      refine ⟨_, hl, ?_⟩
      have h3 : tripleSign V (10 + i) = 1 ∨ tripleSign V (10 + i) = 2 := by
        revert hp
        unfold tripleSign signCode
        split_ifs <;> simp
      rcases h3 with h3 | h3 <;> simp [digitSum, h3]
  · rintro ⟨x, a, b, c, d⟩ hT
    obtain ⟨hx, ha, hb, hc, hd, hj⟩ := hR _ hT
    refine Eq.trans ?_ (holdsRelation_vectorCode V hx ha hb hc hd)
    have e : ∀ j ∈ relationIndices (x, a, b, c, d),
        digit (digitSum (tripleSign V) (10 + i + 1)) j = digit (vectorCode V) j := fun j hj' => by
      rw [vectorCode, digit_digitSum hs (hj j hj'),
        digit_digitSum hs (lt_of_lt_of_le (hj j hj') (by omega))]
    simp only [relationIndices, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at e
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := e
    simp only [holdsRelation, chi_congr e1, chi_congr e2, chi_congr e3, chi_congr e4,
      chi_congr e5, chi_congr e6]

/-- Several steps of the search keep the beginning of the code. -/
theorem mem_foldl_step
    (hp : ∀ i < 10,
      if par / 2 ^ i % 2 = 1 then tripleSign V (10 + i) = 0 else tripleSign V (10 + i) ≠ 0)
    (Rs : List (List (ℕ × ℕ × ℕ × ℕ × ℕ))) (k : ℕ) (l : List ℕ)
    (hs : ∀ e ∈ Rs.zipIdx k, e.2 < 10 ∧ ∀ R ∈ e.1,
      R.1 < 6 ∧ R.2.1 < 6 ∧ R.2.2.1 < 6 ∧ R.2.2.2.1 < 6 ∧ R.2.2.2.2 < 6 ∧
        ∀ i ∈ relationIndices R, i < 10 + e.2 + 1)
    (hl : digitSum (tripleSign V) (10 + k) ∈ l) :
    digitSum (tripleSign V) (10 + k + Rs.length) ∈
      (Rs.zipIdx k).foldl (fun l R => step par R.2 R.1 l) l := by
  induction Rs generalizing k l with
  | nil => simpa using hl
  | cons R Rs ih =>
    obtain ⟨hk, hR⟩ := hs (R, k) (by simp [List.zipIdx_cons])
    have := ih (k + 1) (step par k R l)
      (fun e he => hs e (by simp [List.zipIdx_cons, he]))
      (mem_step hk hR (hp k hk) hl)
    simpa [List.zipIdx_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

/-- **The search finds the code of six vectors.** -/
theorem vectorCode_mem_completions {c : ℕ} (hc : digitSum (tripleSign V) 10 = c)
    (hp : ∀ i < 10,
      if par / 2 ^ i % 2 = 1 then tripleSign V (10 + i) = 0 else tripleSign V (10 + i) ≠ 0)
    (hccw : ccw (vectorCode V) 0 1 2 = true) : vectorCode V ∈ completions c par := by
  have hs : ∀ j, tripleSign V j < 4 := fun j => signCode_lt _
  refine mem_foldl_step hp lateRelations 5 _
    (fun e he => relations_spec e (List.mem_append_right _ he)) (List.mem_filter.2 ⟨?_, ?_⟩)
  · exact mem_foldl_step hp earlyRelations 0 [c]
      (fun e he => relations_spec e (List.mem_append_left _ he)) (List.mem_singleton.2 hc)
  · obtain ⟨i1, i2, i3⟩ := ccwIndices_lt
    have e : ∀ i < 15, digit (digitSum (tripleSign V) 15) i = digit (vectorCode V) i :=
      fun i hi => by rw [vectorCode, digit_digitSum hs hi, digit_digitSum hs (by omega)]
    rw [← hccw]
    simp only [ccw, chi_congr (e _ i1), chi_congr (e _ i2), chi_congr (e _ i3)]

end FurtherTheory.WalkerWang.SignTable
