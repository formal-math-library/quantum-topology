import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-!
# Sets of bit masks as natural numbers

A set of bit masks of width `w` is coded by the natural number whose binary digit `m` tells whether
the mask `m < 2 ^ w` is in the set. Two operations on such sets take `w` shifts of one number each:
intersecting every member with a fixed mask, and passing to the masks disjoint from some member.
Certificates need only that both contain what they should.

## Main results

* `GarsideBaxter.MaskSet.testBit_restrictAnd`, `GarsideBaxter.MaskSet.exists_of_testBit_restrictAnd`:
  `restrictAnd` gives the intersections with the fixed mask and nothing else.
* `GarsideBaxter.MaskSet.testBit_disjointMasks`: `disjointMasks` gives all the disjoint masks.
-/

namespace GarsideBaxter.MaskSet

/-- The number whose digits below `2 ^ (k + 1 + t)` are `1` at the masks without the bit `k`. -/
def avoiding (k : ℕ) : ℕ → ℕ
  | 0 => 2 ^ 2 ^ k - 1
  | t + 1 => avoiding k t ||| avoiding k t <<< 2 ^ (k + 1 + t)

/-- The set of masks `m &&& c` for `m` in `U`, after the bits below `k` are treated. -/
def restrictAnd (w c U : ℕ) : ℕ → ℕ
  | 0 => U
  | k + 1 => bif c.testBit k then restrictAnd w c U k
      else let U' := restrictAnd w c U k
        (U' ||| U' >>> 2 ^ k) &&& avoiding k (w - (k + 1))

/-- The set of masks disjoint from some member of `U`, after the bits below `k` are treated. -/
def disjointMasks (w U : ℕ) : ℕ → ℕ
  | 0 => U
  | k + 1 => let U' := disjointMasks w U k
      let lo := U' &&& avoiding k (w - (k + 1))
      lo ||| lo <<< 2 ^ k ||| ((U' >>> 2 ^ k) &&& avoiding k (w - (k + 1)))

/-- A number with the bit `k` cleared, and with it set. -/
theorem exists_clear_bit (v k : ℕ) :
    ∃ v', (∀ i, v'.testBit i = (v.testBit i && decide (i ≠ k))) ∧
      ∀ i, (2 ^ k + v').testBit i = (v.testBit i || decide (i = k)) := by
  have hv : ∀ i, (2 ^ (k + 1) * (v / 2 ^ (k + 1)) + v % 2 ^ k).testBit i =
      (v.testBit i && decide (i ≠ k)) := fun i => by
    rw [Nat.testBit_two_pow_mul_add _ ((Nat.mod_lt _ (Nat.two_pow_pos k)).trans_le
      (Nat.pow_le_pow_right two_pos k.le_succ)), Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    rcases lt_trichotomy i k with h | rfl | h
    · simp [h, h.ne, h.trans k.lt_succ_self]
    · simp
    · simp [h.ne', not_lt_of_ge (Nat.succ_le_of_lt h), Nat.sub_add_cancel (Nat.succ_le_of_lt h)]
  refine ⟨_, hv, fun i => ?_⟩
  have hlt : 2 ^ k + v % 2 ^ k < 2 ^ (k + 1) := by
    have := Nat.mod_lt v (Nat.two_pow_pos k)
    rw [pow_succ]
    omega
  rw [show 2 ^ k + (2 ^ (k + 1) * (v / 2 ^ (k + 1)) + v % 2 ^ k) =
      2 ^ (k + 1) * (v / 2 ^ (k + 1)) + (2 ^ k + v % 2 ^ k) by ring,
    Nat.testBit_two_pow_mul_add _ hlt, Nat.testBit_div_two_pow]
  rcases lt_trichotomy i k with h | rfl | h
  · simp [h, h.ne, h.trans k.lt_succ_self, Nat.testBit_two_pow_add_gt h]
  · simp [Nat.testBit_two_pow_add_eq]
  · simp [h.ne', not_lt_of_ge (Nat.succ_le_of_lt h), Nat.sub_add_cancel (Nat.succ_le_of_lt h)]

/-- A mask without the digit `k` is a member of `avoiding k t`. -/
theorem testBit_avoiding {k t m : ℕ} (hm : m < 2 ^ (k + 1 + t)) (hk : m.testBit k = false) :
    (avoiding k t).testBit m = true := by
  induction t generalizing m with
  | zero =>
    simp only [avoiding, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
    rcases hi.eq_or_lt with rfl | hi
    · exact hk
    · exact Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right two_pos hi))
  | succ t ih =>
    simp only [avoiding, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    rcases lt_or_ge m (2 ^ (k + 1 + t)) with h | h
    · exact .inl (ih h hk)
    · refine .inr ⟨h, ih ?_ ?_⟩
      · rw [show k + 1 + (t + 1) = k + 1 + t + 1 by rfl, pow_succ] at hm
        omega
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le h
        rwa [Nat.testBit_two_pow_add_gt (by omega),
          ← Nat.add_sub_cancel_left (2 ^ (k + 1 + t)) m'] at hk

/-- The members of `avoiding k t` are masks without the digit `k`. -/
theorem testBit_eq_false_of_testBit_avoiding {k t m : ℕ} (h : (avoiding k t).testBit m = true) :
    m.testBit k = false := by
  induction t generalizing m with
  | zero =>
    simp only [avoiding, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h
    exact Nat.testBit_lt_two_pow h
  | succ t ih =>
    simp only [avoiding, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h | ⟨hle, h⟩
    · exact ih h
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [Nat.testBit_two_pow_add_gt (by omega)]
      exact ih (by rwa [Nat.add_sub_cancel_left] at h)

/-- If `u` is a member of `U`, then `u &&& c` is a member of the restriction. -/
theorem testBit_restrictAnd {w c U u : ℕ} (hU : U.testBit u = true) (hu : u < 2 ^ w) :
    (restrictAnd w c U w).testBit (u &&& c) = true := by
  suffices h : ∀ k ≤ w, ∃ v, (∀ i, v.testBit i =
      (u.testBit i && (decide (k ≤ i) || c.testBit i))) ∧
      (restrictAnd w c U k).testBit v = true by
    obtain ⟨v, hv, h⟩ := h w le_rfl
    convert h using 2
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [hv, Nat.testBit_and]
    rcases lt_or_ge i w with hi | hi
    · simp [hi.not_ge]
    · simp [Nat.testBit_lt_two_pow (hu.trans_le (Nat.pow_le_pow_right two_pos hi))]
  intro k hk
  induction k with
  | zero => exact ⟨u, fun i => by simp, hU⟩
  | succ k ih =>
    obtain ⟨v, hv, hmem⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨v', hv', hset⟩ := exists_clear_bit v k
    by_cases hc : c.testBit k = true
    · refine ⟨v, fun i => ?_, by simpa [restrictAnd, hc] using hmem⟩
      rcases eq_or_ne i k with rfl | hi
      · simp [hv, hc]
      · simp [hv, show k + 1 ≤ i ↔ k ≤ i by omega]
    have hc : c.testBit k = false := by simpa using hc
    refine ⟨v', fun i => ?_, ?_⟩
    · rcases eq_or_ne i k with rfl | hi
      · simp [hv', hc]
      · simp [hv', hv, hi, show k + 1 ≤ i ↔ k ≤ i by omega]
    · simp only [restrictAnd, hc, cond_false, Nat.testBit_or, Nat.testBit_and,
        Nat.testBit_shiftRight, Bool.or_eq_true, Bool.and_eq_true]
      refine ⟨?_, testBit_avoiding ?_ (by simp [hv'])⟩
      · cases hb : v.testBit k
        · refine .inl ?_
          convert hmem using 2
          refine Nat.eq_of_testBit_eq fun i => ?_
          rcases eq_or_ne i k with rfl | hi <;> [simp [hv', hb]; simp [hv', hi]]
        · refine .inr ?_
          convert hmem using 2
          refine Nat.eq_of_testBit_eq fun i => ?_
          rcases eq_or_ne i k with rfl | hi <;> [simp [hset, hb]; simp [hset, hi]]
      · rw [show k + 1 + (w - (k + 1)) = w by omega]
        refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
        simp [hv', hv, Nat.testBit_lt_two_pow (hu.trans_le (Nat.pow_le_pow_right two_pos hi))]

/-- Every member of the restriction is `u &&& c` for a member `u` of `U`. -/
theorem exists_of_testBit_restrictAnd {w c U m : ℕ} (hU : ∀ u, U.testBit u = true → u < 2 ^ w)
    (hm : (restrictAnd w c U w).testBit m = true) : ∃ u, U.testBit u = true ∧ u &&& c = m := by
  suffices h : ∀ k v, (restrictAnd w c U k).testBit v = true → ∃ u, U.testBit u = true ∧
      ∀ i, v.testBit i = (u.testBit i && (decide (k ≤ i) || c.testBit i)) by
    obtain ⟨u, hu, h⟩ := h w m hm
    refine ⟨u, hu, Nat.eq_of_testBit_eq fun i => ?_⟩
    rw [h, Nat.testBit_and]
    rcases lt_or_ge i w with hi | hi
    · simp [hi.not_ge]
    · simp [Nat.testBit_lt_two_pow ((hU u hu).trans_le (Nat.pow_le_pow_right two_pos hi))]
  intro k
  induction k with
  | zero => exact fun v hv => ⟨v, hv, fun i => by simp⟩
  | succ k ih =>
    intro v hv
    by_cases hc : c.testBit k = true
    · obtain ⟨u, hu, h⟩ := ih v (by simpa [restrictAnd, hc] using hv)
      refine ⟨u, hu, fun i => ?_⟩
      rcases eq_or_ne i k with rfl | hi
      · simp [h, hc]
      · simp [h, show k + 1 ≤ i ↔ k ≤ i by omega]
    have hc : c.testBit k = false := by simpa using hc
    simp only [restrictAnd, hc, cond_false, Nat.testBit_or, Nat.testBit_and,
      Nat.testBit_shiftRight, Bool.or_eq_true, Bool.and_eq_true] at hv
    have hk := testBit_eq_false_of_testBit_avoiding hv.2
    obtain ⟨v', hv', hset⟩ := exists_clear_bit v k
    obtain rfl : v' = v := Nat.eq_of_testBit_eq fun i => by
      rcases eq_or_ne i k with rfl | hi <;> simp [*]
    obtain ⟨x, hx, u, hu, h⟩ : ∃ x : ℕ, (∀ i ≠ k, x.testBit i = v'.testBit i) ∧
        ∃ u, U.testBit u = true ∧
          ∀ i, x.testBit i = (u.testBit i && (decide (k ≤ i) || c.testBit i)) := by
      rcases hv.1 with h | h
      · exact ⟨_, fun _ _ => rfl, ih _ h⟩
      · exact ⟨_, fun i hi => by simp [hset, hi], ih _ h⟩
    refine ⟨u, hu, fun i => ?_⟩
    rcases eq_or_ne i k with rfl | hi
    · simp [hk, hc]
    · rw [← hx i hi, h]
      simp [show k + 1 ≤ i ↔ k ≤ i by omega]

/-- If `u` is a member of `U` and the mask `m` is disjoint from it, then `m` is among the disjoint
masks. -/
theorem testBit_disjointMasks {w U u m : ℕ} (hU : U.testBit u = true) (hu : u < 2 ^ w)
    (hm : m < 2 ^ w) (hdisj : u &&& m = 0) : (disjointMasks w U w).testBit m = true := by
  suffices h : ∀ k ≤ w, ∃ v, (∀ i, v.testBit i =
      if i < k then m.testBit i else u.testBit i) ∧ (disjointMasks w U k).testBit v = true by
    obtain ⟨v, hv, h⟩ := h w le_rfl
    convert h using 2
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [hv]
    split
    · rfl
    · rename_i hi
      have hp := Nat.pow_le_pow_right two_pos (not_lt.1 hi)
      rw [Nat.testBit_lt_two_pow (hm.trans_le hp), Nat.testBit_lt_two_pow (hu.trans_le hp)]
  intro k hk
  induction k with
  | zero => exact ⟨u, fun i => by simp, hU⟩
  | succ k ih =>
    obtain ⟨v, hv, hmem⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨v', hv', hset⟩ := exists_clear_bit v k
    have hlt : v' < 2 ^ (k + 1 + (w - (k + 1))) := by
      rw [show k + 1 + (w - (k + 1)) = w by omega]
      refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
      have hp := Nat.pow_le_pow_right two_pos hi
      simp [hv', hv, Nat.testBit_lt_two_pow (hm.trans_le hp),
        Nat.testBit_lt_two_pow (hu.trans_le hp)]
    have havoid : (avoiding k (w - (k + 1))).testBit v' = true :=
      testBit_avoiding hlt (by simp [hv'])
    have hmk : u.testBit k = true → m.testBit k = false := fun h => by
      simpa [h] using congrArg (Nat.testBit · k) hdisj
    have hvk : v.testBit k = u.testBit k := by simp [hv]
    by_cases hb : u.testBit k = true
    · refine ⟨v', fun i => ?_, ?_⟩
      · rcases eq_or_ne i k with rfl | hi
        · simp [hv', hmk hb]
        · simp [hv', hv, hi, show i < k + 1 ↔ i < k by omega]
      · simp only [disjointMasks, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
          havoid, Bool.and_true, Bool.or_eq_true]
        refine .inr ?_
        convert hmem using 2
        refine Nat.eq_of_testBit_eq fun i => ?_
        rcases eq_or_ne i k with rfl | hi <;> simp [*]
    have hb : u.testBit k = false := by simpa using hb
    have hlo : (disjointMasks w U k &&& avoiding k (w - (k + 1))).testBit v' = true := by
      rw [Nat.testBit_and, havoid, Bool.and_true]
      convert hmem using 2
      refine Nat.eq_of_testBit_eq fun i => ?_
      rcases eq_or_ne i k with rfl | hi <;> simp [*]
    cases hmb : m.testBit k
    · refine ⟨v', fun i => ?_, ?_⟩
      · rcases eq_or_ne i k with rfl | hi
        · simp [hv', hmb]
        · simp [hv', hv, hi, show i < k + 1 ↔ i < k by omega]
      · simp only [disjointMasks, Nat.testBit_or, hlo, Bool.true_or]
    · refine ⟨2 ^ k + v', fun i => ?_, ?_⟩
      · rcases eq_or_ne i k with rfl | hi
        · simp [hset, hmb]
        · simp [hset, hv, hi, show i < k + 1 ↔ i < k by omega]
      · rw [disjointMasks]
        simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.add_sub_cancel_left, hlo,
          Nat.le_add_right, decide_true, Bool.and_true, Bool.or_true, Bool.true_or]

end GarsideBaxter.MaskSet
