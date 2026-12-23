import Canon.Lemmas.PrincipalGraph.Walks
import Canon.PrincipalGraph.Dynkin
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Closed walks on the cycles and on the diagrams of type `D`

A walk on a cycle or on the two-sided path is a sequence of steps to the left and to the right, so
the walks are counted by binomial coefficients. The extended and the infinite diagrams of type `D`
are the cycles of even length and the two-sided path folded at a vertex, with the fixed vertices
doubled.

## Main definitions

* `FurtherTheorems.IndexFour.cycleCount`: the number of subsets of a set of `2 k` elements whose size
  is `k` modulo `n`.

## Main results

* `FurtherTheorems.IndexFour.walkCount_affineDynkinA`, `walkCount_dynkinAInftyInfty`,
  `walkCount_affineDynkinD`, `walkCount_dynkinDInfty_base`: the closed walks at the base.
-/

open Finset PointedGraph

namespace FurtherTheorems.IndexFour

/-- The number of subsets of a set with `2 k` elements whose size is congruent to `k` modulo `n`;
for `n = 0` the subsets have size `k`. -/
def cycleCount (n k : ℕ) : ℕ :=
  #{S : Finset (Fin (2 * k)) | (n : ℤ) ∣ (S.card : ℤ) - k}

/-- The subsets by their size. -/
theorem cycleCount_eq_sum (n k : ℕ) : cycleCount n k =
    ∑ j ∈ range (2 * k + 1), (2 * k).choose j • if (n : ℤ) ∣ (j : ℤ) - k then 1 else 0 := by
  have h := sum_powerset_apply_card (fun j : ℕ => if (n : ℤ) ∣ (j : ℤ) - k then 1 else 0)
    (x := (univ : Finset (Fin (2 * k))))
  rw [powerset_univ, card_univ, Fintype.card_fin] at h
  rw [cycleCount, card_filter, h]

/-- The number of sequences of `k` steps `s` or `-s` in an abelian group that end at `v`. -/
def stepCount {A : Type*} [AddCommGroup A] [DecidableEq A] (s : A) (k : ℕ) (v : A) : ℕ :=
  ∑ j ∈ range (k + 1), k.choose j • if (2 * j - k : ℤ) • s = v then 1 else 0

section Step

variable {A : Type*} [AddCommGroup A] [DecidableEq A] (s : A)

/-- Without a step the sequence ends at the start. -/
theorem stepCount_zero (v : A) : stepCount s 0 v = if v = 0 then 1 else 0 := by
  simp [stepCount, eq_comm]

/-- The last step of a sequence. -/
theorem stepCount_succ (k : ℕ) (v : A) :
    stepCount s (k + 1) v = stepCount s k (v + s) + stepCount s k (v - s) := by
  rw [stepCount,
    sum_choose_succ_nsmul (fun j _ => if (2 * j - (k + 1 : ℕ) : ℤ) • s = v then 1 else 0)
    k, stepCount, stepCount]
  congr 1 <;> refine sum_congr rfl fun j _ => congrArg _ (if_congr ?_ rfl rfl)
  · rw [← sub_eq_iff_eq_add, sub_eq_add_neg (_ • s), ← sub_one_zsmul]
    push_cast
    rw [show (2 * j - (k + 1) : ℤ) = 2 * j - k - 1 by ring]
  · rw [eq_sub_iff_add_eq, ← add_one_zsmul]
    push_cast
    rw [show (2 * (j + 1) - (k + 1) : ℤ) = 2 * j - k + 1 by ring]

/-- The sequences that end at `-v` are the negatives of those that end at `v`. -/
theorem stepCount_neg (k : ℕ) (v : A) : stepCount s k (-v) = stepCount s k v := by
  induction k generalizing v with
  | zero => simp only [stepCount_zero, neg_eq_zero]
  | succ k ih =>
    rw [stepCount_succ, stepCount_succ, ← ih (v + s), ← ih (v - s), add_comm, neg_add', neg_sub,
      sub_eq_neg_add s v, sub_eq_add_neg (-v) s, add_comm (-v) s]

/-- The closed sequences, when `s` has order `2 n`. -/
theorem stepCount_two_mul {n : ℕ} (hs : ∀ z : ℤ, z • s = 0 ↔ (2 * n : ℤ) ∣ z) (k : ℕ) :
    stepCount s (2 * k) 0 = cycleCount n k := by
  rw [cycleCount_eq_sum, stepCount]
  refine sum_congr rfl fun j _ => congrArg _ (if_congr ?_ rfl rfl)
  rw [hs]
  push_cast
  rw [← mul_sub, mul_dvd_mul_iff_left two_ne_zero]

/-- The walks on a graph whose edges are the steps in an abelian group. -/
theorem walkCount_eq_stepCount {G : PointedGraph A} (hbase : G.base = 0)
    (hadj : ∀ v w, G.adj v w = (if w = v + s then 1 else 0) + if w = v - s then 1 else 0) :
    ∀ k v, G.walkCount k v = stepCount s k v := by
  intro k
  induction k with
  | zero => exact fun v => by rw [walkCount_zero, stepCount_zero, hbase]
  | succ k ih =>
    intro v
    rw [G.walkCount_succ_eq_sum k v {v + s, v - s} fun w hw => by
      rw [hadj] at hw
      rw [mem_insert, mem_singleton]
      by_contra hne
      rw [not_or] at hne
      exact hw (by rw [if_neg hne.1, if_neg hne.2]), stepCount_succ]
    simp only [hadj, mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib, sum_ite_eq', ih,
      mem_insert, mem_singleton, true_or, or_true, if_true]

end Step

/-! ### The cycles and the two-sided path -/

/-- The closed walks on a cycle of even length. -/
theorem walkCount_affineDynkinA {N : ℕ} (k : ℕ) (v : Fin (N + 1)) :
    (affineDynkinA N).walkCount k v = stepCount (A := ZMod (N + 1)) 1 k v := by
  refine walkCount_eq_stepCount (A := ZMod (N + 1)) (G := affineDynkinA N) 1 rfl (fun v w => ?_) k v
  change (if w = v + 1 then 1 else 0) + (if v = w + 1 then 1 else 0) = _
  exact congrArg _ (if_congr (by rw [eq_sub_iff_add_eq, eq_comm]) rfl rfl)

/-- The closed walks on the two-sided path. -/
theorem walkCount_dynkinAInftyInfty (k : ℕ) (v : ℤ) :
    dynkinAInftyInfty.walkCount k v = stepCount 1 k v := by
  refine walkCount_eq_stepCount 1 rfl (fun v w => ?_) k v
  change (SimpleGraph.fromRel fun i j : ℤ => i + 1 = j).adjMatrix ℕ v w = _
  rw [SimpleGraph.adjMatrix_apply]
  simp only [SimpleGraph.fromRel_adj]
  split_ifs <;> omega

/-- The steps on the cycle of length `2 n`. -/
theorem zsmul_one_eq_zero_iff {N : ℕ} (z : ℤ) : z • (1 : ZMod N) = 0 ↔ (N : ℤ) ∣ z := by
  rw [zsmul_one, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- The closed walks at the base of the cycle of length `2 n`. -/
theorem walkCount_affineDynkinA_base {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (affineDynkinA (2 * n - 1)).walkCount (2 * k) (affineDynkinA (2 * n - 1)).base =
      cycleCount n k := by
  rw [walkCount_affineDynkinA]
  refine stepCount_two_mul _ (fun z => ?_) k
  rw [zsmul_one_eq_zero_iff, Nat.sub_add_cancel (by omega)]
  push_cast
  rfl

/-- The closed walks at the base of the two-sided path. -/
theorem walkCount_dynkinAInftyInfty_base (k : ℕ) :
    dynkinAInftyInfty.walkCount (2 * k) dynkinAInftyInfty.base = cycleCount 0 k := by
  rw [walkCount_dynkinAInftyInfty]
  refine stepCount_two_mul _ (fun z => ?_) k
  simp

/-! ### The infinite diagram of type `D` -/

/-- The edges at a vertex of the infinite diagram of type `D` that is not an end. -/
theorem dynkinDInfty_adj (i w : ℕ) (hi : 2 ≤ i) : dynkinDInfty.adj i w =
    (if w = i + 1 then 1 else 0) + (if w = i - 1 then 1 else 0) +
      if w = 0 then (if i = 2 then 1 else 0) else 0 := by
  change (SimpleGraph.fromRel fun i j : ℕ => (i = 0 ∧ j = 2) ∨ (1 ≤ i ∧ i + 1 = j)).adjMatrix ℕ i w
    = _
  rw [SimpleGraph.adjMatrix_apply]
  simp only [SimpleGraph.fromRel_adj]
  split_ifs <;> omega

/-- The edges at an end of the infinite diagram of type `D`. -/
theorem dynkinDInfty_adj_end (i w : ℕ) (hi : i < 2) :
    dynkinDInfty.adj i w = if w = 2 then 1 else 0 := by
  change (SimpleGraph.fromRel fun i j : ℕ => (i = 0 ∧ j = 2) ∨ (1 ≤ i ∧ i + 1 = j)).adjMatrix ℕ i w
    = _
  rw [SimpleGraph.adjMatrix_apply]
  simp only [SimpleGraph.fromRel_adj]
  split_ifs <;> omega

/-- The walks of positive length on the infinite diagram of type `D`. -/
theorem mul_walkCount_dynkinDInfty (k : ℕ) : ∀ v,
    (if v < 2 then 2 else 1) * dynkinDInfty.walkCount (k + 1) v =
      stepCount (1 : ℤ) (k + 1) (v - 1 : ℕ) := by
  induction k with
  | zero =>
    intro v
    rw [zero_add, walkCount_one, dynkinDInfty.adj_comm]
    change _ * dynkinDInfty.adj 0 v = _
    rw [dynkinDInfty_adj_end 0 v (by omega), ← zero_add 1, stepCount_succ, stepCount_zero,
      stepCount_zero]
    split_ifs <;> omega
  | succ k ih =>
    intro v
    rw [stepCount_succ]
    by_cases hv : v < 2
    · rw [dynkinDInfty.walkCount_succ_eq_sum (k + 1) v {2} fun w hw => by
        rw [dynkinDInfty_adj_end v w hv] at hw
        rw [mem_singleton]
        by_contra hne
        exact hw (if_neg hne), sum_singleton, dynkinDInfty_adj_end v 2 hv, if_pos rfl, mul_one,
        if_pos hv, show v - 1 = 0 by omega]
      have h2 := ih 2
      rw [if_neg (lt_irrefl 2), one_mul] at h2
      rw [h2, Nat.cast_zero, zero_add, zero_sub, stepCount_neg, two_mul]
      rfl
    · rw [dynkinDInfty.walkCount_succ_eq_sum (k + 1) v {v + 1, v - 1, 0} fun w hw => by
        rw [dynkinDInfty_adj v w (by omega)] at hw
        simp only [mem_insert, mem_singleton]
        by_contra hne
        simp only [not_or] at hne
        exact hw (by rw [if_neg hne.1, if_neg hne.2.1, if_neg hne.2.2]), if_neg hv, one_mul]
      simp only [dynkinDInfty_adj v _ (show 2 ≤ v by omega), mul_add, mul_ite, mul_one, mul_zero,
        sum_add_distrib, sum_ite_eq', mem_insert, mem_singleton, true_or, or_true, if_true]
      have h1 := ih (v + 1)
      have h2 := ih (v - 1)
      have h3 := ih 0
      rw [if_neg (by omega), one_mul] at h1
      rw [h1, add_assoc]
      congr 1
      · congr 1
        omega
      · rw [show ((v - 1 : ℕ) : ℤ) - 1 = ((v - 1 - 1 : ℕ) : ℤ) by omega, ← h2]
        by_cases hv2 : v = 2
        · subst hv2
          have h4 := ih 1
          rw [if_pos (by omega)] at h3 h4
          rw [if_pos rfl, if_pos (by omega)]
          have : dynkinDInfty.walkCount (k + 1) 0 = dynkinDInfty.walkCount (k + 1) 1 := by
            have := h3.trans h4.symm
            omega
          rw [this]
          change _ = 2 * dynkinDInfty.walkCount (k + 1) 1
          ring
        · rw [if_neg hv2, if_neg (by omega), one_mul, add_zero]

/-- The closed walks at the base of the infinite diagram of type `D`. -/
theorem walkCount_dynkinDInfty_base {k : ℕ} (hk : 1 ≤ k) :
    2 * dynkinDInfty.walkCount (2 * k) dynkinDInfty.base = cycleCount 0 k := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  have h := mul_walkCount_dynkinDInfty (2 * l + 1) 0
  rw [if_pos (by omega)] at h
  exact h.trans (stepCount_two_mul _ (fun z => by simp) (l + 1))

/-! ### The extended diagrams of type `D` -/

/-- The number of edges in an extended diagram of type `D`. -/
theorem affineDynkinD_adj {n : ℕ} (v w : Fin (n + 1)) : (affineDynkinD n).adj v w =
    if v.val ≠ w.val ∧ (((v.val + 1 = w.val ∧ w.val + 1 < n) ∨ (v.val + 3 = n ∧ w.val + 1 = n) ∨
      (v.val = 1 ∧ w.val = n)) ∨ ((w.val + 1 = v.val ∧ v.val + 1 < n) ∨
        (w.val + 3 = n ∧ v.val + 1 = n) ∨ (w.val = 1 ∧ v.val = n))) then 1 else 0 := by
  refine (SimpleGraph.adjMatrix_apply _ _ _).trans (if_congr ?_ rfl rfl)
  rw [SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff]

section

variable {m : ℕ} (hm : 2 ≤ m)

include hm

/-- The edges at an end of an extended diagram of type `D`. -/
theorem affineDynkinD_adj_end {v : Fin (m + 2 + 1)} (hv : v.val = 0 ∨ m ≤ v.val)
    (w : Fin (m + 2 + 1)) : (affineDynkinD (m + 2)).adj v w =
      if w = ⟨if v.val = 0 ∨ v.val = m + 2 then 1 else m - 1, by split_ifs <;> omega⟩ then 1
        else 0 := by
  rw [affineDynkinD_adj]
  refine if_congr ?_ rfl rfl
  have := v.isLt
  have := w.isLt
  rw [Fin.ext_iff]
  dsimp only
  split_ifs <;> omega

/-- The edges at a vertex of an extended diagram of type `D` that is not an end. -/
theorem affineDynkinD_adj_inner {v : Fin (m + 2 + 1)} (hv : 1 ≤ v.val) (hv' : v.val < m)
    (w : Fin (m + 2 + 1)) : (affineDynkinD (m + 2)).adj v w =
      (if w = ⟨v.val - 1, by omega⟩ then 1 else 0) + (if w = ⟨v.val + 1, by omega⟩ then 1 else 0) +
        (if w = ⟨m + 2, by omega⟩ then (if v.val = 1 then 1 else 0) else 0) +
          if w = ⟨m + 1, by omega⟩ then (if v.val + 1 = m then 1 else 0) else 0 := by
  rw [affineDynkinD_adj]
  have := w.isLt
  simp only [Fin.ext_iff]
  generalize v.val = a at *
  generalize w.val = b at *
  split_ifs <;> omega

/-- The walks of positive length on an extended diagram of type `D`. -/
theorem walkCount_affineDynkinD (k : ℕ) : ∀ v : Fin (m + 2 + 1),
    (if v.val = 0 ∨ m ≤ v.val then 2 else 1) * (affineDynkinD (m + 2)).walkCount (k + 1) v =
      stepCount (1 : ZMod (2 * m)) (k + 1)
        ((if v.val ≤ m then v.val else if v.val = m + 1 then m else 0 : ℕ) : ℤ) := by
  -- the steps on the cycle as a function of an integer
  set h : ℕ → ℤ → ℕ := fun j z => stepCount (1 : ZMod (2 * m)) j z with hdef
  have hsucc : ∀ j z, h (j + 1) z = h j (z + 1) + h j (z - 1) := fun j z => by
    simp only [hdef, stepCount_succ, Int.cast_add, Int.cast_sub, Int.cast_one]
  have hneg : ∀ j z, h j (-z) = h j z := fun j z => by
    simp only [hdef, Int.cast_neg, stepCount_neg]
  have hm1 : ∀ j, h j (m + 1) = h j (m - 1) := fun j => by
    rw [← hneg j (m - 1)]
    have h0 : ((2 * m : ℕ) : ZMod (2 * m)) = 0 := ZMod.natCast_self _
    simp only [hdef]
    congr 1
    push_cast at h0 ⊢
    linear_combination h0
  change ∀ v : Fin (m + 2 + 1), _ = h (k + 1) _
  induction k with
  | zero =>
    intro v
    have h0 : ∀ z : ℤ, h 0 z = if ((2 * m : ℕ) : ℤ) ∣ z then 1 else 0 := fun z => by
      simp only [hdef, stepCount_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [hsucc, h0, h0, show (affineDynkinD (m + 2)).walkCount (0 + 1) v = _ from
      walkCount_one _ v, PointedGraph.adj_comm]
    change _ * (affineDynkinD (m + 2)).adj ⟨0, by omega⟩ v = _
    have hdvd : ∀ z : ℤ, -1 ≤ z → z ≤ m + 1 → (((2 * m : ℕ) : ℤ) ∣ z ↔ z = 0) := fun z h1 h2 =>
      ⟨fun hz => Int.eq_zero_of_abs_lt_dvd hz (by rw [abs_lt]; omega), fun hz => hz ▸ dvd_zero _⟩
    have hv := v.isLt
    rw [affineDynkinD_adj_end hm (.inl rfl), if_congr (hdvd _ ?_ ?_) rfl rfl,
      if_congr (hdvd _ ?_ ?_) rfl rfl, if_congr Fin.ext_iff rfl rfl]
    · dsimp only
      split_ifs <;> omega
    all_goals split_ifs <;> omega
  | succ k ih =>
    intro v
    have hend : ∀ w : Fin (m + 2 + 1), v.val = 0 ∨ m ≤ v.val →
        w.val = (if v.val = 0 ∨ v.val = m + 2 then 1 else m - 1) →
        (affineDynkinD (m + 2)).walkCount (k + 1 + 1) v =
          (affineDynkinD (m + 2)).walkCount (k + 1) w := fun w hv hw => by
      have hadj : ∀ x, (affineDynkinD (m + 2)).adj v x = if x = w then 1 else 0 := fun x =>
        (affineDynkinD_adj_end hm hv x).trans
          (if_congr (by rw [Fin.ext_iff, Fin.ext_iff, hw]) rfl rfl)
      rw [(affineDynkinD (m + 2)).walkCount_succ_eq_sum (k + 1) v {w} fun x hx => by
        rw [hadj] at hx
        rw [mem_singleton]
        by_contra hne
        exact hx (if_neg hne), sum_singleton, hadj, if_pos rfl, mul_one]
    have hlt := v.isLt
    rw [hsucc]
    by_cases hv : v.val = 0 ∨ m ≤ v.val
    · rw [if_pos hv]
      by_cases h0 : v.val = 0 ∨ v.val = m + 2
      · have h1 := ih ⟨1, by omega⟩
        rw [if_neg (by dsimp only; omega), one_mul, if_pos (by dsimp only; omega)] at h1
        rw [hend ⟨1, by omega⟩ hv (if_pos h0).symm, h1,
          show (if v.val ≤ m then v.val else if v.val = m + 1 then m else 0) = 0 by
            split_ifs <;> omega]
        rw [Nat.cast_zero, zero_add, zero_sub, hneg, two_mul]
        rfl
      · have h1 := ih ⟨m - 1, by omega⟩
        rw [if_neg (by dsimp only; omega), one_mul, if_pos (by dsimp only; omega)] at h1
        rw [hend ⟨m - 1, by omega⟩ hv (if_neg h0).symm, h1,
          show (if v.val ≤ m then v.val else if v.val = m + 1 then m else 0) = m by
            split_ifs <;> omega, hm1, two_mul, Nat.cast_sub (by omega)]
        rfl
    · rw [if_neg hv, one_mul, if_pos (by omega)]
      rw [(affineDynkinD (m + 2)).walkCount_succ_eq_sum (k + 1) v univ fun x _ => mem_univ x]
      simp only [affineDynkinD_adj_inner hm (show 1 ≤ v.val by omega) (show v.val < m by omega),
        mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
      have hleft : (affineDynkinD (m + 2)).walkCount (k + 1) ⟨v.val - 1, by omega⟩ +
          (if v.val = 1 then (affineDynkinD (m + 2)).walkCount (k + 1) ⟨m + 2, by omega⟩ else 0) =
            h (k + 1) (v.val - 1) := by
        have h1 := ih ⟨v.val - 1, by omega⟩
        have e : ((v.val - 1 : ℕ) : ℤ) = v.val - 1 := by omega
        rw [if_pos (c := (v.val - 1 ≤ m)) (by omega), e] at h1
        by_cases h2 : v.val = 1
        · have h4 := ih ⟨m + 2, by omega⟩
          rw [if_pos (by dsimp only; omega), if_neg (by dsimp only; omega),
            if_neg (by dsimp only; omega), show ((0 : ℕ) : ℤ) = v.val - 1 by omega] at h4
          rw [if_pos (by dsimp only; omega)] at h1
          rw [if_pos h2]
          omega
        · rw [if_neg (by dsimp only; omega), one_mul] at h1
          rw [if_neg h2, add_zero, h1]
      have hright : (affineDynkinD (m + 2)).walkCount (k + 1) ⟨v.val + 1, by omega⟩ +
          (if v.val + 1 = m then (affineDynkinD (m + 2)).walkCount (k + 1) ⟨m + 1, by omega⟩
            else 0) = h (k + 1) (v.val + 1) := by
        have h1 := ih ⟨v.val + 1, by omega⟩
        rw [if_pos (c := (v.val + 1 ≤ m)) (by omega), Nat.cast_add, Nat.cast_one] at h1
        by_cases h2 : v.val + 1 = m
        · have h4 := ih ⟨m + 1, by omega⟩
          rw [if_pos (by dsimp only; omega), if_neg (by dsimp only; omega),
            if_pos (by dsimp only), show ((m : ℕ) : ℤ) = v.val + 1 by omega] at h4
          rw [if_pos (by dsimp only; omega)] at h1
          rw [if_pos h2]
          omega
        · rw [if_neg (by dsimp only; omega), one_mul] at h1
          rw [if_neg h2, add_zero, h1]
      rw [← hleft, ← hright]
      ring

/-- The closed walks at the base of an extended diagram of type `D`. -/
theorem walkCount_affineDynkinD_base {k : ℕ} (hk : 1 ≤ k) :
    2 * (affineDynkinD (m + 2)).walkCount (2 * k) (affineDynkinD (m + 2)).base =
      cycleCount m k := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  have h := walkCount_affineDynkinD hm (2 * l + 1) 0
  rw [if_pos (.inl rfl)] at h
  refine h.trans ?_
  rw [show ((if (0 : Fin (m + 2 + 1)).val ≤ m then (0 : Fin (m + 2 + 1)).val else
    if (0 : Fin (m + 2 + 1)).val = m + 1 then m else 0 : ℕ) : ℤ) = 0 by simp, Int.cast_zero]
  exact stepCount_two_mul _ (fun z => by rw [zsmul_one_eq_zero_iff]; push_cast; rfl) (l + 1)

end

/-! ### The length of the cycle from the numbers -/

/-- As long as a walk cannot go around the cycle, it ends at its start when it has as many steps to
the left as to the right. -/
theorem cycleCount_of_lt {n k : ℕ} (h : n = 0 ∨ k < n) : cycleCount n k = k.centralBinom := by
  rw [cycleCount_eq_sum, sum_eq_single k (fun j hj hjk => ?_) fun hk =>
    absurd (mem_range.2 (by omega)) hk, if_pos (by simp), smul_eq_mul, mul_one, Nat.centralBinom]
  rw [if_neg, smul_zero]
  intro hdvd
  have hj' := mem_range.1 hj
  refine hjk ?_
  have h0 : (j : ℤ) - k = 0 := by
    rcases h with rfl | h
    · exact zero_dvd_iff.1 hdvd
    · exact Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; omega)
  omega

/-- The walks with as many steps to the left as to the right are closed. -/
theorem centralBinom_le_cycleCount (n k : ℕ) : k.centralBinom ≤ cycleCount n k := by
  rw [cycleCount_eq_sum, Nat.centralBinom]
  refine le_trans (le_of_eq ?_)
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (show k < 2 * k + 1 by omega)))
  rw [if_pos (by simp), smul_eq_mul, mul_one]

/-- There are closed walks around the cycle. -/
theorem centralBinom_lt_cycleCount {n : ℕ} (hn : 1 ≤ n) : n.centralBinom < cycleCount n n := by
  rw [cycleCount_eq_sum]
  refine lt_of_lt_of_le ?_ (sum_le_sum_of_subset (s := {0, n}) fun j hj => ?_)
  · rw [sum_pair (by omega), if_pos (by simp), if_pos (by simp), smul_eq_mul, smul_eq_mul,
      Nat.choose_zero_right, mul_one, mul_one, Nat.centralBinom]
    omega
  · rw [mem_insert, mem_singleton] at hj
    rw [mem_range]
    omega

/-- The length of the cycle is fixed by the numbers of closed walks. -/
theorem eq_of_cycleCount_eq {m n : ℕ} (h : ∀ k, 1 ≤ k → cycleCount m k = cycleCount n k) :
    m = n := by
  have key : ∀ {m n : ℕ}, (∀ k, 1 ≤ k → cycleCount m k = cycleCount n k) → 1 ≤ m →
      (n = 0 ∨ m < n) → False := fun {m n} h hm hn => by
    have h1 := centralBinom_lt_cycleCount hm
    rw [h m hm, cycleCount_of_lt hn] at h1
    exact lt_irrefl _ h1
  by_contra hne
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact key (fun k hk => (h k hk).symm) (Nat.pos_of_ne_zero (Ne.symm hne)) (.inl rfl)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact key h hm (.inl rfl)
    · rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact key h hm (.inr hlt)
      · exact key (fun k hk => (h k hk).symm) hn (.inr hlt)

end FurtherTheorems.IndexFour
