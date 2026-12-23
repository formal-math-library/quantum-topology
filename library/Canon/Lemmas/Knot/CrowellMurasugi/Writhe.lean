/-
The writhe of the climbing choice does not depend on the one-circle smoothing.
-/
import Canon.Lemmas.Knot.CrowellMurasugi.State
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Linarith

/-!
# The writhe of the climbing choice

Let the smoothings of `S` and `S'` both be one closed curve.  Then the writhes of the climbing
choices of over strands along the two curves are equal
(`Knot.CrowellMurasugi.climbingWrithe_eq`).  The step exchanges two interlaced crossings `x`, `y`:
on the curve split at `y` the flow of one loop has a potential, whose change along the loop split
at `x` counts the crossings at which the order of the two visits is reversed.
-/

open Finset

namespace Knot.CrowellMurasugi

/-- The order of the times on the curve in which the stretches `(i, j]` and `(k, l]` have changed
places. -/
def reorder (i j k l t : ℕ) : ℕ :=
  if t ≤ i ∨ l < t then t else if t ≤ j then t + (l - j)
  else if t ≤ k then t - j + (i + (l - k)) else t - k + i

/-- The count at a crossing whose visits have the times `p` (east) and `q` (north). -/
theorem reorder_pair {i j k l p q : ℕ} (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hp : p ≠ i ∧ p ≠ j ∧ p ≠ k ∧ p ≠ l) (hq : q ≠ i ∧ q ≠ j ∧ q ≠ k ∧ q ≠ l) (_hpq : p ≠ q) :
    (if reorder i j k l q < reorder i j k l p then (1 : ℤ) else -1) - (if q < p then 1 else -1) =
      2 * ((if (i < p ∧ p ≤ k) ∧ (j < q ∧ q ≤ l) then 1 else 0) -
        (if (i < q ∧ q ≤ k) ∧ (j < p ∧ p ≤ l) then 1 else 0)) := by
  obtain ⟨hpi, hpj, hpk, hpl⟩ := hp
  obtain ⟨hqi, hqj, hqk, hql⟩ := hq
  unfold reorder
  split_ifs <;> omega

/-- The count of `Knot.CrowellMurasugi.reorder_pair` as rational numbers. -/
theorem reorder_pair_rat {i j k l p q : ℕ} (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hp : p ≠ i ∧ p ≠ j ∧ p ≠ k ∧ p ≠ l) (hq : q ≠ i ∧ q ≠ j ∧ q ≠ k ∧ q ≠ l) (hpq : p ≠ q) :
    (((if reorder i j k l q < reorder i j k l p then 1 else -1 : ℤ)) : ℚ) -
        ((if q < p then 1 else -1 : ℤ) : ℚ) -
      2 * ((if i < p ∧ p ≤ k then (if j < q ∧ q ≤ l then (1 : ℚ) else 0) else 0) +
        (if i < q ∧ q ≤ k then -(if j < p ∧ p ≤ l then (1 : ℚ) else 0) else 0)) = 0 := by
  rw [← Int.cast_sub, reorder_pair hij hjk hkl hp hq hpq]
  by_cases hP : i < p ∧ p ≤ k <;> by_cases hQ : i < q ∧ q ≤ k <;>
    by_cases hP' : j < p ∧ p ≤ l <;> by_cases hQ' : j < q ∧ q ≤ l <;> simp [hP, hQ, hP', hQ']

variable {X : Type*} [DecidableEq X] [Fintype X] {σ : Equiv.Perm (X × Bool)} {S S' : Finset X}
  {v₀ : X × Bool} {T : X × Bool → ℕ}

/-- The term of a crossing in the writhe of the climbing choice. -/
def climbingTerm (S : Finset X) (T : X × Bool → ℕ) (z : X) : ℤ :=
  if z ∈ S then 0 else lowerSign (z, decide (T (z, true) < T (z, false)))

/-- The writhe is the sum of the terms of all crossings. -/
theorem climbingWrithe_eq_sum (S : Finset X) (T : X × Bool → ℕ) :
    climbingWrithe S T = ∑ z, climbingTerm S T z := by
  rw [climbingWrithe, Finset.compl_eq_univ_sdiff, ← Finset.sum_filter_add_sum_filter_not univ
    (· ∈ S) (climbingTerm S T), Finset.sum_eq_zero (s := univ.filter (· ∈ S))
    fun z hz => by simp [climbingTerm, (Finset.mem_filter.1 hz).2], zero_add,
    show univ \ S = univ.filter (fun z => z ∉ S) by ext; simp]
  exact Finset.sum_congr rfl fun z hz => by simp [climbingTerm, (Finset.mem_filter.1 hz).2]

omit [Fintype X] in
/-- The visit at which a crossing is met first gives its term. -/
theorem climbingTerm_eq {z : X} {b : Bool} (hT : T (z, b) < T (z, !b)) :
    climbingTerm S T z = if z ∈ S then 0 else lowerSign (z, b) := by
  unfold climbingTerm
  congr 2
  cases b <;> simp only [Bool.not_false, Bool.not_true] at hT <;> simp [hT, hT.le]

omit [Fintype X] in
/-- Exchanging a crossing in or out of the smoothed set exchanges the successors of its visits. -/
theorem succ_of_toggle {v : X × Bool} (h : v.1 ∈ S' ↔ v.1 ∉ S) :
    succ σ S' v = succ σ S (v.1, !v.2) := by
  by_cases hv : v.1 ∈ S
  · rw [succ_of_notMem fun hc => h.1 hc hv, succ_of_mem (v := (v.1, !v.2)) hv, Bool.not_not]
  · rw [succ_of_mem (h.2 hv), succ_of_notMem (v := (v.1, !v.2)) hv]

/-- The sum along a tour of the steps of a function is the difference at the two ends. -/
theorem IsTour.sum_filter_sub {M : Type*} [AddCommGroup M] (h : IsTour σ S v₀ T)
    (L : X × Bool → M) {u u' : X × Bool} (huu : T u ≤ T u') :
    ∑ v : X × Bool with T u < T v ∧ T v ≤ T u', (L (succ σ S v) - L v) =
      L (succ σ S u') - L (succ σ S u) := by
  classical
  set w : ℕ → X × Bool := fun t => (succ σ S)^[t] v₀
  have hw : ∀ v, w (T v) = v := fun v => h.injective (h.iterate (h.lt_card v))
  have hnext : ∀ v, w (T v + 1) = succ σ S v := fun v => by
    show (succ σ S)^[T v + 1] v₀ = _
    rw [Function.iterate_succ_apply']
    exact congrArg _ (hw v)
  have hu' := h.lt_card u'
  rw [← hnext u', ← hnext u, ← Finset.sum_Ico_sub (fun t => L (w t)) (by omega)]
  refine Finset.sum_nbij' T w (fun v hv => ?_) (fun t ht => ?_) (fun v _ => hw v)
    (fun t ht => ?_) (fun v _ => by rw [hnext, hw])
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hv ⊢
    omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico, w] at ht ⊢
    rw [h.iterate (by omega)]
    omega
  · simp only [Finset.mem_Ico] at ht
    exact h.iterate (by omega)

omit [Fintype X] in
/-- The steps of a potential of a flow at a crossing. -/
theorem potential_step {Z L : X × Bool → ℚ}
    (hL : ∀ z, L (σ (z, true)) = L (z, false) ∧ L (z, true) = L (z, false) + Z (z, false) ∧
      L (σ (z, false)) = L (z, false) + Z (σ (z, true))) (z : X) :
    L (succ σ S (z, false)) - L (z, false) =
        (if z ∈ S then 0 else Z (succ σ S (z, true))) ∧
      L (succ σ S (z, true)) - L (z, true) =
        (if z ∈ S then Z (succ σ S (z, false)) - Z (z, false) else -Z (z, false)) := by
  obtain ⟨e1, e2, e3⟩ := hL z
  by_cases hz : z ∈ S
  · rw [succ_of_mem (v := (z, false)) hz, succ_of_mem (v := (z, true)) hz, if_pos hz, if_pos hz]
    simp only [Bool.not_false, Bool.not_true]
    constructor <;> linarith
  · rw [succ_of_notMem (v := (z, false)) hz, succ_of_notMem (v := (z, true)) hz, if_neg hz,
      if_neg hz]
    constructor <;> linarith

section Exchange

variable {x y : X} {b q : Bool}

/-- The visits of a crossing other than `x`, `y` avoid the four times. -/
theorem IsTour.time_ne (h : IsTour σ S v₀ T) {v : X × Bool} (hx : v.1 ≠ x) (hy : v.1 ≠ y) :
    T v ≠ T (x, b) ∧ T v ≠ T (y, q) ∧ T v ≠ T (x, !b) ∧ T v ≠ T (y, !q) :=
  ⟨fun e => hx (by rw [h.injective e]), fun e => hy (by rw [h.injective e]),
    fun e => hx (by rw [h.injective e]), fun e => hy (by rw [h.injective e])⟩

/-- The tour of the smoothing in which two interlaced crossings are exchanged. -/
theorem IsTour.reorder (h : IsTour σ S v₀ T) (h₁ : T (x, b) < T (y, q))
    (h₂ : T (y, q) < T (x, !b)) (h₃ : T (x, !b) < T (y, !q))
    (hS' : ∀ z, z ∈ S' ↔ if z = x ∨ z = y then z ∉ S else z ∈ S) :
    IsTour σ S' v₀ fun v =>
      CrowellMurasugi.reorder (T (x, b)) (T (y, q)) (T (x, !b)) (T (y, !q)) (T v) := by
  set N := Fintype.card (X × Bool) with hN
  have hlN := h.lt_card (y, !q)
  have hsucc : ∀ v, T (succ σ S v) = if T v + 1 = N then 0 else T v + 1 := h.next_eq
  refine ⟨?_, fun v w e => h.injective ?_, fun v => ?_, fun v hv => ?_⟩
  · simp [CrowellMurasugi.reorder, h.zero]
  · have := h.lt_card v
    have := h.lt_card w
    simp only [CrowellMurasugi.reorder] at e
    split_ifs at e <;> omega
  · have := h.lt_card v
    simp only [CrowellMurasugi.reorder]
    split_ifs <;> omega
  · have hlt := h.lt_card v
    have hv0 : ∀ u, succ σ S' v = u → T u ≠ 0 := fun u e hu => hv (e.trans
      (h.injective (hu.trans h.zero.symm)))
    by_cases hxy' : v.1 = x ∨ v.1 = y
    · have he : succ σ S' v = succ σ S (v.1, !v.2) :=
        succ_of_toggle (by simpa [hxy'] using hS' v.1)
      have h0 := hv0 _ he
      rw [hsucc] at h0
      simp only [he, hsucc, CrowellMurasugi.reorder]
      obtain ⟨z, c⟩ := v
      rcases hxy' with hz | hz <;> simp only at hz h0 hlt ⊢ <;> subst hz
      · rcases Bool.eq_or_eq_not c b with rfl | rfl
        · split_ifs at * <;> omega
        · simp only [Bool.not_not] at *
          split_ifs at * <;> omega
      · rcases Bool.eq_or_eq_not c q with rfl | rfl
        · split_ifs at * <;> omega
        · simp only [Bool.not_not] at *
          split_ifs at * <;> omega
    · push Not at hxy'
      have he : succ σ S' v = succ σ S v :=
        succ_congr (by simpa [hxy'.1, hxy'.2] using hS' v.1)
      have h0 := hv0 _ he
      rw [hsucc] at h0
      obtain ⟨_, _, _, _⟩ := h.time_ne (b := b) (q := q) hxy'.1 hxy'.2
      simp only [he, hsucc, CrowellMurasugi.reorder]
      split_ifs at * <;> omega

/-- The flow of the loop that is split off at the crossing `y`. -/
def loopFlow (T : X × Bool → ℕ) (y : X) (q : Bool) (v : X × Bool) : ℚ :=
  if T (y, q) < T v ∧ T v ≤ T (y, !q) then 1 else 0

/-- Away from `y` the flow of the loop follows the curve. -/
theorem IsTour.loopFlow_succ (h : IsTour σ S v₀ T) (hq : T (y, q) < T (y, !q)) {v : X × Bool}
    (hy : v.1 ≠ y) : loopFlow T y q (succ σ S v) = loopFlow T y q v := by
  have h1 : T v ≠ T (y, q) := fun e => hy (by rw [h.injective e])
  have h2 : T v ≠ T (y, !q) := fun e => hy (by rw [h.injective e])
  have := h.lt_card v
  have := h.lt_card (y, !q)
  unfold loopFlow
  rw [h.next_eq]
  congr 1
  apply propext
  split_ifs <;> omega

/-- The flow of the loop just after the two visits of `y`. -/
theorem IsTour.loopFlow_succ_self (h : IsTour σ S v₀ T) (hq : T (y, q) < T (y, !q)) :
    loopFlow T y q (succ σ S (y, q)) = 1 ∧ loopFlow T y q (succ σ S (y, !q)) = 0 ∧
      loopFlow T y q (y, q) = 0 ∧ loopFlow T y q (y, !q) = 1 := by
  have := h.lt_card (y, !q)
  unfold loopFlow
  simp only [h.next_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> first | rfl | omega

/-- The flow of the loop is conserved at every crossing. -/
theorem IsTour.loopFlow_cons (h : IsTour σ S v₀ T) (hq : T (y, q) < T (y, !q)) (z : X) :
    loopFlow T y q (z, false) + loopFlow T y q (z, true) =
      loopFlow T y q (σ (z, false)) + loopFlow T y q (σ (z, true)) := by
  have h1 : loopFlow T y q (succ σ S (z, false)) + loopFlow T y q (succ σ S (z, true)) =
      loopFlow T y q (σ (z, false)) + loopFlow T y q (σ (z, true)) := by
    by_cases hz : z ∈ S
    · rw [succ_of_mem (v := (z, false)) hz, succ_of_mem (v := (z, true)) hz]
      simp only [Bool.not_false, Bool.not_true]
      ring
    · rw [succ_of_notMem (v := (z, false)) hz, succ_of_notMem (v := (z, true)) hz]
  rw [← h1]
  rcases eq_or_ne z y with rfl | hzy
  · obtain ⟨e1, e2, e3, e4⟩ := h.loopFlow_succ_self hq
    cases q <;> simp only [Bool.not_false, Bool.not_true] at e2 e4 <;>
      rw [e1, e2, e3, e4] <;> norm_num
  · rw [h.loopFlow_succ hq (v := (z, false)) hzy, h.loopFlow_succ hq (v := (z, true)) hzy]

variable {L : X × Bool → ℚ}

/-- The change of the potential of the loop along the loop split off at `x`, by crossings. -/
def loopChange (σ : Equiv.Perm (X × Bool)) (S : Finset X) (T : X × Bool → ℕ) (x : X) (b : Bool)
    (L : X × Bool → ℚ) (z : X) : ℚ :=
  (if T (x, b) < T (z, false) ∧ T (z, false) ≤ T (x, !b) then
      L (succ σ S (z, false)) - L (z, false) else 0) +
    (if T (x, b) < T (z, true) ∧ T (z, true) ≤ T (x, !b) then
      L (succ σ S (z, true)) - L (z, true) else 0)

variable (h : IsTour σ S v₀ T) (h₁ : T (x, b) < T (y, q)) (h₂ : T (y, q) < T (x, !b))
  (h₃ : T (x, !b) < T (y, !q))
  (hS' : ∀ z, z ∈ S' ↔ if z = x ∨ z = y then z ∉ S else z ∈ S)
  (hL : ∀ z, L (σ (z, true)) = L (z, false) ∧
    L (z, true) = L (z, false) + loopFlow T y q (z, false) ∧
    L (σ (z, false)) = L (z, false) + loopFlow T y q (σ (z, true)))

include h h₁ h₂ h₃ hS' hL

/-- At a crossing other than `x` and `y` the writhe changes by twice the change of the
potential. -/
theorem IsTour.climbingTerm_change {z : X} (hzx : z ≠ x) (hzy : z ≠ y) :
    let T' : X × Bool → ℕ := fun v =>
      CrowellMurasugi.reorder (T (x, b)) (T (y, q)) (T (x, !b)) (T (y, !q)) (T v)
    (climbingTerm S' T' z : ℚ) - climbingTerm S T z - 2 * loopChange σ S T x b L z = 0 := by
  intro T'
  have hzS : z ∈ S' ↔ z ∈ S := by simpa [hzx, hzy] using hS' z
  have hq : T (y, q) < T (y, !q) := by omega
  obtain ⟨e1, e2⟩ := potential_step (S := S) hL z
  rw [h.loopFlow_succ hq (v := (z, false)) hzy, sub_self] at e2
  rw [h.loopFlow_succ hq (v := (z, true)) hzy] at e1
  by_cases hz : z ∈ S
  · simp only [if_pos hz] at e1 e2
    simp [climbingTerm, hzS, hz, loopChange, e1, e2]
  · simp only [if_neg hz] at e1 e2
    have hls : ∀ (P : Prop) [Decidable P], lowerSign (z, decide P) = if P then 1 else -1 :=
      fun P _ => by by_cases hP : P <;> simp [lowerSign, hP]
    simp only [climbingTerm, hzS, if_neg hz]
    rw [hls, hls]
    simp only [loopChange, e1, e2, loopFlow]
    exact reorder_pair_rat h₁ h₂ h₃ (h.time_ne hzx hzy) (h.time_ne hzx hzy)
      fun e => by simpa using h.injective e

/-- The potential changes along the loop split off at `x` as the sign of `x` prescribes. -/
theorem IsTour.potential_at_first :
    2 * (L (succ σ S (x, !b)) - L (succ σ S (x, b))) =
      -1 + (if x ∈ S then -1 else 1) * (lowerSign (x, b) : ℚ) := by
  have hq : T (y, q) < T (y, !q) := by omega
  have hxy : x ≠ y := by
    rintro rfl
    rcases Bool.eq_or_eq_not q b with rfl | rfl <;> omega
  have hZi : loopFlow T y q (x, b) = 0 := if_neg (by omega)
  have hZk : loopFlow T y q (x, !b) = 1 := if_pos (by omega)
  have hb : ∀ c, loopFlow T y q (succ σ S (x, c)) = loopFlow T y q (x, c) := fun c =>
    h.loopFlow_succ hq hxy
  obtain ⟨e1, -, e3⟩ := hL x
  by_cases hx : x ∈ S
  · have h4 := hb false
    rw [succ_of_mem (v := (x, false)) hx] at h4
    simp only [Bool.not_false] at h4
    cases b <;> simp only [Bool.not_false, Bool.not_true] at * <;>
      simp [succ_of_mem (v := (x, false)) hx, succ_of_mem (v := (x, true)) hx, lowerSign, hx] <;>
      linarith
  · have h4 := hb true
    rw [succ_of_notMem (v := (x, true)) hx] at h4
    cases b <;> simp only [Bool.not_false, Bool.not_true] at * <;>
      simp [succ_of_notMem (v := (x, false)) hx, succ_of_notMem (v := (x, true)) hx, lowerSign,
        hx] <;> linarith

/-- The terms of the two crossings that are exchanged. -/
theorem IsTour.climbingTerm_exchanged :
    let T' : X × Bool → ℕ := fun v =>
      CrowellMurasugi.reorder (T (x, b)) (T (y, q)) (T (x, !b)) (T (y, !q)) (T v)
    climbingTerm S' T' x - climbingTerm S T x = (if x ∈ S then 1 else -1) * lowerSign (x, b) ∧
      climbingTerm S' T' y - climbingTerm S T y = -lowerSign (y, q) ∧
      loopChange σ S T x b L x = 0 ∧
      2 * loopChange σ S T x b L y = -(lowerSign (y, q) : ℚ) - 1 := by
  intro T'
  have hq : T (y, q) < T (y, !q) := by omega
  have hxy : x ≠ y := by
    rintro rfl
    rcases Bool.eq_or_eq_not q b with rfl | rfl <;> omega
  have hxS : x ∈ S' ↔ x ∉ S := by simpa using hS' x
  have hyS : y ∈ S' ↔ y ∉ S := by simpa using hS' y
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [climbingTerm_eq (b := b) (T := T'), climbingTerm_eq (b := b) (T := T) (by omega)]
    · by_cases hx : x ∈ S <;> simp [hxS, hx]
    · simp only [T', CrowellMurasugi.reorder]
      split_ifs <;> omega
  · rw [climbingTerm_eq (b := !q) (T := T'), climbingTerm_eq (b := q) (T := T) (by omega)]
    · by_cases hy : y ∈ S <;> cases q <;> simp [hyS, hy, lowerSign]
    · simp only [T', Bool.not_not, CrowellMurasugi.reorder]
      split_ifs <;> omega
  · obtain ⟨e1, e2⟩ := potential_step (S := S) hL x
    rw [h.loopFlow_succ hq (v := (x, false)) hxy, sub_self] at e2
    rw [h.loopFlow_succ hq (v := (x, true)) hxy] at e1
    have hZi : loopFlow T y q (x, b) = 0 := if_neg (by omega)
    simp only [loopChange, e1, e2]
    cases b <;> simp only [Bool.not_false, Bool.not_true] at * <;> simp [hZi]
  · obtain ⟨e1, e2⟩ := potential_step (S := S) hL y
    obtain ⟨s1, s2, s3, s4⟩ := h.loopFlow_succ_self hq
    simp only [loopChange, e1, e2]
    cases q <;> simp only [Bool.not_false, Bool.not_true] at * <;> split_ifs <;>
      first | omega | (simp [*, lowerSign]; done) | (simp [*, lowerSign]; norm_num)

end Exchange

/-- **Exchanging two interlaced crossings.**  The tour of the new smoothing runs through the
stretches of the old one in the new order, and the writhe of the climbing choice is the same. -/
theorem IsTour.exists_tour_of_interlaced (hflat : IsFlat σ) (h : IsTour σ S v₀ T) {x y : X}
    {b q : Bool} (h₁ : T (x, b) < T (y, q)) (h₂ : T (y, q) < T (x, !b))
    (h₃ : T (x, !b) < T (y, !q))
    (hS' : ∀ z, z ∈ S' ↔ if z = x ∨ z = y then z ∉ S else z ∈ S) :
    ∃ T', IsTour σ S' v₀ T' ∧ climbingWrithe S' T' = climbingWrithe S T := by
  have hq : T (y, q) < T (y, !q) := by omega
  have hxy : x ≠ y := by
    rintro rfl
    rcases Bool.eq_or_eq_not q b with rfl | rfl <;> omega
  set T' : X × Bool → ℕ := fun v =>
    CrowellMurasugi.reorder (T (x, b)) (T (y, q)) (T (x, !b)) (T (y, !q)) (T v)
  refine ⟨T', h.reorder h₁ h₂ h₃ hS', ?_⟩
  obtain ⟨L, hL⟩ := hflat (loopFlow T y q) (h.loopFlow_cons hq)
  have htel : ∑ z, loopChange σ S T x b L z =
      L (succ σ S (x, !b)) - L (succ σ S (x, b)) := by
    rw [← h.sum_filter_sub L (u := (x, b)) (u' := (x, !b)) (by omega), Finset.sum_filter,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Fintype.sum_bool, add_comm]
    rfl
  have htot : ∑ z, ((climbingTerm S' T' z : ℚ) - climbingTerm S T z -
        2 * loopChange σ S T x b L z) =
      ((climbingTerm S' T' x : ℚ) - climbingTerm S T x - 2 * loopChange σ S T x b L x) +
        ((climbingTerm S' T' y : ℚ) - climbingTerm S T y - 2 * loopChange σ S T x b L y) :=
    Fintype.sum_eq_add x y hxy fun z hz =>
      h.climbingTerm_change h₁ h₂ h₃ hS' hL hz.1 hz.2
  obtain ⟨hxT, hyT, hGx, hGy⟩ := h.climbingTerm_exchanged h₁ h₂ h₃ hS' hL
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, htel,
    h.potential_at_first h₁ h₂ h₃ hS' hL, hGx, hGy,
    ← Int.cast_sum, ← Int.cast_sum, ← climbingWrithe_eq_sum, ← climbingWrithe_eq_sum] at htot
  have hxq := congrArg (Int.cast : ℤ → ℚ) hxT
  have hyq := congrArg (Int.cast : ℤ → ℚ) hyT
  push_cast at hxq hyq
  have hfin : (climbingWrithe S' T' : ℚ) = climbingWrithe S T := by
    by_cases hx : x ∈ S <;> simp only [hx, if_true, if_false] at htot hxq ⊢ <;> linarith
  exact_mod_cast hfin

/-- **The writhe of the climbing choice is the same on every smoothing with one closed curve.** -/
theorem climbingWrithe_eq (hflat : IsFlat σ) {T' : X × Bool → ℕ} (h : IsTour σ S v₀ T)
    (h' : IsTour σ S' v₀ T') : climbingWrithe S T = climbingWrithe S' T' := by
  classical
  induction hn : (symmDiff S S').card using Nat.strong_induction_on generalizing S T with
  | _ n ih =>
  subst hn
  rcases (symmDiff S S').eq_empty_or_nonempty with he | hne
  · obtain rfl : S = S' := symmDiff_eq_bot.1 he
    rw [h.unique h']
  -- a crossing whose two visits are nearest
  let lo : X → ℕ := fun z => min (T (z, false)) (T (z, true))
  let hi : X → ℕ := fun z => max (T (z, false)) (T (z, true))
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image (symmDiff S S') (fun z => hi z - lo z) hne
  have hord : ∀ z, ∃ c, T (z, c) = lo z ∧ T (z, !c) = hi z ∧ lo z < hi z := by
    intro z
    have hne' : T (z, false) ≠ T (z, true) := fun e => by simpa using h.injective e
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · exact ⟨false, by simp [lo, hlt.le], by simp [hi, hlt.le], by simp [lo, hi, Ne.symm hne']⟩
    · exact ⟨true, by simp [lo, hlt.le], by simp [hi, hlt.le], by simp [lo, hi, Ne.symm hne']⟩
  obtain ⟨b, hb, hb', hbl⟩ := hord x
  -- a crossing interlaced with it
  have hex : ∃ y ∈ symmDiff S S', ∃ q, T (y, q) ∈ Set.Ioo (lo x) (hi x) ∧
      (T (y, !q) < lo x ∨ hi x < T (y, !q)) := by
    by_contra hcon
    push Not at hcon
    have hout : ∀ v : X × Bool, v.1 ∈ symmDiff S S' → lo x < T v → T v < hi x → False := by
      intro v hv h1 h2
      obtain ⟨h3, h4⟩ := hcon v.1 hv v.2 ⟨h1, h2⟩
      have h5 : T v ≠ T (v.1, !v.2) := fun e => by
        have := congrArg Prod.snd (h.injective e)
        simp at this
      have h6 : v.1 ≠ x := by
        intro e
        obtain ⟨z, c⟩ := v
        simp only at e h1 h2
        subst e
        rcases Bool.eq_or_eq_not c b with rfl | rfl <;> omega
      have h7 : T (v.1, !v.2) ≠ lo x := fun e =>
        h6 (congrArg Prod.fst (h.injective (e.trans hb.symm)))
      have h8 : T (v.1, !v.2) ≠ hi x := fun e =>
        h6 (congrArg Prod.fst (h.injective (e.trans hb'.symm)))
      have := hmin v.1 hv
      obtain ⟨z, c⟩ := v
      simp only [lo, hi] at h1 h2 h3 h4 h5 h7 h8 this
      cases c <;> simp only [Bool.not_false, Bool.not_true] at h1 h2 h3 h4 h5 h7 h8 <;> omega
    -- the stretch between its visits is closed
    set U := univ.filter fun v : X × Bool => lo x < T v ∧ T v ≤ hi x with hU
    have hclosed : ∀ v ∈ U, succ σ S' v ∈ U := by
      intro v hv
      simp only [hU, mem_filter, mem_univ, true_and] at hv ⊢
      rcases hv.2.eq_or_lt with he | hlt
      · have hvx : v = (x, !b) := h.injective (he.trans hb'.symm)
        subst hvx
        have hxS : x ∈ S' ↔ x ∉ S := by
          rw [Finset.mem_symmDiff] at hx
          tauto
        rw [succ_of_toggle (S := S) (v := (x, !b)) hxS, Bool.not_not, h.next_eq, hb]
        have := h.lt_card (x, !b)
        split_ifs <;> omega
      · have hiff : v.1 ∈ S ↔ v.1 ∈ S' := by
          have hn := fun hv' => hout v hv' hv.1 hlt
          rw [Finset.mem_symmDiff] at hn
          tauto
        rw [← succ_congr hiff, h.next_eq]
        have := h.lt_card (x, !b)
        split_ifs <;> omega
    obtain ⟨u, hu, humax⟩ := Finset.exists_max_image U T' ⟨(x, !b), by simp [hU, hb', hbl]⟩
    have h1 := hclosed u hu
    have h2 : succ σ S' u ≠ v₀ := fun e => by
      rw [e, hU, mem_filter, h.zero] at h1
      omega
    have := humax _ h1
    rw [h'.step u h2] at this
    omega
  obtain ⟨y, hy, q, ⟨hq1, hq2⟩, hout⟩ := hex
  have hxy : x ≠ y := by
    rintro rfl
    rcases Bool.eq_or_eq_not q b with rfl | rfl <;> omega
  set S₁ := symmDiff S {x, y} with hS₁
  have hS₁' : ∀ z, z ∈ S₁ ↔ if z = x ∨ z = y then z ∉ S else z ∈ S := by
    intro z
    by_cases hz : z = x ∨ z = y <;> simp [hS₁, Finset.mem_symmDiff, hz]
  have hstep : ∃ T₁, IsTour σ S₁ v₀ T₁ ∧ climbingWrithe S₁ T₁ = climbingWrithe S T := by
    rcases hout with hlt | hgt
    · refine h.exists_tour_of_interlaced hflat (x := y) (y := x) (b := !q) (q := b) ?_ ?_ ?_ ?_
      · rw [hb]; exact hlt
      · rw [Bool.not_not, hb]; exact hq1
      · rw [Bool.not_not, hb']; exact hq2
      · intro z
        rw [hS₁']
        simp only [or_comm]
    · refine h.exists_tour_of_interlaced hflat (x := x) (y := y) (b := b) (q := q) ?_ ?_ ?_ hS₁'
      · rw [hb]; exact hq1
      · rw [hb']; exact hq2
      · rw [hb']; exact hgt
  obtain ⟨T₁, hT₁, hW⟩ := hstep
  rw [← hW]
  refine ih _ ?_ hT₁ rfl
  refine Finset.card_lt_card ⟨fun z hz => ?_, fun hsub => ?_⟩
  · rw [Finset.mem_symmDiff, hS₁'] at hz
    rw [Finset.mem_symmDiff] at hx hy ⊢
    by_cases hzx : z = x ∨ z = y
    · rcases hzx with rfl | rfl <;> simp_all
    · simpa [hzx] using hz
  · have := hsub hx
    rw [Finset.mem_symmDiff, hS₁'] at this
    rw [Finset.mem_symmDiff] at hx
    simp only [true_or, if_true] at this
    tauto

end Knot.CrowellMurasugi
