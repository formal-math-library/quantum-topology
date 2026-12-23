/-
A smooth mean of the products of pairs of four numbers.
-/
import Mathlib.Algebra.BigOperators.Fin
import Canon.Lemmas.Analysis.SmoothTransitionBound

/-!
# Products of pairs which are not both small

For four numbers that are not negative, `pairSum a` is the sum of the products of two of them,
without the products of two numbers that are small against the sum of all.  If three numbers are
small it is the largest one times the sum of the others.  The product of the four numbers, divided
by `pairSum a`, grows with each of them.

## Main definitions

* `GaugeAnalysis.TetrahedralCone.small`: the numbers, with the large ones replaced by zero.
* `GaugeAnalysis.TetrahedralCone.pairSum`.

## Main results

* `GaugeAnalysis.TetrahedralCone.pairSum_mul_prod_le`: the quotient grows.
* `GaugeAnalysis.TetrahedralCone.pairSum_eq_of_small`: the case of three small numbers.
-/

open Finset Function

noncomputable section

namespace GaugeAnalysis.TetrahedralCone

/-- A smooth step from `0` at `4` to `1` at `70`. -/
def ramp (u : ℝ) : ℝ := Real.smoothTransition ((u - 4) / 66)

theorem ramp_nonneg (u : ℝ) : 0 ≤ ramp u := Real.smoothTransition.nonneg _

theorem ramp_le_one (u : ℝ) : ramp u ≤ 1 := Real.smoothTransition.le_one _

theorem ramp_eq_zero {u : ℝ} (h : u ≤ 4) : ramp u = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

theorem ramp_eq_one {u : ℝ} (h : 70 ≤ u) : ramp u = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)

theorem ramp_monotone : Monotone ramp := fun u w h =>
  Real.smoothTransition.monotone (by gcongr)

/-- The step has slope at most one third. -/
theorem ramp_sub_le {u w : ℝ} (h : u ≤ w) : ramp w - ramp u ≤ (w - u) / 3 := by
  have := Real.smoothTransition.lipschitzWith.dist_le_mul ((w - 4) / 66) ((u - 4) / 66)
  rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_of_nonneg (div_nonneg (by linarith)
    (by norm_num) : (0 : ℝ) ≤ (w - 4 - (u - 4)) / 66)] at this
  refine (le_abs_self _).trans (this.trans (le_of_eq ?_))
  norm_num
  ring

/-- The sum of the products of two of four numbers. -/
def pairs (a : Fin 4 → ℝ) : ℝ :=
  a 0 * a 1 + a 0 * a 2 + a 0 * a 3 + a 1 * a 2 + a 1 * a 3 + a 2 * a 3

/-- Four numbers, with zero in place of those that are not small against the sum. -/
def small (a : Fin 4 → ℝ) (k : Fin 4) : ℝ := a k * ramp ((∑ l, a l) / a k)

/-- The sum of the products of two numbers that are not both small. -/
def pairSum (a : Fin 4 → ℝ) : ℝ := pairs a - pairs (small a)

variable {a b : Fin 4 → ℝ}

theorem pairs_update (a : Fin 4 → ℝ) (k : Fin 4) (x : ℝ) :
    pairs (update a k x) = x * (∑ l, a l - a k) + pairs (update a k 0) := by
  fin_cases k <;> simp [pairs, Fin.sum_univ_four, update] <;> ring

theorem pairs_eq (a : Fin 4 → ℝ) (k : Fin 4) :
    pairs a = a k * (∑ l, a l - a k) + pairs (update a k 0) := by
  conv_lhs => rw [← update_eq_self k a, pairs_update]

theorem pairs_mono (ha : ∀ k, 0 ≤ a k) (h : ∀ k, a k ≤ b k) : pairs a ≤ pairs b := by
  have hb := fun k => (ha k).trans (h k)
  unfold pairs
  gcongr <;> first | exact h _ | exact ha _ | exact hb _

theorem pairs_comp (a : Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4)) : pairs (a ∘ σ) = pairs a := by
  have h (c : Fin 4 → ℝ) : pairs c = ((∑ k, c k) ^ 2 - ∑ k, c k ^ 2) / 2 := by
    simp only [pairs, Fin.sum_univ_four]
    ring
  rw [h, h, ← Equiv.sum_comp σ a, ← Equiv.sum_comp σ fun k => a k ^ 2]
  rfl

theorem small_comp (a : Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4)) : small (a ∘ σ) = small a ∘ σ :=
  funext fun k => by simp only [small, comp_apply, Equiv.sum_comp σ a]

theorem pairSum_comp (a : Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4)) :
    pairSum (a ∘ σ) = pairSum a := by
  rw [pairSum, small_comp, pairs_comp, pairs_comp, pairSum]

theorem small_nonneg (ha : ∀ k, 0 ≤ a k) (k : Fin 4) : 0 ≤ small a k :=
  mul_nonneg (ha k) (ramp_nonneg _)

theorem small_le (ha : ∀ k, 0 ≤ a k) (k : Fin 4) : small a k ≤ a k :=
  mul_le_of_le_one_right (ha k) (ramp_le_one _)

/-- A number which is not below the mean is not small. -/
theorem small_eq_zero (ha : ∀ k, 0 ≤ a k) {k : Fin 4} (h : ∑ l, a l ≤ 4 * a k) :
    small a k = 0 := by
  rcases (ha k).eq_or_lt with h0 | h0
  · rw [small, ← h0, zero_mul]
  · rw [small, ramp_eq_zero ((div_le_iff₀ h0).2 h), mul_zero]

theorem small_eq_self (ha : ∀ k, 0 ≤ a k) {k : Fin 4} (h : 70 * a k ≤ ∑ l, a l) :
    small a k = a k := by
  rcases (ha k).eq_or_lt with h0 | h0
  · rw [small, ← h0, zero_mul]
  · rw [small, ramp_eq_one ((le_div_iff₀ h0).2 h), mul_one]

/-- If one number of the smaller four is zero, the products with the larger one remain. -/
theorem mul_sub_le_pairs_sub {z b : Fin 4 → ℝ} (hz : ∀ k, 0 ≤ z k) (h : ∀ k, z k ≤ b k)
    {m : Fin 4} (hm : z m = 0) : b m * (∑ l, b l - b m) ≤ pairs b - pairs z := by
  have h1 : pairs z ≤ pairs (update b m 0) := pairs_mono hz fun k => by
    rcases eq_or_ne k m with rfl | hk
    · simp [hm]
    · simpa [hk] using h k
  linarith [pairs_eq b m]

/-- There is a largest number, which is at least the mean. -/
theorem exists_largest (a : Fin 4 → ℝ) : ∃ m, (∀ k, a k ≤ a m) ∧ ∑ l, a l ≤ 4 * a m := by
  obtain ⟨m, hm⟩ := Finite.exists_max a
  exact ⟨m, hm, (sum_le_card_nsmul univ a (a m) fun k _ => hm k).trans (by simp)⟩

theorem mul_le_pairSum (ha : ∀ k, 0 ≤ a k) {m : Fin 4} (h : ∑ l, a l ≤ 4 * a m) :
    a m * (∑ l, a l - a m) ≤ pairSum a :=
  mul_sub_le_pairs_sub (small_nonneg ha) (small_le ha) (small_eq_zero ha h)

theorem pairSum_nonneg (ha : ∀ k, 0 ≤ a k) : 0 ≤ pairSum a := by
  obtain ⟨m, -, hm⟩ := exists_largest a
  exact (mul_nonneg (ha m) (sub_nonneg.2 (single_le_sum (fun k _ => ha k) (mem_univ m)))).trans
    (mul_le_pairSum ha hm)

/-- The sum is positive as soon as two numbers are. -/
theorem pairSum_pos (ha : ∀ k, 0 ≤ a k) {i j : Fin 4} (hij : i ≠ j) (hi : 0 < a i)
    (hj : 0 < a j) : 0 < pairSum a := by
  obtain ⟨m, hm, hm4⟩ := exists_largest a
  refine lt_of_lt_of_le (mul_pos (hi.trans_le (hm i)) ?_) (mul_le_pairSum ha hm4)
  obtain ⟨k, hk, hk0⟩ : ∃ k, k ≠ m ∧ 0 < a k := by
    by_cases h : i = m
    · exact ⟨j, fun e => hij (h.trans e.symm), hj⟩
    · exact ⟨i, h, hi⟩
  have := add_le_sum (fun l _ => ha l) (mem_univ m) (mem_univ k) hk.symm
  linarith

/-- If one number grows, the sum grows at most by the same factor. -/
theorem pairSum_update_mul_le (ha : ∀ k, 0 ≤ a k) (l : Fin 4) {x : ℝ} (hx : a l ≤ x) :
    pairSum (update a l x) * a l ≤ x * pairSum a := by
  set s := ∑ k, a k
  set y := small a
  set y' := small (update a l x)
  have hx0 := (ha l).trans hx
  have hs' : ∑ k, update a l x k = s + (x - a l) := by
    rw [sum_update_of_mem (mem_univ l), ← erase_eq, ← add_sub_cancel_left (a l) (∑ k ∈ _, a k),
      add_sum_erase univ a (mem_univ l)]
    ring
  have hy := small_nonneg ha
  have hya := small_le ha
  have ha' : ∀ k, 0 ≤ update a l x k := fun k => by
    rcases eq_or_ne k l with rfl | hk
    · simpa using hx0
    · simpa [hk] using ha k
  have hsl : a l ≤ s := single_le_sum (fun k _ => ha k) (mem_univ l)
  -- the other small numbers grow
  have h1 : y' l * (∑ k, y k - y l) + pairs (update y l 0) ≤ pairs y' := by
    rw [← pairs_update]
    refine pairs_mono (fun k => ?_) fun k => ?_
    · rcases eq_or_ne k l with rfl | hk
      · simpa using small_nonneg ha' k
      · simpa [hk] using hy k
    · rcases eq_or_ne k l with rfl | hk
      · simp
      · simp only [ne_eq, hk, not_false_eq_true, update_of_ne, y, y', small, hs']
        exact mul_le_mul_of_nonneg_left (ramp_monotone (div_le_div_of_nonneg_right
          (by linarith) (ha k))) (ha k)
  set U := ∑ k, y k - y l with hU
  have hU0 : 0 ≤ U := sub_nonneg.2 (single_le_sum (fun k _ => hy k) (mem_univ l))
  have hPQ : pairs (update y l 0) ≤ pairs (update a l 0) := pairs_mono
    (fun k => by
      rcases eq_or_ne k l with rfl | hk
      · simp
      · simpa [hk] using hy k)
    fun k => by
      rcases eq_or_ne k l with rfl | hk
      · simp
      · simpa [hk] using hya k
  -- the loss from the number itself is made good by the other pairs
  have h2 : (x * y l - a l * y' l) * U ≤
      (x - a l) * (pairs (update a l 0) - pairs (update y l 0)) := by
    rcases (hy l).eq_or_lt with h0 | h0
    · rw [show y l = 0 from h0.symm, mul_zero, zero_sub, neg_mul]
      have := mul_nonneg (mul_nonneg (ha l) (small_nonneg ha' l)) hU0
      have := mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hPQ)
      linarith
    · have hl : 0 < a l := h0.trans_le (hya l)
      have hx1 : 0 < x := hl.trans_le hx
      have hl4 : 4 * a l < s := by
        by_contra h
        exact h0.ne' (small_eq_zero ha (not_lt.1 h))
      have h3 : x * y l - a l * y' l ≤ (x - a l) * (s - a l) / 3 := by
        have e : (s + (x - a l)) / x ≤ s / a l := by
          rw [div_le_div_iff₀ hx1 hl]
          nlinarith
        have := mul_le_mul_of_nonneg_left (ramp_sub_le e) (mul_pos hx1 hl).le
        simp only [y, y', small, update_self, hs'] at this ⊢
        refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq ?_))
        field_simp
        ring
      obtain ⟨m, hm, hm4⟩ := exists_largest a
      have hml : m ≠ l := by
        rintro rfl
        linarith
      have h4 := mul_sub_le_pairs_sub (z := update y l 0) (b := update a l 0) (m := m)
        (fun k => by
          rcases eq_or_ne k l with rfl | hk
          · simp
          · simpa [hk] using hy k)
        (fun k => by
          rcases eq_or_ne k l with rfl | hk
          · simp
          · simpa [hk] using hya k) (by simpa [hml] using small_eq_zero ha hm4)
      have e1 (c : Fin 4 → ℝ) : ∑ k, update c l 0 k = ∑ k, c k - c l := by
        rw [sum_update_of_mem (mem_univ l), ← erase_eq, ← add_sum_erase univ c (mem_univ l)]
        ring
      rw [e1, update_of_ne hml] at h4
      have h5 : U ≤ s - a l - a m := by
        have e2 : y m = 0 := small_eq_zero ha hm4
        have h6 := sum_le_sum fun k (_ : k ∈ (univ.erase l).erase m) => hya k
        rw [sum_erase_eq_sub (mem_erase.2 ⟨hml, mem_univ _⟩), sum_erase_eq_sub (mem_univ _),
          sum_erase_eq_sub (mem_erase.2 ⟨hml, mem_univ _⟩), sum_erase_eq_sub (mem_univ _)] at h6
        simp only [y] at e2
        linarith
      have h7 : s - a l ≤ 3 * a m := by
        have := sum_le_card_nsmul (univ.erase l) a (a m) fun k _ => hm k
        rw [sum_erase_eq_sub (mem_univ _), card_erase_of_mem (mem_univ _)] at this
        simpa using this
      have h8 : (s - a l) / 3 * U ≤ a m * (s - a l - a m) :=
        mul_le_mul (by linarith) h5 hU0 (ha m)
      calc _ ≤ (x - a l) * (s - a l) / 3 * U := mul_le_mul_of_nonneg_right h3 hU0
        _ = (x - a l) * ((s - a l) / 3 * U) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (h8.trans h4) (sub_nonneg.2 hx)
  have h9 := mul_le_mul_of_nonneg_right h1 (ha l)
  rw [pairSum, pairSum, pairs_update, pairs_eq a l, show pairs (small a) = _ from pairs_eq y l]
  nlinarith

/-- **The quotient grows.**  If the numbers in `S` grow and the others stay, the product of the
numbers in `S` grows at least by the factor by which `pairSum` does. -/
theorem pairSum_mul_prod_le (ha : ∀ k, 0 ≤ a k) (S : Finset (Fin 4)) (hab : ∀ k, a k ≤ b k)
    (h : ∀ k ∉ S, b k = a k) :
    pairSum b * ∏ k ∈ S, a k ≤ pairSum a * ∏ k ∈ S, b k := by
  induction S using Finset.induction_on generalizing b with
  | empty => rw [show b = a from funext fun k => h k (notMem_empty k)]
  | insert l S hl ih =>
    have h1 := ih (b := update b l (a l)) (fun k => by
      rcases eq_or_ne k l with rfl | hk
      · simp
      · simpa [hk] using hab k) fun k hk => by
      rcases eq_or_ne k l with rfl | hkl
      · simp
      · simpa [hkl] using h k (by simp [hkl, hk])
    have h2 := pairSum_update_mul_le (a := update b l (a l)) (fun k => by
      rcases eq_or_ne k l with rfl | hk
      · simpa using ha k
      · simpa [hk] using (ha k).trans (hab k)) l (x := b l) (by simpa using hab l)
    rw [update_idem, update_eq_self, update_self] at h2
    rw [prod_congr rfl fun k hk => update_of_ne (ne_of_mem_of_not_mem hk hl) (a l) b] at h1
    rw [prod_insert hl, prod_insert hl]
    have hS : 0 ≤ ∏ k ∈ S, a k := prod_nonneg fun k _ => ha k
    nlinarith [mul_le_mul_of_nonneg_right h2 hS,
      mul_le_mul_of_nonneg_left h1 ((ha l).trans (hab l))]

/-- If the other numbers are small, the sum is the large one times the sum of the others. -/
theorem pairSum_eq_of_small (ha : ∀ k, 0 ≤ a k) {m : Fin 4}
    (h : 70 * (∑ l, a l - a m) ≤ ∑ l, a l) : pairSum a = a m * (∑ l, a l - a m) := by
  have hk : ∀ k, k ≠ m → a k ≤ ∑ l, a l - a m := fun k hk => by
    have := add_le_sum (fun l _ => ha l) (mem_univ m) (mem_univ k) hk.symm
    linarith
  have e : small a = update a m 0 := funext fun k => by
    rcases eq_or_ne k m with rfl | hkm
    · rw [update_self, small_eq_zero ha]
      have := sum_nonneg fun l (_ : l ∈ univ) => ha l
      linarith
    · rw [update_of_ne hkm, small_eq_self ha (by linarith [hk k hkm])]
  rw [pairSum, e, pairs_eq a m]
  ring

theorem small_smul {r : ℝ} (hr : r ≠ 0) (a : Fin 4 → ℝ) : small (r • a) = r • small a :=
  funext fun k => by
    simp only [small, Pi.smul_apply, smul_eq_mul, ← mul_sum, mul_div_mul_left _ _ hr]
    ring

theorem pairSum_smul (r : ℝ) (a : Fin 4 → ℝ) : pairSum (r • a) = r ^ 2 * pairSum a := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [pairSum, pairs, small]
  · rw [pairSum, small_smul hr]
    simp only [pairSum, pairs, Pi.smul_apply, smul_eq_mul]
    ring

end GaugeAnalysis.TetrahedralCone
