/-
The nilHecke ring: a strand dragged across the others.
-/
import Canon.Lemmas.KLR.NilHeckeFactorial

/-!
# Dragging a strand across the others in the nilHecke ring

Let `X a` and `T a` be elements of a ring with the relations of the nilHecke ring on `n` strands
(`KLRAlgebra.IsNilHecke`). The word `T (q - 1) * ⋯ * T 0` (`KLRAlgebra.nilCyc`) drags the strand
`q` to the first place and `T 0 * ⋯ * T (q - 1)` (`KLRAlgebra.nilCycUp`) drags the first strand
to the place `q`. This file proves, from the relations alone:

* `KLRAlgebra.IsNilHecke.mul_dot_pow_mul_nilCyc`: if `L * T a = 0` for `a < q`, then
  `L * X q ^ c * (T (q - 1) * ⋯ * T 0)` is `(-1) ^ q • L` for `c = q` and zero for `c < q`;
* `KLRAlgebra.IsNilHecke.mul_dot_pow_mul_nilCycUp`: under the same hypothesis,
  `L * X 0 ^ c * (T 0 * ⋯ * T (q - 1))` is `L` for `c = q` and zero for `c < q`;
* `KLRAlgebra.IsNilHecke.nilCycUp_mul_cross`: `(T 0 * ⋯ * T (q - 1)) * T a` is
  `T (a + 1) * (T 0 * ⋯ * T (q - 1))` for `a + 1 < q`;
* `KLRAlgebra.IsNilHecke.nilCyc_mul_nilCyc_succ`: two strands dragged to the front one after
  the other cross first, `(T (b - 1) ⋯ T 0) (T b ⋯ T 0) = T b (T (b - 1) ⋯ T 0) (T b ⋯ T 1)`.

In the polynomial representation the first two say that the divided differences
`∂_0 ⋯ ∂_(q - 1)` and `∂_(q - 1) ⋯ ∂_0` of a power `x ^ c` of one variable vanish for `c < q` and
are `± 1` for `c = q`.
-/

namespace KLRAlgebra

variable {A : Type*} [Ring A] {X T : ℕ → A} {n : ℕ}

/-- The word `T 0 * T 1 * ⋯ * T j` with its first factor split off. -/
theorem nilCycUp_succ' (T : ℕ → A) (j : ℕ) :
    nilCycUp T (j + 1) = T 0 * nilCycUp (fun a => T (1 + a)) j := by
  induction j with
  | zero => simp [nilCycUp]
  | succ j ih => rw [nilCycUp_succ, ih, nilCycUp_succ, mul_assoc, Nat.add_comm 1 j]

namespace IsNilHecke

/-- The relations of the nilHecke ring hold for the strands `p, p + 1, …, p + m - 1`. -/
theorem shift (h : IsNilHecke X T n) (p : ℕ) {m : ℕ} (hm : p + m ≤ n) :
    IsNilHecke (fun a => X (p + a)) (fun a => T (p + a)) m where
  dot_comm a b ha hb := h.dot_comm _ _ (by omega) (by omega)
  cross_sq a ha := h.cross_sq _ (by omega)
  cross_comm a b hab hb := h.cross_comm _ _ (by omega) (by omega)
  cross_dot a b ha hb h1 h2 := h.cross_dot _ _ (by omega) (by omega) (by omega) (by omega)
  cross_dot_lo a ha := h.cross_dot_lo (p + a) (by omega)
  dot_cross_lo a ha := h.dot_cross_lo (p + a) (by omega)
  braid a ha := h.braid (p + a) (by omega)

variable (h : IsNilHecke X T n)

include h

/-- The power rule for a crossing and the dot on its first strand. -/
theorem dot_pow_mul_cross {a : ℕ} (ha : a + 1 < n) (t : ℕ) :
    X a ^ t * T a =
      T a * X (a + 1) ^ t + ∑ p ∈ Finset.range t, X a ^ p * X (a + 1) ^ (t - 1 - p) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have e : ∑ p ∈ Finset.range t, X a * (X a ^ p * X (a + 1) ^ (t - 1 - p)) =
        ∑ p ∈ Finset.range t, X a ^ (p + 1) * X (a + 1) ^ (t + 1 - 1 - (p + 1)) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' := Finset.mem_range.1 hp
      rw [← mul_assoc, ← pow_succ']
      congr 2
      omega
    rw [pow_succ', mul_assoc, ih, mul_add, ← mul_assoc, h.dot_cross_lo a ha, add_mul, one_mul,
      mul_assoc, ← pow_succ', Finset.mul_sum, e, Finset.sum_range_succ']
    simp
    abel

/-- Dots on the strand `q` followed by the word `T (q - 1) * ⋯ * T 0` that drags this strand to
the first place: after an element `L` with `L * T a = 0` for `a < q`, the product
`L * X q ^ c * (T (q - 1) * ⋯ * T 0)` is `(-1) ^ q • L` for `c = q` and zero for `c < q`. -/
theorem mul_dot_pow_mul_nilCyc {q : ℕ} (hq : q < n) (L : A) (hL : ∀ a, a < q → L * T a = 0)
    {c : ℕ} (hc : c ≤ q) :
    L * X q ^ c * nilCyc T q = if c = q then ((-1 : ℤ) ^ q) • L else 0 := by
  induction q generalizing L c with
  | zero =>
    obtain rfl : c = 0 := by omega
    simp
  | succ q ih =>
    have e1 : L * X (q + 1) ^ c * nilCyc T (q + 1) =
        -∑ p ∈ Finset.range c, L * X (q + 1) ^ (c - 1 - p) * X q ^ p * nilCyc T q := by
      rw [nilCyc_succ, ← mul_assoc, mul_assoc L, h.dot_succ_pow_mul_cross (by omega) c, mul_sub,
        ← mul_assoc, hL q (by omega), zero_mul, zero_sub, neg_mul, Finset.mul_sum,
        Finset.sum_mul]
      simp only [mul_assoc]
    have e2 : ∀ p ∈ Finset.range c, L * X (q + 1) ^ (c - 1 - p) * X q ^ p * nilCyc T q =
        if p = q then ((-1 : ℤ) ^ q) • (L * X (q + 1) ^ (c - 1 - p)) else 0 := by
      intro p hp
      have hp' := Finset.mem_range.1 hp
      refine ih (by omega) _ (fun a ha => ?_) (by omega)
      rw [mul_assoc, ← ((show Commute (T a) (X (q + 1)) from
        h.cross_dot a (q + 1) (by omega) (by omega) (by omega) (by omega)).pow_right _).eq,
        ← mul_assoc, hL a (by omega), zero_mul]
    rw [e1, Finset.sum_congr rfl e2, Finset.sum_ite_eq']
    by_cases hcq : c = q + 1
    · subst hcq
      rw [if_pos (Finset.mem_range.2 (by omega)), if_pos rfl,
        show q + 1 - 1 - q = 0 by omega, pow_zero, mul_one, pow_succ, mul_smul, neg_one_zsmul,
        smul_neg]
    · rw [if_neg (by rw [Finset.mem_range]; omega), if_neg hcq, neg_zero]

/-- The word `T 0 * ⋯ * T (q - 1)` followed by a crossing `T a` of two strands that it has
moved is the crossing `T (a + 1)` followed by the word. -/
theorem nilCycUp_mul_cross {q a : ℕ} (ha : a + 1 < q) (hq : q < n) :
    nilCycUp T q * T a = T (a + 1) * nilCycUp T q := by
  induction q with
  | zero => omega
  | succ q ih =>
    rcases Nat.lt_or_ge (a + 1) q with h1 | h1
    · rw [nilCycUp_succ, mul_assoc, ← h.cross_comm a q h1 hq, ← mul_assoc, ih h1 (by omega),
        mul_assoc]
    · obtain rfl : q = a + 1 := by omega
      have hc : nilCycUp T a * T (a + 1) = T (a + 1) * nilCycUp T a :=
        nilCycUp_mul_comm T fun c hc => h.cross_comm c (a + 1) (by omega) (by omega)
      rw [nilCycUp_succ, nilCycUp_succ, mul_assoc, mul_assoc, ← mul_assoc (T a),
        h.braid a (by omega), ← mul_assoc, ← mul_assoc, hc]
      simp only [mul_assoc]

end IsNilHecke

/-- Dots on the first strand followed by the word `T 0 * ⋯ * T (q - 1)` that drags this strand
to the place `q`: after an element `L` with `L * T a = 0` for `a < q`, the product
`L * X 0 ^ c * (T 0 * ⋯ * T (q - 1))` is `L` for `c = q` and zero for `c < q`. -/
theorem IsNilHecke.mul_dot_pow_mul_nilCycUp (h : IsNilHecke X T n) {q : ℕ} (hq : q < n) (L : A)
    (hL : ∀ a, a < q → L * T a = 0) {c : ℕ} (hc : c ≤ q) :
    L * X 0 ^ c * nilCycUp T q = if c = q then L else 0 := by
  induction q generalizing X T n L c with
  | zero =>
    obtain rfl : c = 0 := by omega
    simp [nilCycUp]
  | succ q ih =>
    have hs : IsNilHecke (fun a => X (1 + a)) (fun a => T (1 + a)) (n - 1) :=
      h.shift 1 (by omega)
    have e1 : L * X 0 ^ c * nilCycUp T (q + 1) =
        ∑ p ∈ Finset.range c, L * X 0 ^ p * X 1 ^ (c - 1 - p) *
          nilCycUp (fun a => T (1 + a)) q := by
      rw [nilCycUp_succ', ← mul_assoc, mul_assoc L, h.dot_pow_mul_cross (by omega) c, mul_add,
        ← mul_assoc, hL 0 (by omega), zero_mul, zero_add, Finset.mul_sum, Finset.sum_mul]
      simp only [mul_assoc]
    have e2 : ∀ p ∈ Finset.range c, L * X 0 ^ p * X 1 ^ (c - 1 - p) *
        nilCycUp (fun a => T (1 + a)) q = if c - 1 - p = q then L * X 0 ^ p else 0 := by
      intro p hp
      have hp' := Finset.mem_range.1 hp
      refine ih hs (by omega) _ (fun a ha => ?_) (by omega)
      rw [mul_assoc, ← ((show Commute (T (1 + a)) (X 0) from
        h.cross_dot (1 + a) 0 (by omega) (by omega) (by omega) (by omega)).pow_right _).eq,
        ← mul_assoc, hL (1 + a) (by omega), zero_mul]
    rw [e1, Finset.sum_congr rfl e2]
    by_cases hcq : c = q + 1
    · subst hcq
      rw [if_pos rfl, Finset.sum_eq_single 0]
      · simp
      · intro p hp hp0
        have hp' := Finset.mem_range.1 hp
        rw [if_neg (by omega)]
      · intro h0
        exact absurd (Finset.mem_range.2 (Nat.succ_pos q)) h0
    · rw [if_neg hcq]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp' := Finset.mem_range.1 hp
      rw [if_neg (by omega)]

/-- Two strands dragged to the front one after the other: the words `T (b - 1) * ⋯ * T 0` and
`T b * ⋯ * T 0` in a row are the crossing `T b` of the two strands followed by
`T (b - 1) * ⋯ * T 0` and `T b * ⋯ * T 1`. -/
theorem IsNilHecke.nilCyc_mul_nilCyc_succ (h : IsNilHecke X T n) {b : ℕ} (hb : b + 1 < n) :
    nilCyc T b * nilCyc T (b + 1) = T b * nilCyc T b * nilCyc (fun a => T (1 + a)) b := by
  induction b with
  | zero => simp [nilCyc]
  | succ b ih =>
    have hc : T (b + 1) * nilCyc T b = nilCyc T b * T (b + 1) :=
      h.cross_mul_nilCyc (by omega) hb
    calc nilCyc T (b + 1) * nilCyc T (b + 1 + 1)
        = T b * (nilCyc T b * T (b + 1)) * nilCyc T (b + 1) := by
          rw [nilCyc_succ T (b + 1), nilCyc_succ T b]
          simp only [mul_assoc]
      _ = T b * T (b + 1) * (nilCyc T b * nilCyc T (b + 1)) := by
          rw [← hc]
          simp only [mul_assoc]
      _ = T b * T (b + 1) * T b * nilCyc T b * nilCyc (fun a => T (1 + a)) b := by
          rw [ih (by omega)]
          simp only [mul_assoc]
      _ = T (b + 1) * T b * (T (b + 1) * nilCyc T b) * nilCyc (fun a => T (1 + a)) b := by
          rw [h.braid b (by omega)]
          simp only [mul_assoc]
      _ = T (b + 1) * nilCyc T (b + 1) * nilCyc (fun a => T (1 + a)) (b + 1) := by
          rw [hc, nilCyc_succ T b, nilCyc_succ (fun a => T (1 + a)) b, Nat.add_comm 1 b]
          simp only [mul_assoc]

end KLRAlgebra
