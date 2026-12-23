/-
The nilHecke ring on `n` strands: the identity as a sum of `n!` orthogonal idempotents.
-/
import Canon.Lemmas.KLR.NilHeckeDual
import Mathlib.Algebra.BigOperators.Fin

/-!
# The nilHecke ring on `n` strands

Let `X a` and `T a` be elements of a ring with the relations of the nilHecke ring on `N`
strands (`KLRAlgebra.IsNilHecke`), and let `L_n` be the longest word in the crossings of the
first `n ≤ N` strands. This file proves, from the relations alone, that there are families
`u`, `v` of `n!` polynomials in the dots with `L_n * v i * u j * L_n = δ_ij L_n` and
`∑ i, u i * L_n * v i = 1` (`KLRAlgebra.IsNilHecke.exists_dual_bases`): the elements
`u i * L_n * v i` are `n!` orthogonal idempotents with sum one, the decomposition of the regular
module of the nilHecke ring into `n!` copies of the module of polynomials.

The families are built strand by strand. For the step from `n` to `n + 1` strands, the powers
`X n ^ t`, `t ≤ n`, of the new dot and the elementary symmetric polynomials
`e_{n - s}(X 0, …, X (n - 1))` (`KLRAlgebra.nilElemCo`) of the old ones are dual up to sign:

* `KLRAlgebra.IsNilHecke.nilLong_mul_pow_mul_nilElemCo_mul_nilCyc`:
  `L_{n+1} * X n ^ t * e_{n - s} * (T (n - 1) ⋯ T 0) = (-1) ^ s δ_st L_{n+1}`;
* `KLRAlgebra.IsNilHecke.sum_pow_mul_nilLong_mul_nilElemCo`:
  `∑ s ≤ n, (-1) ^ s X n ^ s * L_{n+1} * e_{n - s} = L_n`.

So `u (i, s) = (-1) ^ s u i * X n ^ s` and `v (i, s) = e_{n - s} * v i`, and the degrees
`e (i, s) = e i + s` of the `u` have the generating function `∏ j < n, (1 + q + ⋯ + q ^ j)`.
The statement records degrees for any family of subgroups `D m` of the ring with `1 ∈ D 0`,
`D m * D n ⊆ D (m + n)` and all dots in `D c`.
-/

namespace KLRAlgebra

variable {A : Type*} [Ring A] {X T : ℕ → A}

/-- `nilCycUp T j = T 0 * T 1 * ⋯ * T (j - 1)`. -/
def nilCycUp (T : ℕ → A) : ℕ → A
  | 0 => 1
  | j + 1 => nilCycUp T j * T j

/-- `nilElemCo X n s` is the elementary symmetric polynomial of degree `n - s` in
`X 0, …, X (n - 1)`, for commuting `X a`; it is zero for `s > n`. -/
def nilElemCo (X : ℕ → A) : ℕ → ℕ → A
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => nilElemCo X n 0 * X n
  | n + 1, s + 1 => nilElemCo X n s + nilElemCo X n (s + 1) * X n

theorem nilCycUp_succ (T : ℕ → A) (j : ℕ) : nilCycUp T (j + 1) = nilCycUp T j * T j := rfl

theorem nilElemCo_succ_zero (X : ℕ → A) (n : ℕ) :
    nilElemCo X (n + 1) 0 = nilElemCo X n 0 * X n := rfl

theorem nilElemCo_succ_succ (X : ℕ → A) (n s : ℕ) :
    nilElemCo X (n + 1) (s + 1) = nilElemCo X n s + nilElemCo X n (s + 1) * X n := rfl

/-- There is no elementary symmetric polynomial of negative degree. -/
theorem nilElemCo_eq_zero (X : ℕ → A) {n s : ℕ} (hs : n < s) : nilElemCo X n s = 0 := by
  induction n generalizing s with
  | zero =>
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rfl
  | succ n ih =>
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [nilElemCo_succ_succ, ih (by omega), ih (by omega), zero_mul, add_zero]

/-- An element that commutes with the crossings `T a`, `a < j`, commutes with `nilCyc T j`. -/
theorem nilCyc_mul_comm (T : ℕ → A) {j : ℕ} {z : A} (hz : ∀ a, a < j → T a * z = z * T a) :
    nilCyc T j * z = z * nilCyc T j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [nilCyc_succ, mul_assoc, ih fun a ha => hz a (by omega), ← mul_assoc, hz j (by omega),
      mul_assoc]

/-- An element that commutes with the crossings `T a`, `a + 1 < m`, commutes with
`nilLong T m`. -/
theorem nilLong_mul_comm (T : ℕ → A) {m : ℕ} {z : A}
    (hz : ∀ a, a + 1 < m → T a * z = z * T a) : nilLong T m * z = z * nilLong T m := by
  induction m with
  | zero => simp [nilLong]
  | succ m ih =>
    rw [nilLong_succ, mul_assoc, nilCyc_mul_comm T fun a ha => hz a (by omega), ← mul_assoc,
      ih fun a ha => hz a (by omega), mul_assoc]

/-- An element that commutes with the crossings `T a`, `a < j`, commutes with
`nilCycUp T j`. -/
theorem nilCycUp_mul_comm (T : ℕ → A) {j : ℕ} {z : A} (hz : ∀ a, a < j → T a * z = z * T a) :
    nilCycUp T j * z = z * nilCycUp T j := by
  induction j with
  | zero => simp [nilCycUp]
  | succ j ih =>
    rw [nilCycUp_succ, mul_assoc, hz j (by omega), ← mul_assoc, ih fun a ha => hz a (by omega),
      mul_assoc]

/-- The recursion in `j` for the alternating sum of the
`z ^ s * Z * e_{j - s}(X 0, …, X (j - 1))`, `s ≤ j`. -/
theorem sum_pow_mul_nilElemCo_succ (X : ℕ → A) (z Z : A) (j : ℕ) :
    ∑ s ∈ Finset.range (j + 2), ((-1 : ℤ) ^ s) • (z ^ s * Z * nilElemCo X (j + 1) s) =
      (∑ s ∈ Finset.range (j + 1), ((-1 : ℤ) ^ s) • (z ^ s * Z * nilElemCo X j s)) * X j -
        z * ∑ s ∈ Finset.range (j + 1), ((-1 : ℤ) ^ s) • (z ^ s * Z * nilElemCo X j s) := by
  have hf : ∀ s, ((-1 : ℤ) ^ (s + 1)) • (z ^ (s + 1) * Z * nilElemCo X (j + 1) (s + 1)) =
      ((-1 : ℤ) ^ (s + 1)) • (z ^ (s + 1) * Z * nilElemCo X j (s + 1)) * X j -
        z * ((-1 : ℤ) ^ s) • (z ^ s * Z * nilElemCo X j s) := by
    intro s
    have e1 : ((-1 : ℤ) ^ (s + 1)) = -((-1 : ℤ) ^ s) := by rw [pow_succ, mul_neg_one]
    rw [nilElemCo_succ_succ, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, ← mul_assoc z,
      ← mul_assoc z, ← pow_succ' z, sub_eq_add_neg, ← neg_smul, ← e1, mul_assoc _ _ (X j)]
    abel
  have h0 : ((-1 : ℤ) ^ (j + 1)) • (z ^ (j + 1) * Z * nilElemCo X j (j + 1)) = 0 := by
    rw [nilElemCo_eq_zero X (Nat.lt_succ_self j), mul_zero, smul_zero]
  have h1 : ∑ s ∈ Finset.range (j + 1),
      ((-1 : ℤ) ^ (s + 1)) • (z ^ (s + 1) * Z * nilElemCo X j (s + 1)) =
      ∑ s ∈ Finset.range (j + 1), ((-1 : ℤ) ^ s) • (z ^ s * Z * nilElemCo X j s) -
        Z * nilElemCo X j 0 := by
    have := Finset.sum_range_succ' (fun s => ((-1 : ℤ) ^ s) • (z ^ s * Z * nilElemCo X j s))
      (j + 1)
    rw [Finset.sum_range_succ, h0, add_zero] at this
    rw [this]
    simp
  rw [Finset.sum_range_succ', Finset.sum_congr rfl fun s _ => hf s, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, h1, nilElemCo_succ_zero]
  simp only [pow_zero, one_smul, one_mul, sub_mul, mul_assoc]
  abel

namespace IsNilHecke

variable {N : ℕ} (h : IsNilHecke X T N)

include h

/-- The dots commute with the elementary symmetric polynomials in the dots. -/
theorem dot_mul_nilElemCo {n b : ℕ} (hn : n ≤ N) (hb : b < N) (s : ℕ) :
    X b * nilElemCo X n s = nilElemCo X n s * X b := by
  induction n generalizing s with
  | zero => rcases s with _ | s <;> simp [nilElemCo]
  | succ n ih =>
    rcases s with _ | s
    · rw [nilElemCo_succ_zero, ← mul_assoc, ih (by omega), mul_assoc,
        h.dot_comm b n hb (by omega), mul_assoc]
    · rw [nilElemCo_succ_succ, mul_add, add_mul, ih (by omega), ← mul_assoc, ih (by omega),
        mul_assoc, h.dot_comm b n hb (by omega), mul_assoc]

/-- A crossing of strands beyond the first `n` commutes with the elementary symmetric
polynomials in the first `n` dots. -/
theorem cross_mul_nilElemCo_of_le {n b : ℕ} (hn : n ≤ b) (hb : b + 1 < N) (s : ℕ) :
    T b * nilElemCo X n s = nilElemCo X n s * T b := by
  induction n generalizing s with
  | zero => rcases s with _ | s <;> simp [nilElemCo]
  | succ n ih =>
    have hX := h.cross_dot b n hb (by omega) (by omega) (by omega)
    rcases s with _ | s
    · rw [nilElemCo_succ_zero, ← mul_assoc, ih (by omega), mul_assoc, hX, mul_assoc]
    · rw [nilElemCo_succ_succ, mul_add, add_mul, ih (by omega), ← mul_assoc, ih (by omega),
        mul_assoc, hX, mul_assoc]

/-- A crossing commutes with the sum of the dots on its two strands. -/
theorem cross_mul_add {a : ℕ} (ha : a + 1 < N) :
    T a * (X a + X (a + 1)) = (X a + X (a + 1)) * T a := by
  have h1 := h.cross_dot_lo a ha
  have h2 := h.dot_cross_lo a ha
  rw [mul_add, add_mul, h1, h2]
  abel

/-- A crossing of two of the first `n` strands commutes with the elementary symmetric
polynomials in the first `n` dots. -/
theorem cross_mul_nilElemCo {n a : ℕ} (ha : a + 1 < n) (hn : n ≤ N) (s : ℕ) :
    T a * nilElemCo X n s = nilElemCo X n s * T a := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge (a + 1) n with h1 | h1
    · have hX := h.cross_dot a n (by omega) (by omega) (by omega) (by omega)
      rcases s with _ | s
      · rw [nilElemCo_succ_zero, ← mul_assoc, ih h1 (by omega), mul_assoc, hX, mul_assoc]
      · rw [nilElemCo_succ_succ, mul_add, add_mul, ih h1 (by omega), ← mul_assoc,
          ih h1 (by omega), mul_assoc, hX, mul_assoc]
    · obtain rfl : n = a + 1 := by omega
      have hE := fun s => h.cross_mul_nilElemCo_of_le (n := a) le_rfl (by omega) s
      have hp := h.cross_mul_pair (a := a) (by omega)
      have hs := h.cross_mul_add (a := a) (by omega)
      rcases s with _ | _ | s
      · have e : nilElemCo X (a + 1 + 1) 0 = nilElemCo X a 0 * (X a * X (a + 1)) := by
          rw [nilElemCo_succ_zero, nilElemCo_succ_zero, mul_assoc]
        rw [e, ← mul_assoc, hE, mul_assoc, hp]
        simp only [mul_assoc]
      · have e : nilElemCo X (a + 1 + 1) 1 =
            nilElemCo X a 0 * (X a + X (a + 1)) + nilElemCo X a 1 * (X a * X (a + 1)) := by
          rw [nilElemCo_succ_succ, nilElemCo_succ_zero, nilElemCo_succ_succ, mul_add, add_mul,
            mul_assoc]
          abel
        rw [e, mul_add, add_mul, ← mul_assoc, hE, mul_assoc, hs, ← mul_assoc (T a), hE,
          mul_assoc, hp]
        simp only [mul_assoc]
      · have e : nilElemCo X (a + 1 + 1) (s + 1 + 1) = nilElemCo X a s +
            nilElemCo X a (s + 1) * (X a + X (a + 1)) +
            nilElemCo X a (s + 1 + 1) * (X a * X (a + 1)) := by
          rw [nilElemCo_succ_succ, nilElemCo_succ_succ, nilElemCo_succ_succ, mul_add, add_mul,
            mul_assoc]
          abel
        rw [e, mul_add, mul_add, add_mul, add_mul, hE, ← mul_assoc, hE, mul_assoc, hs,
          ← mul_assoc (T a), hE, mul_assoc, hp]
        simp only [mul_assoc]

/-- The power rule for a crossing and the dot on its second strand. -/
theorem dot_succ_pow_mul_cross {a : ℕ} (ha : a + 1 < N) (t : ℕ) :
    X (a + 1) ^ t * T a =
      T a * X a ^ t - ∑ p ∈ Finset.range t, X (a + 1) ^ (t - 1 - p) * X a ^ p := by
  have h1 : X (a + 1) * T a = T a * X a - 1 := by
    rw [h.cross_dot_lo a ha]
    abel
  induction t with
  | zero => simp
  | succ t ih =>
    have e : ∑ p ∈ Finset.range t, X (a + 1) * (X (a + 1) ^ (t - 1 - p) * X a ^ p) =
        ∑ p ∈ Finset.range t, X (a + 1) ^ (t + 1 - 1 - p) * X a ^ p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' := Finset.mem_range.1 hp
      rw [← mul_assoc, ← pow_succ']
      congr 2
      omega
    rw [pow_succ', mul_assoc, ih, mul_sub, ← mul_assoc, h1, sub_mul, one_mul, mul_assoc,
      ← pow_succ', Finset.mul_sum, e, Finset.sum_range_succ]
    simp
    abel

/-- The longest word on `n + 1` strands is the cycle `T 0 * ⋯ * T (n - 1)` times the longest
word on `n` strands. -/
theorem nilLong_succ_eq_nilCycUp_mul {n : ℕ} (hn : n + 1 ≤ N) :
    nilLong T (n + 1) = nilCycUp T n * nilLong T n := by
  induction n with
  | zero => simp [nilLong, nilCycUp, nilCyc]
  | succ n ih =>
    have e1 : nilLong T (n + 1 + 1) = nilCycUp T n * (nilLong T n * T n) * nilCyc T n := by
      rw [nilLong_succ, ih (by omega), nilCyc_succ]
      simp only [mul_assoc]
    rw [e1, ← h.cross_mul_nilLong_comm le_rfl (by omega), nilCycUp_succ, nilLong_succ]
    simp only [mul_assoc]

/-- A power of a dot beyond the first `m` strands commutes with the longest word on `m`
strands. -/
theorem nilLong_mul_dot_pow_comm {m b : ℕ} (hm : m ≤ b) (hb : b < N) (q : ℕ) :
    nilLong T m * X b ^ q = X b ^ q * nilLong T m := by
  refine nilLong_mul_comm T fun a ha => ?_
  exact ((show Commute (T a) (X b) from
    h.cross_dot a b (by omega) hb (by omega) (by omega)).pow_right q).eq

/-- The pairing of the powers of the last dot with the elementary symmetric polynomials in the
other dots: `L * X n ^ t * e_{n - s}(X 0, …, X (n - 1)) * (T (n - 1) ⋯ T 0)` is `(-1) ^ s • L`
for `s = t` and zero otherwise, where `L` is the longest word on `n + 1` strands and
`t ≤ n`. -/
theorem nilLong_mul_pow_mul_nilElemCo_mul_nilCyc {n : ℕ} (hn : n + 1 ≤ N) (s : ℕ) {t : ℕ}
    (ht : t ≤ n) :
    nilLong T (n + 1) * X n ^ t * nilElemCo X n s * nilCyc T n =
      if s = t then ((-1 : ℤ) ^ s) • nilLong T (n + 1) else 0 := by
  induction n generalizing s t with
  | zero =>
    obtain rfl : t = 0 := by omega
    rcases s with _ | s
    · simp [nilLong, nilCyc, nilElemCo]
    · simp [nilElemCo]
  | succ n ih =>
    have hLT : nilLong T (n + 1 + 1) * T n = 0 := h.nilLong_mul_cross (by omega) hn
    have hXX : X (n + 1) * X n = X n * X (n + 1) := h.dot_comm _ _ (by omega) (by omega)
    have key : ∀ (q p s : ℕ), p ≤ n →
        nilLong T (n + 1 + 1) * X (n + 1) ^ q * X n ^ p * nilElemCo X n s * nilCyc T n =
          if s = p then ((-1 : ℤ) ^ s) • (nilLong T (n + 1 + 1) * X (n + 1) ^ q) else 0 := by
      intro q p s hp
      have e : nilLong T (n + 1 + 1) * X (n + 1) ^ q =
          nilCycUp T (n + 1) * X (n + 1) ^ q * nilLong T (n + 1) := by
        rw [h.nilLong_succ_eq_nilCycUp_mul hn, mul_assoc,
          h.nilLong_mul_dot_pow_comm le_rfl (by omega), mul_assoc]
      calc nilLong T (n + 1 + 1) * X (n + 1) ^ q * X n ^ p * nilElemCo X n s * nilCyc T n
          = nilCycUp T (n + 1) * X (n + 1) ^ q *
              (nilLong T (n + 1) * X n ^ p * nilElemCo X n s * nilCyc T n) := by
            rw [e]; simp only [mul_assoc]
        _ = _ := by
            rw [ih (by omega) s hp, e]
            split_ifs
            · rw [mul_smul_comm]
            · rw [mul_zero]
    have hRa : nilLong T (n + 1 + 1) * X (n + 1) ^ t * T n =
        -∑ p ∈ Finset.range t, nilLong T (n + 1 + 1) * X (n + 1) ^ (t - 1 - p) * X n ^ p := by
      rw [mul_assoc, h.dot_succ_pow_mul_cross (by omega) t, mul_sub, ← mul_assoc, hLT, zero_mul,
        zero_sub, Finset.mul_sum]
      simp only [mul_assoc]
    have hRb : nilLong T (n + 1 + 1) * X (n + 1) ^ t * X n * T n =
        nilLong T (n + 1 + 1) * X (n + 1) ^ t -
          ∑ p ∈ Finset.range t, nilLong T (n + 1 + 1) * X (n + 1) ^ (t - p) * X n ^ p := by
      have e : ∀ p ∈ Finset.range t,
          nilLong T (n + 1 + 1) * X (n + 1) ^ (t - 1 - p) * X n ^ p * X (n + 1) =
            nilLong T (n + 1 + 1) * X (n + 1) ^ (t - p) * X n ^ p := by
        intro p hp
        have hp' := Finset.mem_range.1 hp
        have hc : X n ^ p * X (n + 1) = X (n + 1) * X n ^ p :=
          ((show Commute (X (n + 1)) (X n) from hXX).pow_right p).eq.symm
        rw [mul_assoc, hc, ← mul_assoc, mul_assoc (nilLong T (n + 1 + 1)), ← pow_succ,
          show t - 1 - p + 1 = t - p by omega]
      rw [mul_assoc _ (X n), h.dot_cross_lo n (by omega), mul_add, mul_one, ← mul_assoc, hRa,
        neg_mul, Finset.sum_mul, Finset.sum_congr rfl e]
      abel
    have hET : ∀ s, nilElemCo X n s * T n = T n * nilElemCo X n s := fun s =>
      (h.cross_mul_nilElemCo_of_le le_rfl (by omega) s).symm
    have hEX : ∀ s, nilElemCo X n s * X n = X n * nilElemCo X n s := fun s =>
      (h.dot_mul_nilElemCo (by omega) (by omega) s).symm
    rcases s with _ | s
    · have e : nilLong T (n + 1 + 1) * X (n + 1) ^ t * nilElemCo X (n + 1) 0 *
          nilCyc T (n + 1) =
          nilLong T (n + 1 + 1) * X (n + 1) ^ t * X n * T n * nilElemCo X n 0 * nilCyc T n := by
        rw [nilElemCo_succ_zero, nilCyc_succ, hEX]
        simp only [mul_assoc]
        rw [← mul_assoc (nilElemCo X n 0) (T n), hET, mul_assoc]
      have k0 := key t 0 0 (by omega)
      rw [pow_zero, mul_one] at k0
      rw [e, hRb, sub_mul, sub_mul, Finset.sum_mul, Finset.sum_mul, k0,
        Finset.sum_congr rfl fun p hp => key (t - p) p 0
          (by have := Finset.mem_range.1 hp; omega), Finset.sum_ite_eq]
      rcases t with _ | t <;> simp
    · have e : nilLong T (n + 1 + 1) * X (n + 1) ^ t * nilElemCo X (n + 1) (s + 1) *
          nilCyc T (n + 1) =
          nilLong T (n + 1 + 1) * X (n + 1) ^ t * T n * nilElemCo X n s * nilCyc T n +
            nilLong T (n + 1 + 1) * X (n + 1) ^ t * X n * T n * nilElemCo X n (s + 1) *
              nilCyc T n := by
        rw [nilElemCo_succ_succ, nilCyc_succ, hEX, mul_add, add_mul]
        congr 1
        · simp only [mul_assoc]
          rw [← mul_assoc (nilElemCo X n s) (T n), hET, mul_assoc]
        · simp only [mul_assoc]
          rw [← mul_assoc (nilElemCo X n (s + 1)) (T n), hET, mul_assoc]
      have k0 := key t 0 (s + 1) (by omega)
      rw [pow_zero, mul_one] at k0
      rw [e, hRa, hRb, neg_mul, neg_mul, sub_mul, sub_mul, Finset.sum_mul, Finset.sum_mul,
        Finset.sum_mul, Finset.sum_mul, k0,
        Finset.sum_congr rfl fun p hp => key (t - 1 - p) p s
          (by have := Finset.mem_range.1 hp; omega),
        Finset.sum_congr rfl fun p hp => key (t - p) p (s + 1)
          (by have := Finset.mem_range.1 hp; omega),
        Finset.sum_ite_eq, Finset.sum_ite_eq, if_neg (Nat.succ_ne_zero s)]
      simp only [Finset.mem_range]
      rcases lt_trichotomy (s + 1) t with h1 | h1 | h1
      · rw [if_pos (by omega), if_pos h1, if_neg (by omega),
          show t - 1 - s = t - (s + 1) by omega, pow_succ]
        simp
      · subst h1
        simp [pow_succ]
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        simp

/-- The alternating sum of the `X n ^ s * L * e_{n - s}(X 0, …, X (n - 1))`, `s ≤ n`, for the
longest word `L` on `n + 1` strands, is the longest word on `n` strands. -/
theorem sum_pow_mul_nilLong_mul_nilElemCo {n : ℕ} (hn : n + 1 ≤ N) :
    ∑ s ∈ Finset.range (n + 1),
        ((-1 : ℤ) ^ s) • (X n ^ s * nilLong T (n + 1) * nilElemCo X n s) = nilLong T n := by
  rcases n with _ | m
  · simp [nilLong, nilCyc, nilElemCo]
  · have e1 : ∀ s, X (m + 1) ^ s * nilLong T (m + 1 + 1) * nilElemCo X (m + 1) s =
        nilLong T (m + 1) * (X (m + 1) ^ s * T m * nilElemCo X (m + 1) s) * nilCyc T m := by
      intro s
      have hc : nilCyc T m * nilElemCo X (m + 1) s = nilElemCo X (m + 1) s * nilCyc T m :=
        nilCyc_mul_comm T fun a ha => h.cross_mul_nilElemCo (by omega) (by omega) s
      rw [nilLong_succ, nilCyc_succ]
      simp only [mul_assoc]
      rw [hc, ← mul_assoc (X (m + 1) ^ s) (nilLong T (m + 1)),
        ← h.nilLong_mul_dot_pow_comm le_rfl (by omega) s, mul_assoc]
    have e2 : ∑ s ∈ Finset.range (m + 2),
        ((-1 : ℤ) ^ s) • (X (m + 1) ^ s * nilLong T (m + 1 + 1) * nilElemCo X (m + 1) s) =
        nilLong T (m + 1) * (∑ s ∈ Finset.range (m + 2),
          ((-1 : ℤ) ^ s) • (X (m + 1) ^ s * T m * nilElemCo X (m + 1) s)) * nilCyc T m := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [e1, mul_smul_comm, smul_mul_assoc]
    have hET : ∀ s, T m * nilElemCo X m s = nilElemCo X m s * T m := fun s =>
      h.cross_mul_nilElemCo_of_le le_rfl (by omega) s
    have e3 : ∑ s ∈ Finset.range (m + 1),
        ((-1 : ℤ) ^ s) • (X (m + 1) ^ s * T m * nilElemCo X m s) =
        (∑ s ∈ Finset.range (m + 1), ((-1 : ℤ) ^ s) • (X (m + 1) ^ s * nilElemCo X m s)) *
          T m := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [smul_mul_assoc, mul_assoc, mul_assoc, hET]
    have e4 : (∑ s ∈ Finset.range (m + 1),
        ((-1 : ℤ) ^ s) • (X (m + 1) ^ s * nilElemCo X m s)) * X (m + 1) =
        X (m + 1) * ∑ s ∈ Finset.range (m + 1),
          ((-1 : ℤ) ^ s) • (X (m + 1) ^ s * nilElemCo X m s) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, mul_assoc,
        ← h.dot_mul_nilElemCo (n := m) (b := m + 1) (by omega) (by omega) s, ← mul_assoc,
        ← mul_assoc, ← pow_succ, ← pow_succ']
    have e5 : nilLong T (m + 1) * (∑ s ∈ Finset.range (m + 1),
        ((-1 : ℤ) ^ s) • (X (m + 1) ^ s * nilElemCo X m s)) * nilCyc T m = nilLong T (m + 1) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_eq_single 0]
      · have k := h.nilLong_mul_pow_mul_nilElemCo_mul_nilCyc (n := m) (by omega) 0
          (t := 0) (Nat.zero_le _)
        rw [pow_zero, mul_one, if_pos rfl, pow_zero, one_smul] at k
        rw [pow_zero, one_smul, pow_zero, one_mul, k]
      · intro s _ hs
        have k := h.nilLong_mul_pow_mul_nilElemCo_mul_nilCyc (n := m) (by omega) s
          (t := 0) (Nat.zero_le _)
        rw [pow_zero, mul_one, if_neg hs] at k
        rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc,
          h.nilLong_mul_dot_pow_comm le_rfl (by omega) s, mul_assoc, mul_assoc,
          ← mul_assoc (nilLong T (m + 1)), k, mul_zero, smul_zero]
      · intro h0
        exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h0
    rw [e2, sum_pow_mul_nilElemCo_succ X (X (m + 1)) (T m) m, e3, mul_assoc _ (T m) (X m),
      h.cross_dot_lo m (by omega), mul_add, mul_one, ← mul_assoc _ (X (m + 1)) (T m), e4,
      ← mul_assoc (X (m + 1)), add_sub_cancel_left, e5]

end IsNilHecke

section Graded

variable (D : ℤ → AddSubgroup A) (c : ℤ)

/-- In a ring with subgroups `D m` such that `1 ∈ D 0` and `D m * D n ⊆ D (m + n)`, the `s`-th
power of an element of `D c` is in `D (s * c)`. -/
theorem pow_mem_of_graded (h1 : (1 : A) ∈ D 0)
    (hmul : ∀ m n x y, x ∈ D m → y ∈ D n → x * y ∈ D (m + n)) {x : A} (hx : x ∈ D c) (s : ℕ) :
    x ^ s ∈ D (s * c) := by
  induction s with
  | zero => simpa using h1
  | succ s ih =>
    have e : ((s + 1 : ℕ) : ℤ) * c = s * c + c := by push_cast; ring
    rw [pow_succ, e]
    exact hmul _ _ _ _ ih hx

/-- In a ring with subgroups `D m` such that `1 ∈ D 0` and `D m * D n ⊆ D (m + n)`, the
elementary symmetric polynomial of degree `n - s` in elements of `D c` is in
`D ((n - s) * c)`. -/
theorem nilElemCo_mem_of_graded (h1 : (1 : A) ∈ D 0)
    (hmul : ∀ m n x y, x ∈ D m → y ∈ D n → x * y ∈ D (m + n)) {N : ℕ}
    (hX : ∀ a, a < N → X a ∈ D c) {n s : ℕ} (hn : n ≤ N) (hs : s ≤ n) :
    nilElemCo X n s ∈ D (((n : ℤ) - s) * c) := by
  induction n generalizing s with
  | zero =>
    obtain rfl : s = 0 := by omega
    simpa [nilElemCo] using h1
  | succ n ih =>
    rcases s with _ | s
    · have e : (((n + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) * c = ((n : ℤ) - ((0 : ℕ) : ℤ)) * c + c := by
        push_cast; ring
      rw [nilElemCo_succ_zero, e]
      exact hmul _ _ _ _ (ih (by omega) (Nat.zero_le n)) (hX n (by omega))
    · rw [nilElemCo_succ_succ]
      refine (D _).add_mem ?_ ?_
      · have e : (((n + 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ)) * c = ((n : ℤ) - (s : ℤ)) * c := by
          push_cast; ring
        rw [e]
        exact ih (by omega) (by omega)
      · rcases Nat.lt_or_ge s n with h2 | h2
        · have e : (((n + 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ)) * c =
              ((n : ℤ) - ((s + 1 : ℕ) : ℤ)) * c + c := by
            push_cast; ring
          rw [e]
          exact hmul _ _ _ _ (ih (by omega) (by omega)) (hX n (by omega))
        · rw [nilElemCo_eq_zero X (by omega), zero_mul]
          exact (D _).zero_mem

end Graded

/-- In a ring with the relations of the nilHecke ring on `N` strands, for `n ≤ N` there are
families `u`, `v` of `n!` polynomials in the first `n` dots, dual for the pairing given by the
longest word `L` on `n` strands: `L * v i * u j * L` is `L` for `i = j` and zero otherwise, and
the sum of the `u i * L * v i` is one. For subgroups `D m` with `1 ∈ D 0`,
`D m * D n ⊆ D (m + n)` and all dots in `D c`, the element `u i` is in `D (e i * c)` and `v i`
is in `D ((n (n - 1) / 2 - e i) * c)`, where the generating function of the degrees `e i` is
the product of the `1 + q + ⋯ + q ^ j` for `j < n`. -/
theorem IsNilHecke.exists_dual_bases {N : ℕ} (h : IsNilHecke X T N) (D : ℤ → AddSubgroup A)
    (c : ℤ) (h1 : (1 : A) ∈ D 0) (hmul : ∀ m n x y, x ∈ D m → y ∈ D n → x * y ∈ D (m + n))
    (hX : ∀ a, a < N → X a ∈ D c) {n : ℕ} (hn : n ≤ N) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (u v : ι → A) (e : ι → ℕ),
      (∀ i j, nilLong T n * v i * u j * nilLong T n = if i = j then nilLong T n else 0) ∧
      ∑ i, u i * nilLong T n * v i = 1 ∧
      (∀ i, u i ∈ D (e i * c)) ∧ (∀ i, v i ∈ D (((n.choose 2 : ℕ) - (e i : ℤ)) * c)) ∧
      ∀ (S : Type) [CommSemiring S] (q : S),
        ∑ i, q ^ e i = ∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1), q ^ s := by
  induction n with
  | zero =>
    refine ⟨Unit, inferInstance, inferInstance, fun _ => 1, fun _ => 1, fun _ => 0,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro i j; simp
    · simp
    · intro i; simpa using h1
    · intro i; simpa using h1
    · intro S _ q; simp
  | succ n ih =>
    obtain ⟨ι, _, _, u, v, e, ho, hs, hu, hv, hc⟩ := ih (by omega)
    have eL : nilLong T (n + 1) = nilCycUp T n * nilLong T n :=
      h.nilLong_succ_eq_nilCycUp_mul hn
    refine ⟨ι × Fin (n + 1), inferInstance, inferInstance,
      fun p => ((-1 : ℤ) ^ (p.2 : ℕ)) • (u p.1 * X n ^ (p.2 : ℕ)),
      fun p => nilElemCo X n p.2 * v p.1, fun p => e p.1 + p.2, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨i, s⟩ ⟨j, t⟩
      have hEL : nilLong T n * nilElemCo X n s = nilElemCo X n s * nilLong T n :=
        nilLong_mul_comm T fun a ha => h.cross_mul_nilElemCo ha (by omega) s
      have hXL := h.nilLong_mul_dot_pow_comm (m := n) (b := n) le_rfl (by omega) t
      have hEX : nilElemCo X n s * X n ^ (t : ℕ) = X n ^ (t : ℕ) * nilElemCo X n s :=
        ((show Commute (X n) (nilElemCo X n s) from
          h.dot_mul_nilElemCo (by omega) (by omega) s).pow_left t).eq.symm
      have e1 : nilLong T (n + 1) * (nilElemCo X n s * v i) *
          (((-1 : ℤ) ^ (t : ℕ)) • (u j * X n ^ (t : ℕ))) * nilLong T (n + 1) =
          ((-1 : ℤ) ^ (t : ℕ)) • (nilCycUp T n * nilElemCo X n s *
            (nilLong T n * v i * u j * nilLong T n) * X n ^ (t : ℕ) * nilCyc T n) := by
        rw [mul_smul_comm, smul_mul_assoc]
        congr 1
        calc nilLong T (n + 1) * (nilElemCo X n s * v i) * (u j * X n ^ (t : ℕ)) *
              nilLong T (n + 1)
            = nilCycUp T n * nilLong T n * (nilElemCo X n s * v i) * (u j * X n ^ (t : ℕ)) *
              (nilLong T n * nilCyc T n) := by rw [← eL, ← nilLong_succ]
          _ = nilCycUp T n * (nilLong T n * nilElemCo X n s) * v i * u j *
              (X n ^ (t : ℕ) * nilLong T n) * nilCyc T n := by simp only [mul_assoc]
          _ = nilCycUp T n * (nilElemCo X n s * nilLong T n) * v i * u j *
              (nilLong T n * X n ^ (t : ℕ)) * nilCyc T n := by rw [hEL, hXL]
          _ = _ := by simp only [mul_assoc]
      show nilLong T (n + 1) * (nilElemCo X n s * v i) *
          (((-1 : ℤ) ^ (t : ℕ)) • (u j * X n ^ (t : ℕ))) * nilLong T (n + 1) = _
      rw [e1, ho i j]
      by_cases hij : i = j
      · subst hij
        have e2 : nilCycUp T n * nilElemCo X n s * nilLong T n * X n ^ (t : ℕ) * nilCyc T n =
            nilLong T (n + 1) * X n ^ (t : ℕ) * nilElemCo X n s * nilCyc T n := by
          calc nilCycUp T n * nilElemCo X n s * nilLong T n * X n ^ (t : ℕ) * nilCyc T n
              = nilCycUp T n * (nilElemCo X n s * nilLong T n) * X n ^ (t : ℕ) *
                nilCyc T n := by simp only [mul_assoc]
            _ = nilCycUp T n * nilLong T n * (nilElemCo X n s * X n ^ (t : ℕ)) *
                nilCyc T n := by rw [← hEL]; simp only [mul_assoc]
            _ = _ := by rw [← eL, hEX]; simp only [mul_assoc]
        rw [if_pos rfl, e2, h.nilLong_mul_pow_mul_nilElemCo_mul_nilCyc hn s
          (Nat.lt_succ_iff.1 t.2)]
        by_cases hst : (s : ℕ) = t
        · have hst' : s = t := Fin.ext hst
          subst hst'
          rw [if_pos rfl, if_pos rfl, ← mul_smul, ← pow_add, ← two_mul, pow_mul]
          simp
        · rw [if_neg hst, smul_zero, if_neg]
          intro hp
          exact hst (congrArg (fun p : ι × Fin (n + 1) => (p.2 : ℕ)) hp)
      · rw [if_neg hij, mul_zero, zero_mul, zero_mul, smul_zero, if_neg]
        intro hp
        exact hij (congrArg Prod.fst hp)
    · have hsum : ∀ i, ∑ s : Fin (n + 1), ((-1 : ℤ) ^ (s : ℕ)) • (u i * X n ^ (s : ℕ)) *
          nilLong T (n + 1) * (nilElemCo X n s * v i) = u i * nilLong T n * v i := by
        intro i
        have h3 := h.sum_pow_mul_nilLong_mul_nilElemCo hn
        rw [← Fin.sum_univ_eq_sum_range (fun s => ((-1 : ℤ) ^ s) •
          (X n ^ s * nilLong T (n + 1) * nilElemCo X n s)) (n + 1)] at h3
        rw [← h3, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
      rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun i _ => hsum i, hs]
    · rintro ⟨i, s⟩
      have he : ((e i + (s : ℕ) : ℕ) : ℤ) * c = e i * c + (s : ℕ) * c := by push_cast; ring
      show ((-1 : ℤ) ^ (s : ℕ)) • (u i * X n ^ (s : ℕ)) ∈ D (((e i + (s : ℕ) : ℕ) : ℤ) * c)
      rw [he]
      exact (D _).zsmul_mem (hmul _ _ _ _ (hu i)
        (pow_mem_of_graded D c h1 hmul (hX n (by omega)) s)) _
    · rintro ⟨i, s⟩
      have he : ((((n + 1).choose 2 : ℕ) : ℤ) - ((e i + (s : ℕ) : ℕ) : ℤ)) * c =
          ((n : ℤ) - ((s : ℕ) : ℤ)) * c + (((n.choose 2 : ℕ) : ℤ) - (e i : ℤ)) * c := by
        rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]
        push_cast; ring
      show nilElemCo X n s * v i ∈ D (((((n + 1).choose 2 : ℕ) : ℤ) -
        ((e i + (s : ℕ) : ℕ) : ℤ)) * c)
      rw [he]
      exact hmul _ _ _ _ (nilElemCo_mem_of_graded D c h1 hmul hX (by omega)
        (Nat.lt_succ_iff.1 s.2)) (hv i)
    · intro S _ q
      rw [Finset.prod_range_succ, ← hc S q, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Fin.sum_univ_eq_sum_range (fun s => q ^ s) (n + 1), Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => pow_add _ _ _

end KLRAlgebra
