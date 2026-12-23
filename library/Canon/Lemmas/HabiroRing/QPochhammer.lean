/-
Basic lemmas on the polynomials `(q)_n`.
-/
import Canon.HabiroRing.QPochhammer
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!
# Basic lemmas on `HabiroRingB.qPochhammer`

The recursion, divisibility between the `(q)_n`, their vanishing at roots of unity, and the
divisibility of `(q)_n` by powers of `q - ζ` for a root of unity `ζ`. These are the facts
used to set up the Habiro ring, its evaluation maps and its Taylor expansions.
-/

namespace HabiroRingB

open Polynomial

/-- `(q)_0 = 1`. -/
@[simp]
theorem qPochhammer_zero : qPochhammer 0 = 1 := by
  unfold qPochhammer
  simp

/-- `(q)_{n+1} = (q)_n (1 - q^{n+1})`. -/
theorem qPochhammer_succ (n : ℕ) :
    qPochhammer (n + 1) = qPochhammer n * (1 - X ^ (n + 1)) := by
  unfold qPochhammer
  simp [Finset.prod_range_succ]

/-- `(q)_m` divides `(q)_n` for `m ≤ n`. -/
theorem qPochhammer_dvd_qPochhammer {m n : ℕ} (h : m ≤ n) : qPochhammer m ∣ qPochhammer n :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.mpr h)

/-- The principal ideals `((q)_n)` decrease with `n`. -/
theorem span_qPochhammer_le {m n : ℕ} (h : m ≤ n) :
    Ideal.span {qPochhammer n} ≤ Ideal.span {qPochhammer m} :=
  Ideal.span_singleton_le_span_singleton.mpr (qPochhammer_dvd_qPochhammer h)

/-- `(q)_n` vanishes at every `ζ` with `ζ ^ r = 1` for some `1 ≤ r ≤ n`. -/
theorem aeval_qPochhammer_eq_zero {A : Type*} [CommRing A] {ζ : A} {r n : ℕ} (hr : 0 < r)
    (hrn : r ≤ n) (hζ : ζ ^ r = 1) : aeval ζ (qPochhammer n) = 0 := by
  unfold qPochhammer
  rw [map_prod]
  refine Finset.prod_eq_zero (i := r - 1) (Finset.mem_range.mpr (by omega)) ?_
  have : r - 1 + 1 = r := by omega
  simp [this, hζ]

/-- Evaluation at an element `ζ` of finite order kills the ideal `((q)_n)` as soon as
`n` is at least the order of `ζ`. -/
theorem aeval_eq_zero_of_mem_span_qPochhammer {A : Type*} [CommRing A] {ζ : A}
    (hζ : IsOfFinOrder ζ) {n : ℕ} (hn : orderOf ζ ≤ n) {p : ℤ[X]}
    (hp : p ∈ Ideal.span {qPochhammer n}) : aeval ζ p = 0 := by
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hp
  rw [map_mul, aeval_qPochhammer_eq_zero (orderOf_pos_iff.mpr hζ) hn (pow_orderOf_eq_one ζ),
    zero_mul]

/-- Over a commutative ring `A`, the image of `(q)_n` is divisible by `(q - ζ)^k` whenever
`ζ ^ r = 1` with `r ≥ 1` and `k * r ≤ n`. -/
theorem X_sub_C_pow_dvd_map_qPochhammer {A : Type*} [CommRing A] {ζ : A} {r : ℕ} (hr : 0 < r)
    (hζ : ζ ^ r = 1) {k n : ℕ} (hkn : k * r ≤ n) :
    (X - C ζ) ^ k ∣ (qPochhammer n).map (Int.castRingHom A) := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact h
      · have : 0 < k * r := Nat.mul_pos h hr
        omega
    simp
  | succ m ih =>
    rw [qPochhammer_succ, Polynomial.map_mul]
    by_cases hm : k * r ≤ m
    · exact Dvd.dvd.mul_right (ih hm) _
    · have hm' : m + 1 = k * r := by omega
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by
        rcases Nat.eq_zero_or_pos k with h | h
        · simp [h] at hm'
        · omega⟩
      have hkm : k' * r ≤ m := by
        have : (k' + 1) * r = k' * r + r := by ring
        omega
      rw [pow_succ]
      refine mul_dvd_mul (ih hkm) ?_
      have h1 : (X - C ζ) ∣ (X : A[X]) ^ (m + 1) - C ζ ^ (m + 1) := sub_dvd_pow_sub_pow _ _ _
      have h2 : ζ ^ (m + 1) = 1 := by rw [hm', mul_comm, pow_mul, hζ, one_pow]
      rw [← C_pow, h2, C_1] at h1
      have : ((1 : ℤ[X]) - X ^ (m + 1)).map (Int.castRingHom A) = -(X ^ (m + 1) - 1) := by
        simp
      rw [this]
      exact (dvd_neg.mpr h1)

/-- `(q - 1)^n` divides `(q)_n` in `ℤ[q]`. -/
theorem X_sub_one_pow_dvd_qPochhammer (n : ℕ) : ((X : ℤ[X]) - 1) ^ n ∣ qPochhammer n := by
  have h := X_sub_C_pow_dvd_map_qPochhammer (A := ℤ) (ζ := 1) (r := 1) Nat.one_pos (pow_one 1)
    (k := n) (n := n) (by simp)
  simpa using h

/-- The constant coefficient of `(q)_n` is `1`. -/
theorem coeff_zero_qPochhammer' (n : ℕ) : (qPochhammer n).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero]
  unfold qPochhammer
  simp [eval_prod]

/-- The expansion at `ζ` of a multiple of `(q)_n` has no terms of degree `< k` in `q - ζ`,
provided `ζ` has finite order and `k * orderOf ζ ≤ n`. -/
theorem coeff_taylor_eq_zero_of_mem_span_qPochhammer {A : Type*} [CommRing A] {ζ : A}
    (hζ : IsOfFinOrder ζ) {k n : ℕ} (hkn : k * orderOf ζ ≤ n) {p : ℤ[X]}
    (hp : p ∈ Ideal.span {qPochhammer n}) {j : ℕ} (hj : j < k) :
    (taylor ζ (p.map (Int.castRingHom A))).coeff j = 0 := by
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hp
  obtain ⟨u, hu⟩ := X_sub_C_pow_dvd_map_qPochhammer (orderOf_pos_iff.mpr hζ)
    (pow_orderOf_eq_one ζ) hkn
  have hX : taylor ζ ((X - C ζ) ^ k) = X ^ k := by
    rw [taylor_pow]
    simp [taylor_apply]
  rw [Polynomial.map_mul, hu, taylor_mul, taylor_mul, hX, mul_assoc, coeff_X_pow_mul']
  simp [Nat.not_le.mpr hj]

/-- Polynomials congruent modulo `(q)_n` have the same coefficients of `(q - ζ)^j`, `j < k`, in
their expansions at `ζ`, provided `ζ` has finite order and `k * orderOf ζ ≤ n`. -/
theorem coeff_taylor_eq_of_sub_mem_span_qPochhammer {A : Type*} [CommRing A] {ζ : A}
    (hζ : IsOfFinOrder ζ) {k n : ℕ} (hkn : k * orderOf ζ ≤ n) {p r : ℤ[X]}
    (h : p - r ∈ Ideal.span {qPochhammer n}) {j : ℕ} (hj : j < k) :
    (taylor ζ (p.map (Int.castRingHom A))).coeff j =
      (taylor ζ (r.map (Int.castRingHom A))).coeff j := by
  have := coeff_taylor_eq_zero_of_mem_span_qPochhammer (A := A) hζ hkn h hj
  rwa [Polynomial.map_sub, map_sub, coeff_sub, sub_eq_zero] at this

end HabiroRingB
