import Canon.Published3.KashaevInvariant.SixOne
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The double sum for the knot `6₁`

The triple sum of Kashaev for the knot `6₁` reduces to a double sum: the sum over the terms with a
given value of `m - k - l` is a Gaussian binomial coefficient.

## Main statements

* `Published3.KashaevInvariant.sixOne_eq_sum`: the value as a double sum.
* `Published3.KashaevInvariant.conj_sixOne`: its complex conjugate, in the form that belongs to the
  mirror image.
-/

namespace Published3.KashaevInvariant

open Finset ComplexConjugate

/-- The product `(x)_(n+1)` has one factor more than `(x)_n`. -/
theorem qPochhammerSelf_succ {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    qPochhammerSelf x (n + 1) = qPochhammerSelf x n * (1 - x ^ (n + 1)) :=
  prod_Icc_succ_top (by omega) _

/-- The product `(x)_0` is empty. -/
theorem qPochhammerSelf_zero {R : Type*} [CommRing R] (x : R) : qPochhammerSelf x 0 = 1 := rfl

/-- At a root of unity of order `N` the products `(q)_n` with `n < N` do not vanish. -/
theorem qPochhammerSelf_ne_zero {q : ℂ} {N n : ℕ} (hq : IsPrimitiveRoot q N) (hn : n < N) :
    qPochhammerSelf q n ≠ 0 := by
  refine prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2 fun h => ?_
  obtain ⟨h1, h2⟩ := mem_Icc.1 hi
  exact hq.pow_ne_one_of_pos_of_lt (by omega) (by omega) h.symm

/-- Cancelling the last factor of a denominator. -/
private theorem cancel_factor {a b c y : ℂ} (ha : a ≠ 0) :
    a * (y / (b * (c * a))) = y / (b * c) := by
  rw [← mul_assoc, mul_div_assoc', mul_comm a y, mul_div_mul_right _ _ ha]

/-- Reduction of one index: with `c l = 1 / (q⁻¹)_l` the sum of `x ^ l c l / (q)_(M-l)` over `l ≤ M`
is the product of the quotients `(1 - q ^ j x) / (1 - q ^ j)`. -/
theorem sum_pow_div {q : ℂ} (hq : q ≠ 0) (x : ℂ) :
    ∀ M : ℕ, (∀ n ≤ M, qPochhammerSelf q n ≠ 0) → (∀ n ≤ M, qPochhammerSelf q⁻¹ n ≠ 0) →
      (∑ l ∈ range (M + 1), x ^ l / (qPochhammerSelf q (M - l) * qPochhammerSelf q⁻¹ l)) *
        qPochhammerSelf q M = ∏ j ∈ range M, (1 - q ^ (j + 1) * x) := by
  intro M
  induction M with
  | zero => intro _ _; simp [qPochhammerSelf_zero]
  | succ M ih =>
    intro h h'
    have ih' := ih (fun n hn => h n (by omega)) (fun n hn => h' n (by omega))
    set S : ℂ := ∑ l ∈ range (M + 1),
      x ^ l / (qPochhammerSelf q (M - l) * qPochhammerSelf q⁻¹ l) with hS
    have e1 : ∑ l ∈ range (M + 2), (1 - q ^ (M + 1 - l)) *
        (x ^ l / (qPochhammerSelf q (M + 1 - l) * qPochhammerSelf q⁻¹ l)) = S := by
      rw [sum_range_succ]
      simp only [Nat.sub_self, pow_zero, sub_self, zero_mul, add_zero, hS]
      refine sum_congr rfl fun l hl => ?_
      have hl' : l ≤ M := by have := mem_range.1 hl; omega
      have hs : M + 1 - l = (M - l) + 1 := by omega
      have n1 := h (M - l + 1) (by omega)
      rw [qPochhammerSelf_succ] at n1
      rw [hs, qPochhammerSelf_succ, mul_comm (_ * _) (qPochhammerSelf q⁻¹ l),
        cancel_factor (right_ne_zero_of_mul n1), mul_comm (qPochhammerSelf q⁻¹ l)]
    have e2 : ∑ l ∈ range (M + 2), (1 - q⁻¹ ^ l) *
        (x ^ l / (qPochhammerSelf q (M + 1 - l) * qPochhammerSelf q⁻¹ l)) = x * S := by
      rw [sum_range_succ']
      simp only [pow_zero, sub_self, zero_mul, add_zero, hS, mul_sum]
      refine sum_congr rfl fun l hl => ?_
      have hl' : l ≤ M := by have := mem_range.1 hl; omega
      have n1 := h' (l + 1) (by omega)
      rw [qPochhammerSelf_succ] at n1
      rw [Nat.add_sub_add_right, qPochhammerSelf_succ, cancel_factor (right_ne_zero_of_mul n1),
        pow_succ', mul_div_assoc]
    have e3 : (1 - q ^ (M + 1)) * (∑ l ∈ range (M + 2),
        x ^ l / (qPochhammerSelf q (M + 1 - l) * qPochhammerSelf q⁻¹ l)) =
          (1 - q ^ (M + 1) * x) * S := by
      have : ∀ l ∈ range (M + 2), (1 - q ^ (M + 1 - l)) *
          (x ^ l / (qPochhammerSelf q (M + 1 - l) * qPochhammerSelf q⁻¹ l)) =
          (1 - q ^ (M + 1)) *
            (x ^ l / (qPochhammerSelf q (M + 1 - l) * qPochhammerSelf q⁻¹ l)) +
          q ^ (M + 1) * ((1 - q⁻¹ ^ l) *
            (x ^ l / (qPochhammerSelf q (M + 1 - l) * qPochhammerSelf q⁻¹ l))) := by
        intro l hl
        have hl' : l ≤ M + 1 := by have := mem_range.1 hl; omega
        have hp : q ^ (M + 1) * q⁻¹ ^ l = q ^ (M + 1 - l) := by
          rw [inv_pow, pow_sub₀ q hq hl']
        rw [← hp]
        ring
      rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, ← mul_sum, e2] at e1
      linear_combination e1
    rw [prod_range_succ, ← ih', qPochhammerSelf_succ]
    linear_combination qPochhammerSelf q M * e3

/-- A product of consecutive factors as a quotient. -/
theorem qPochhammerSelf_add {R : Type*} [CommRing R] (x : R) (i M : ℕ) :
    qPochhammerSelf x i * ∏ j ∈ range M, (1 - x ^ (j + 1) * x ^ i) = qPochhammerSelf x (M + i) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [prod_range_succ, ← mul_assoc, ih, add_right_comm, qPochhammerSelf_succ, ← pow_add,
      add_right_comm]

/-- The complex conjugate of `(ω)_n` is `(ω⁻¹)_n`. -/
theorem conj_qPochhammerSelf {q : ℂ} (hq : ‖q‖ = 1) (n : ℕ) :
    conj (qPochhammerSelf q n) = qPochhammerSelf q⁻¹ n := by
  simp [qPochhammerSelf, map_prod, Complex.inv_eq_conj hq]

/-- The root of unity `exp (2πi / N)` has order `N`. -/
theorem isPrimitiveRoot_expPrimitiveRoot {N : ℕ} (hN : N ≠ 0) :
    IsPrimitiveRoot (Complex.expPrimitiveRoot N) N :=
  Complex.isPrimitiveRoot_exp N hN

/-- **The double sum for the knot `6₁`**: the terms of the triple sum with `m - k - l = i` add up to
`|(ω)_m|² ω ^ (i (i + 1))` times the Gaussian binomial coefficient of `m` and `i`. -/
theorem sixOne_eq_sum (N : ℕ) :
    sixOne N = ∑ m ∈ range N, ∑ i ∈ range (m + 1),
      ‖qPochhammerSelf (Complex.expPrimitiveRoot N) m‖ ^ 2 *
        (qPochhammerSelf (Complex.expPrimitiveRoot N) m /
          (qPochhammerSelf (Complex.expPrimitiveRoot N) i *
            qPochhammerSelf (Complex.expPrimitiveRoot N) (m - i))) *
        Complex.expPrimitiveRoot N ^ (i * (i + 1)) := by
  unfold sixOne
  dsimp only
  refine sum_congr rfl fun m hm => ?_
  have hmN : m < N := mem_range.1 hm
  have hq := isPrimitiveRoot_expPrimitiveRoot (by omega : N ≠ 0)
  set q := Complex.expPrimitiveRoot N
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hq1 : ‖q‖ = 1 := hq.norm'_eq_one (by omega)
  have hP : ∀ n < N, qPochhammerSelf q n ≠ 0 := fun n hn => qPochhammerSelf_ne_zero hq hn
  have hP' : ∀ n < N, qPochhammerSelf q⁻¹ n ≠ 0 := fun n hn => qPochhammerSelf_ne_zero hq.inv hn
  have key : ∀ i ∈ range (m + 1), ‖qPochhammerSelf q m‖ ^ 2 *
      (qPochhammerSelf q m / (qPochhammerSelf q i * qPochhammerSelf q (m - i))) *
        q ^ (i * (i + 1)) = ∑ l ∈ range (m - i + 1), ‖qPochhammerSelf q m‖ ^ 2 /
          (qPochhammerSelf q (m - i - l) * conj (qPochhammerSelf q l)) * q ^ (i * (i + l + 1)) := by
    intro i hi
    have him : i ≤ m := by have := mem_range.1 hi; omega
    have h := sum_pow_div hq0 (q ^ i) (m - i) (fun n hn => hP n (by omega))
      (fun n hn => hP' n (by omega))
    have h2 := qPochhammerSelf_add q i (m - i)
    rw [← h, Nat.sub_add_cancel him] at h2
    have h3 := hP i (by omega)
    have h4 := hP (m - i) (by omega)
    rw [← h2, show qPochhammerSelf q i * ((∑ l ∈ range (m - i + 1), (q ^ i) ^ l /
      (qPochhammerSelf q (m - i - l) * qPochhammerSelf q⁻¹ l)) * qPochhammerSelf q (m - i)) /
        (qPochhammerSelf q i * qPochhammerSelf q (m - i)) = ∑ l ∈ range (m - i + 1), (q ^ i) ^ l /
          (qPochhammerSelf q (m - i - l) * qPochhammerSelf q⁻¹ l) by field_simp, h2, mul_sum,
      sum_mul]
    refine sum_congr rfl fun l _ => ?_
    rw [conj_qPochhammerSelf hq1, ← pow_mul, show i * (i + l + 1) = i * l + i * (i + 1) by ring,
      pow_add]
    ring
  rw [sum_congr rfl key, sum_sigma', sum_sigma']
  refine sum_nbij' (fun x => ⟨m - x.1 - x.2, x.2⟩) (fun x => ⟨m - x.1 - x.2, x.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, l⟩ h
    simp only [mem_sigma, mem_range] at h ⊢
    omega
  · rintro ⟨k, l⟩ h
    simp only [mem_sigma, mem_range] at h ⊢
    omega
  · rintro ⟨k, l⟩ h
    simp only [mem_sigma, mem_range] at h
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    omega
  · rintro ⟨k, l⟩ h
    simp only [mem_sigma, mem_range] at h
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    omega
  · rintro ⟨k, l⟩ h
    simp only [mem_sigma, mem_range] at h
    dsimp only
    rw [show m - (m - k - l) - l = k by omega, show m - k - l + l + 1 = m - k + 1 by omega]

/-- The effect of `q ↦ q⁻¹` on Gaussian binomial coefficients, with the denominators multiplied
out. -/
theorem qPochhammerSelf_inv_add {q : ℂ} (hq : q ≠ 0) (a b : ℕ) :
    qPochhammerSelf q⁻¹ (a + b) * (qPochhammerSelf q a * qPochhammerSelf q b) * q ^ (a * b) =
      qPochhammerSelf q (a + b) * (qPochhammerSelf q⁻¹ a * qPochhammerSelf q⁻¹ b) := by
  induction b with
  | zero => simp [qPochhammerSelf_zero, mul_comm]
  | succ b ih =>
    have hinv : ∀ j : ℕ, 1 - q⁻¹ ^ j = -(q⁻¹ ^ j * (1 - q ^ j)) := fun j => by
      rw [mul_sub, mul_one, ← mul_pow, inv_mul_cancel₀ hq, one_pow]
      ring
    have hpow : q⁻¹ ^ (a + b + 1) * q ^ a = q⁻¹ ^ (b + 1) := by
      rw [add_assoc, pow_add, mul_right_comm, ← mul_pow, inv_mul_cancel₀ hq, one_pow, one_mul]
    rw [← add_assoc, qPochhammerSelf_succ, qPochhammerSelf_succ, qPochhammerSelf_succ,
      qPochhammerSelf_succ, hinv, hinv, ← hpow, mul_add, mul_one, pow_add]
    linear_combination
      (-(q⁻¹ ^ (a + b + 1) * q ^ a) * (1 - q ^ (a + b + 1)) * (1 - q ^ (b + 1))) * ih

/-- The complex conjugate of the value for `6₁`, the value that belongs to its mirror image, is the
double sum of `|(ω)_n|² ω ^ (-k (n + 1))` times the Gaussian binomial coefficient of `n` and `k`. -/
theorem conj_sixOne (N : ℕ) :
    conj (sixOne N) = ∑ n ∈ range N, ∑ k ∈ range (n + 1),
      ‖qPochhammerSelf (Complex.expPrimitiveRoot N) n‖ ^ 2 *
        (qPochhammerSelf (Complex.expPrimitiveRoot N) n /
          (qPochhammerSelf (Complex.expPrimitiveRoot N) k *
            qPochhammerSelf (Complex.expPrimitiveRoot N) (n - k))) *
        (Complex.expPrimitiveRoot N ^ (k * (n + 1)))⁻¹ := by
  rw [sixOne_eq_sum, map_sum]
  refine sum_congr rfl fun n hn => ?_
  have hnN : n < N := mem_range.1 hn
  have hq := isPrimitiveRoot_expPrimitiveRoot (by omega : N ≠ 0)
  set q := Complex.expPrimitiveRoot N
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hq1 : ‖q‖ = 1 := hq.norm'_eq_one (by omega)
  rw [map_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := by have := mem_range.1 hk; omega
  have h := qPochhammerSelf_inv_add hq0 k (n - k)
  rw [Nat.add_sub_cancel' hkn] at h
  have hP : ∀ j ≤ n, qPochhammerSelf q j ≠ 0 := fun j hj => qPochhammerSelf_ne_zero hq (by omega)
  have hP' : ∀ j ≤ n, qPochhammerSelf q⁻¹ j ≠ 0 := fun j hj =>
    qPochhammerSelf_ne_zero hq.inv (by omega)
  simp only [map_mul, map_div₀, map_pow, Complex.conj_ofReal, conj_qPochhammerSelf hq1,
    ← Complex.inv_eq_conj hq1]
  have e : k * (n + 1) = k * (n - k) + k * (k + 1) := by
    rw [← mul_add]; congr 1; omega
  rw [inv_pow, e, pow_add, mul_inv, mul_assoc, mul_assoc]
  congr 1
  rw [← mul_assoc]
  congr 1
  rw [← div_eq_mul_inv, div_div, div_eq_div_iff
    (mul_ne_zero (hP' k hkn) (hP' (n - k) (Nat.sub_le _ _)))
    (mul_ne_zero (mul_ne_zero (hP k hkn) (hP (n - k) (Nat.sub_le _ _))) (pow_ne_zero _ hq0)),
    ← mul_assoc, h]

end Published3.KashaevInvariant
