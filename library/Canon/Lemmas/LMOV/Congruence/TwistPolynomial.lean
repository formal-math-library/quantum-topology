/-
Congruences of sums of powers that hold for infinitely many twists.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Roots

/-!
# Congruences that are polynomial in the twist

Modulo a power of an ideal containing `y - 1` the powers `y ^ (t m)` are polynomials in `t`.  In an
algebra over the rationals a congruence `∑ c i y ^ (t m i) ≡ 0` that holds for infinitely many `t`
therefore holds at `t = 0`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Congruence.sum_mem_pow_of_forall_zpow`: the congruence for elements of the ring.
* `LMOV.Congruence.exists_sum_eq_pow_mul_of_forall_zpow`: for coefficients with powers of `e` as
  denominators.
-/

namespace LMOV.Congruence

open Finset

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- A combination of the binomial coefficients `t.choose k` that vanishes for infinitely many `t`
vanishes at `t = 0`. -/
theorem eq_zero_of_sum_choose_smul {V : Type*} [AddCommGroup V] [Module ℚ V] {M : ℕ}
    (a : ℕ → V) {T : Set ℕ} (hT : T.Infinite)
    (h : ∀ t ∈ T, ∑ k ∈ range (M + 1), (t.choose k : ℚ) • a k = 0) : a 0 = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff ℚ (a 0)]
  intro φ
  let P : Polynomial ℚ := ∑ k ∈ range (M + 1),
    Polynomial.C (φ (a k) / k.factorial) * descPochhammer ℚ k
  have hP : ∀ t : ℕ, P.eval (t : ℚ) = φ (∑ k ∈ range (M + 1), (t.choose k : ℚ) • a k) := fun t => by
    rw [map_sum, Polynomial.eval_finsetSum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Nat.cast_choose_eq_descPochhammer_div, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm]
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P <| by
    refine (hT.image (f := fun t : ℕ => (t : ℚ)) (fun _ _ _ _ e => Nat.cast_injective e)).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    simp [Polynomial.IsRoot, hP, h t ht]
  have h0 := hP 0
  rw [hP0, Polynomial.eval_zero, sum_eq_single 0] at h0
  · simpa using h0.symm
  · intro k _ hk
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
  · simp

/-- If `y ≡ 1` modulo `I` and `∑ c i y ^ (t m i)` is in `I ^ M` for infinitely many natural `t`,
then so is `∑ c i`. -/
theorem sum_mem_pow_of_forall_zpow {I : Ideal R} (y : Rˣ) (hy : (y : R) - 1 ∈ I) {α : Type*}
    (s : Finset α) (c : α → R) (m : α → ℤ) (M : ℕ) {T : Set ℕ} (hT : T.Infinite)
    (h : ∀ t ∈ T, ∑ i ∈ s, c i * ((y ^ ((t : ℤ) * m i) : Rˣ) : R) ∈ I ^ M) :
    ∑ i ∈ s, c i ∈ I ^ M := by
  let π := Ideal.Quotient.mk (I ^ M)
  let w : α → R := fun i => ((y ^ m i : Rˣ) : R) - 1
  have hw : ∀ i, w i ∈ I := fun i => by
    have h1 : Units.map (Ideal.Quotient.mk I : R →* R ⧸ I) y = 1 :=
      Units.ext (Ideal.Quotient.eq.2 hy)
    have h2 : Units.map (Ideal.Quotient.mk I : R →* R ⧸ I) (y ^ m i) = 1 := by
      rw [map_zpow, h1, one_zpow]
    exact Ideal.Quotient.eq.1 (congrArg Units.val h2)
  have key : ∀ t : ℕ, π (∑ i ∈ s, c i * ((y ^ ((t : ℤ) * m i) : Rˣ) : R)) =
      ∑ k ∈ range (M + 1), (t.choose k : ℚ) • π (∑ i ∈ s, c i * w i ^ k) := fun t => by
    simp only [Nat.cast_smul_eq_nsmul, map_sum, smul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have hpow : ((y ^ ((t : ℤ) * m i) : Rˣ) : R) = (w i + 1) ^ t := by
      rw [mul_comm, zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val, sub_add_cancel]
    rw [hpow, add_pow, mul_sum, map_sum]
    have hz : ∀ k, M ≤ k → π (w i) ^ k = 0 := fun k hk => by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow (hw i) k)
    have hf : ∀ k, π (c i * (w i ^ k * 1 ^ (t - k) * (t.choose k : R))) =
        t.choose k • π (c i * w i ^ k) := fun k => by
      rw [nsmul_eq_mul, ← map_natCast π, ← map_mul, one_pow, mul_one]
      congr 1
      ring
    rw [sum_congr rfl fun k _ => hf k]
    rcases le_total t M with htM | htM
    · exact sum_subset (range_mono (by omega)) fun k _ hk => by
        rw [Nat.choose_eq_zero_of_lt (by simp at hk; omega), zero_smul]
    · exact (sum_subset (range_mono (by omega)) fun k _ hk => by
        rw [map_mul, map_pow, hz k (by simp at hk; omega), mul_zero, smul_zero]).symm
  have h0 := eq_zero_of_sum_choose_smul (fun k => π (∑ i ∈ s, c i * w i ^ k)) hT fun t ht => by
    rw [← key t, Ideal.Quotient.eq_zero_iff_mem]
    exact h t ht
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simpa [π] using h0

/-- The congruence modulo `e ^ M` as divisibility. -/
theorem pow_dvd_sum_of_forall_zpow {e : R} (y : Rˣ) (hy : e ∣ (y : R) - 1) {α : Type*}
    (s : Finset α) (c : α → R) (m : α → ℤ) (M : ℕ) {T : Set ℕ} (hT : T.Infinite)
    (h : ∀ t ∈ T, e ^ M ∣ ∑ i ∈ s, c i * ((y ^ ((t : ℤ) * m i) : Rˣ) : R)) :
    e ^ M ∣ ∑ i ∈ s, c i := by
  simp only [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow] at hy h ⊢
  exact sum_mem_pow_of_forall_zpow y hy s c m M hT h

variable {K : Type*} [Field K] (f : R →+* K) (hf : Function.Injective f)
include hf

/-- The congruence for coefficients in a field with powers of `e` as denominators. -/
theorem exists_sum_eq_pow_mul_of_forall_zpow {e : R} (he : e ≠ 0) (y : Rˣ)
    (hy : e ∣ (y : R) - 1) {α : Type*} (s : Finset α) (c : α → K) (m : α → ℤ) (M : ℕ)
    (hc : ∀ i ∈ s, ∃ (a : ℕ) (r : R), f e ^ a * c i = f r) {T : Set ℕ} (hT : T.Infinite)
    (h : ∀ t ∈ T, ∃ r : R,
      ∑ i ∈ s, c i * f ((y ^ ((t : ℤ) * m i) : Rˣ) : R) = f (e ^ M * r)) :
    ∃ r : R, ∑ i ∈ s, c i = f (e ^ M * r) := by
  classical
  choose! a r hr using hc
  let A := s.sup a
  have hd : ∀ i ∈ s, f (e ^ (A - a i) * r i) = f e ^ A * c i := fun i hi => by
    rw [map_mul, ← hr i hi, map_pow, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (le_sup hi)]
  have hdvd : e ^ (A + M) ∣ ∑ i ∈ s, e ^ (A - a i) * r i := by
    refine pow_dvd_sum_of_forall_zpow y hy s _ m _ hT fun t ht => ?_
    obtain ⟨x, hx⟩ := h t ht
    refine ⟨x, hf ?_⟩
    rw [map_sum, pow_add, mul_assoc, map_mul f (e ^ A), map_pow, ← hx, mul_sum]
    exact sum_congr rfl fun i hi => by rw [map_mul, hd i hi, mul_assoc]
  obtain ⟨x, hx⟩ := hdvd
  refine ⟨x, mul_left_cancel₀ (pow_ne_zero A ((map_ne_zero_iff f hf).2 he)) ?_⟩
  rw [← map_pow, ← map_mul, ← mul_assoc, ← pow_add, ← hx, map_sum, map_pow, mul_sum]
  exact sum_congr rfl fun i hi => (hd i hi).symm

end LMOV.Congruence
