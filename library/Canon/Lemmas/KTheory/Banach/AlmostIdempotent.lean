/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Choose.Central

/-!
# The idempotent of an almost idempotent element of a Banach algebra

For an element `q` of a complex Banach algebra put `h = q² - q`.  When the series
`∑ (-1)^k C(2k, k) h^k` converges absolutely its sum `s` is the inverse square root of `1 + 4 h`
and `1/2 + (q - 1/2) s` is an idempotent.  It is `q` if `q` is an idempotent, and it commutes
with continuous homomorphisms of algebras.  Absolute convergence holds as soon as one power of
`4 h` has norm less than `1`, so only the spectral radius of `h` matters.

## Main results

* `KTheory.IsAlmostIdempotent`: the absolute convergence of the series.
* `KTheory.spectralIdempotent`: the idempotent, with `KTheory.map_spectralIdempotent`.
* `KTheory.isAlmostIdempotent_of_norm_pow_lt`: the criterion by a power of `h`.
-/

open Filter
open scoped Topology

namespace KTheory

/-- The convolution of the central binomial coefficients with themselves is `4 ^ n`. -/
theorem sum_antidiagonal_centralBinom_mul (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, p.1.centralBinom * p.2.centralBinom = 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    set d := fun m : ℕ => ∑ p ∈ Finset.antidiagonal m, p.1.centralBinom * p.2.centralBinom
    have hswap : ∀ m : ℕ,
        ∑ p ∈ Finset.antidiagonal m, p.2 * (p.1.centralBinom * p.2.centralBinom) =
        ∑ p ∈ Finset.antidiagonal m, p.1 * (p.1.centralBinom * p.2.centralBinom) := fun m => by
      rw [← Finset.Nat.sum_antidiagonal_swap]
      simp [mul_comm]
    have hweight : ∀ m, 2 * ∑ p ∈ Finset.antidiagonal m,
        p.1 * (p.1.centralBinom * p.2.centralBinom) = m * d m := fun m => by
      rw [two_mul]
      nth_rw 2 [← hswap m]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      rw [← add_mul, hp]
    have hstep : ∑ p ∈ Finset.antidiagonal (n + 1),
        p.1 * (p.1.centralBinom * p.2.centralBinom) =
        2 * (2 * ∑ p ∈ Finset.antidiagonal n, p.1 * (p.1.centralBinom * p.2.centralBinom) +
          d n) := by
      rw [Finset.Nat.sum_antidiagonal_succ]
      simp only [zero_mul, zero_add, d, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← mul_assoc, Nat.succ_mul_centralBinom_succ]
      ring
    have h := hweight (n + 1)
    rw [hstep, hweight n] at h
    have hd : d n = 4 ^ n := ih
    rw [hd] at h
    refine Nat.eq_of_mul_eq_mul_left n.succ_pos (h.symm.trans ?_)
    rw [Nat.succ_eq_add_one]
    ring

variable {R S : Type*} [NormedRing R] [NormedAlgebra ℂ R] [NormedRing S] [NormedAlgebra ℂ S]

/-- The series for the inverse square root of `1 + 4 (q² - q)` converges absolutely. -/
def IsAlmostIdempotent (q : R) : Prop :=
  Summable fun k : ℕ => (k.centralBinom : ℝ) * ‖(q * q - q) ^ k‖

/-- The terms of the series for the inverse square root of `1 + 4 (q² - q)`. -/
noncomputable def correctionTerm (q : R) (k : ℕ) : R :=
  ((-1 : ℂ) ^ k * k.centralBinom) • (q * q - q) ^ k

/-- The inverse square root of `1 + 4 (q² - q)`, by its series. -/
noncomputable def correction (q : R) : R :=
  ∑' k, correctionTerm q k

/-- The idempotent near an almost idempotent element `q`. -/
noncomputable def spectralIdempotent (q : R) : R :=
  (1 / 2 : ℂ) • 1 + (q - (1 / 2 : ℂ) • 1) * correction q

/-- The norm of a term of the series. -/
theorem norm_correctionTerm (q : R) (k : ℕ) :
    ‖correctionTerm q k‖ = (k.centralBinom : ℝ) * ‖(q * q - q) ^ k‖ := by
  simp [correctionTerm, norm_smul]

/-- The norms of the terms are summable for an almost idempotent element. -/
theorem IsAlmostIdempotent.summable_norm {q : R} (h : IsAlmostIdempotent q) :
    Summable fun k => ‖correctionTerm q k‖ := by
  simp only [norm_correctionTerm]
  exact h

/-- For an idempotent the series is its first term. -/
theorem correctionTerm_of_isIdempotentElem {q : R} (h : IsIdempotentElem q) (k : ℕ) :
    correctionTerm q k = if k = 0 then 1 else 0 := by
  rcases k with _ | k
  · simp [correctionTerm]
  · simp [correctionTerm, h.eq]

/-- An idempotent is almost idempotent. -/
theorem IsAlmostIdempotent.of_isIdempotentElem {q : R} (h : IsIdempotentElem q) :
    IsAlmostIdempotent q := by
  refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
  rw [← norm_correctionTerm, correctionTerm_of_isIdempotentElem h,
    if_neg (by simpa using hk), norm_zero]

/-- An idempotent is the idempotent near itself. -/
theorem spectralIdempotent_of_isIdempotentElem {q : R} (h : IsIdempotentElem q) :
    spectralIdempotent q = q := by
  rw [spectralIdempotent, correction, tsum_eq_single 0 fun k hk => by
    rw [correctionTerm_of_isIdempotentElem h, if_neg hk],
    correctionTerm_of_isIdempotentElem h, if_pos rfl, mul_one, add_sub_cancel]

omit [NormedAlgebra ℂ R] in
/-- One power of `4 (q² - q)` of norm less than `1` makes `q` almost idempotent. -/
theorem isAlmostIdempotent_of_norm_pow_lt {q : R} {m : ℕ} (hm : m ≠ 0)
    (h : 4 ^ m * ‖(q * q - q) ^ m‖ < 1) : IsAlmostIdempotent q := by
  have : NeZero m := ⟨hm⟩
  set x := q * q - q
  set r := 4 ^ m * ‖x ^ m‖
  have hr : 0 ≤ r := by positivity
  refine Summable.of_nonneg_of_le (fun k => by positivity)
    (fun k => mul_le_mul_of_nonneg_right
      (show (k.centralBinom : ℝ) ≤ 4 ^ k by exact_mod_cast Nat.centralBinom_le_four_pow k)
      (norm_nonneg _)) ?_
  refine (Nat.divModEquiv m).symm.summable_iff.1 ?_
  have hb : ∀ p : ℕ × Fin m, (4 : ℝ) ^ (p.1 * m + p.2.val) * ‖x ^ (p.1 * m + p.2.val)‖ ≤
      r ^ p.1 * ((4 : ℝ) ^ p.2.val * ‖x ^ p.2.val‖) := by
    rintro ⟨a, b⟩
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · rw [pow_add, pow_add, pow_mul', pow_mul', mul_pow]
      calc (4 ^ m) ^ a * 4 ^ (b : ℕ) * ‖(x ^ m) ^ a * x ^ (b : ℕ)‖
          ≤ (4 ^ m) ^ a * 4 ^ (b : ℕ) * (‖x ^ m‖ ^ a * ‖x ^ (b : ℕ)‖) :=
            mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right (norm_pow_le' _ ha) (norm_nonneg _))) (by positivity)
        _ = _ := by ring
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (pow_nonneg (by norm_num) _) (norm_nonneg _))
    (fun p => by simpa [Nat.divModEquiv] using hb p) ?_
  exact (summable_geometric_of_lt_one hr h).mul_of_nonneg
    (summable_of_ne_finset_zero (s := Finset.univ) (by simp) : Summable fun j : Fin m =>
      (4 : ℝ) ^ j.val * ‖x ^ j.val‖) (fun a => pow_nonneg hr a) fun j => mul_nonneg (pow_nonneg (by norm_num) _) (norm_nonneg _)

omit [NormedAlgebra ℂ R] [NormedAlgebra ℂ S] in
/-- A pair of almost idempotent elements is almost idempotent. -/
theorem IsAlmostIdempotent.prod {q : R} {q' : S} (h : IsAlmostIdempotent q)
    (h' : IsAlmostIdempotent q') : IsAlmostIdempotent (q, q') := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (Summable.add h h')
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Prod.mk_mul_mk, Prod.mk_sub_mk, Prod.pow_mk, Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

section Complete

variable [CompleteSpace R]

/-- The square of the correction is the inverse of `1 + 4 (q² - q)`. -/
theorem IsAlmostIdempotent.correction_mul_self {q : R} (h : IsAlmostIdempotent q) :
    (1 + (4 : ℂ) • (q * q - q)) * (correction q * correction q) = 1 := by
  set x := q * q - q
  set b : ℕ → R := fun n => ((-4 : ℂ) ^ n) • x ^ n
  have hb : ∀ n, ∑ p ∈ Finset.antidiagonal n, correctionTerm q p.1 * correctionTerm q p.2 =
      b n := fun n => by
    have hp : ∀ p ∈ Finset.antidiagonal n, correctionTerm q p.1 * correctionTerm q p.2 =
        ((-1 : ℂ) ^ n * ((p.1.centralBinom * p.2.centralBinom : ℕ) : ℂ)) • x ^ n := by
      intro p hp
      rw [Finset.mem_antidiagonal] at hp
      rw [correctionTerm, correctionTerm, smul_mul_smul_comm, ← pow_add, hp, ← hp, pow_add (-1 : ℂ)]
      push_cast
      congr 1
      ring
    rw [Finset.sum_congr rfl hp, ← Finset.sum_smul, ← Finset.mul_sum, ← Nat.cast_sum,
      sum_antidiagonal_centralBinom_mul, Nat.cast_pow, ← mul_pow]
    norm_num [b]
  have hmul : correction q * correction q = ∑' n, b n := by
    rw [correction, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h.summable_norm
      h.summable_norm]
    exact tsum_congr hb
  have hsum : Summable b := Summable.of_norm (by
    simpa only [hb] using
      summable_norm_sum_mul_antidiagonal_of_summable_norm h.summable_norm h.summable_norm)
  have hsucc : ∀ n, b (n + 1) = ((-4 : ℂ) • x) * b n := fun n => by
    simp only [b, pow_succ', smul_mul_smul_comm]
  have hzero := hsum.tsum_eq_zero_add
  simp only [hsucc, hsum.tsum_mul_left] at hzero
  rw [hmul, add_mul, one_mul]
  nth_rw 1 [hzero]
  simp [b, add_assoc]

omit [CompleteSpace R] in
/-- The element commutes with its correction. -/
theorem commute_correction (q : R) : Commute q (correction q) :=
  Commute.tsum_right _ fun k =>
    ((((Commute.refl q).mul_right (Commute.refl q)).sub_right (Commute.refl q)).pow_right k
      ).smul_right _

/-- The idempotent near an almost idempotent element is idempotent. -/
theorem IsAlmostIdempotent.isIdempotentElem {q : R} (h : IsAlmostIdempotent q) :
    IsIdempotentElem (spectralIdempotent q) := by
  set s := correction q
  set a := q - (1 / 2 : ℂ) • 1
  have hc : Commute a s :=
    (commute_correction q).sub_left ((Commute.one_left s).smul_left _)
  have ha : a * a = (1 / 4 : ℂ) • (1 + (4 : ℂ) • (q * q - q)) := by
    simp only [a, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
      smul_add, smul_sub]
    module
  have hsq : a * s * (a * s) = (1 / 4 : ℂ) • 1 := by
    rw [hc.symm.mul_mul_mul_comm, ha, smul_mul_assoc, h.correction_mul_self]
  rw [IsIdempotentElem, spectralIdempotent]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [hsq]
  module

/-- Continuous homomorphisms of algebras commute with the idempotent near an element. -/
theorem map_spectralIdempotent {q : R} (h : IsAlmostIdempotent q) (f : R →ₐ[ℂ] S)
    (hf : Continuous f) : f (spectralIdempotent q) = spectralIdempotent (f q) := by
  have hterm : ∀ k, f (correctionTerm q k) = correctionTerm (f q) k := fun k => by
    simp [correctionTerm]
  simp only [spectralIdempotent, correction, map_add, map_mul, map_sub, map_smul, map_one,
    h.summable_norm.of_norm.map_tsum f hf, hterm]

/-- A fixed element has a fixed idempotent. -/
theorem map_spectralIdempotent_eq_self {q : R} (h : IsAlmostIdempotent q) (f : R →ₐ[ℂ] R)
    (hf : Continuous f) (hq : f q = q) : f (spectralIdempotent q) = spectralIdempotent q := by
  rw [map_spectralIdempotent h f hf, hq]

/-- The idempotent near `q` tends to `q` with `q² - q`. -/
theorem norm_spectralIdempotent_sub_le {q : R} (h : 4 * ‖q * q - q‖ < 1) :
    ‖spectralIdempotent q - q‖ ≤
      ‖q - (1 / 2 : ℂ) • 1‖ * (4 * ‖q * q - q‖ / (1 - 4 * ‖q * q - q‖)) := by
  set r := 4 * ‖q * q - q‖
  have hq : IsAlmostIdempotent q := isAlmostIdempotent_of_norm_pow_lt one_ne_zero (by simpa)
  have hsum := hq.summable_norm.of_norm
  have hle : ∀ k, ‖correctionTerm q (k + 1)‖ ≤ r ^ k * r := fun k => by
    rw [norm_correctionTerm, ← pow_succ, mul_pow]
    exact mul_le_mul (mod_cast Nat.centralBinom_le_four_pow _)
      (norm_pow_le' _ k.succ_pos) (norm_nonneg _) (by positivity)
  have hgeo : Summable fun k => r ^ k * r :=
    (summable_geometric_of_lt_one (by positivity) h).mul_right r
  have hs : ‖correction q - 1‖ ≤ r / (1 - r) := by
    rw [correction, hsum.tsum_eq_zero_add]
    simp only [correctionTerm, pow_zero, Nat.centralBinom_zero, Nat.cast_one, mul_one, one_smul,
      add_sub_cancel_left]
    refine (tsum_of_norm_bounded hgeo.hasSum hle).trans_eq ?_
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity) h, inv_mul_eq_div]
  have heq : spectralIdempotent q - q = (q - (1 / 2 : ℂ) • 1) * (correction q - 1) := by
    rw [spectralIdempotent, mul_sub, mul_one]
    abel
  exact heq ▸ (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _))

end Complete

end KTheory
