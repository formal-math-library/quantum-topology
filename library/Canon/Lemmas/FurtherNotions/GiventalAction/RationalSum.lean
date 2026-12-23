/-
Sums of sequences of vectors with a rational generating function.
-/
import Mathlib.Algebra.Polynomial.Module.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Rational sums

Let the generating function `∑ c_k s^k` of a sequence of vectors be rational without a pole at
`s = 1`: its product with a polynomial `q`, where `q(1) = 1`, is a polynomial with vectors as
coefficients.  The value of that polynomial at `1` is the **rational sum** of the sequence.  A
sequence that ends has its usual sum.

## Main definitions

* `FurtherNotions.GiventalAction.IsRationalSum c x`: the vector `x` is the rational sum of `c`.

## Main results

* `FurtherNotions.GiventalAction.IsRationalSum.unique`: a sequence has at most one rational sum.
* `FurtherNotions.GiventalAction.isRationalSum_iff_eq_sum`: a sequence that ends has its usual sum.
* `FurtherNotions.GiventalAction.isRationalSum_iff_powerSeries`: rational sums in an algebra.
* `FurtherNotions.GiventalAction.isRationalSum_choose`: the binomial series.
-/

open Finset Polynomial

namespace FurtherNotions.GiventalAction

variable {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

/-- The vector `x` **is the rational sum** of the sequence `c`: for a polynomial `q` with
`q(1) = 1` the product of `q(s)` and `∑ c_k s^k` has finitely many coefficients, with sum `x`. -/
def IsRationalSum (c : ℕ → W) (x : W) : Prop :=
  ∃ (q : ℂ[X]) (P : ℕ →₀ W), q.eval 1 = 1 ∧
    (∀ k, P k = ∑ p ∈ antidiagonal k, q.coeff p.1 • c p.2) ∧ x = P.sum fun _ w => w

variable {c d : ℕ → W} {x y : W}

/-- A linear functional makes the convolution a product of power series. -/
theorem apply_sum_antidiagonal (φ : W →ₗ[ℂ] ℂ) (q : ℂ[X]) (c : ℕ → W) (k : ℕ) :
    φ (∑ p ∈ antidiagonal k, q.coeff p.1 • c p.2) =
      PowerSeries.coeff k ((q : PowerSeries ℂ) * PowerSeries.mk fun j => φ (c j)) := by
  simp [PowerSeries.coeff_mul]

/-- Convolution with polynomials is an action. -/
theorem sum_antidiagonal_mul (r q : ℂ[X]) (c : ℕ → W) (k : ℕ) :
    ∑ p ∈ antidiagonal k, r.coeff p.1 • ∑ p' ∈ antidiagonal p.2, q.coeff p'.1 • c p'.2 =
      ∑ p ∈ antidiagonal k, (r * q).coeff p.1 • c p.2 := by
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_)
  rw [map_sub, sub_eq_zero, apply_sum_antidiagonal, Polynomial.coe_mul, mul_assoc]
  refine (apply_sum_antidiagonal φ r
    (fun j => ∑ p' ∈ antidiagonal j, q.coeff p'.1 • c p'.2) k).trans ?_
  congr 2
  ext j
  rw [PowerSeries.coeff_mk, apply_sum_antidiagonal]

/-- The fraction of a rational sum may be expanded. -/
theorem exists_mul {r : ℂ[X]} (hr : r.eval 1 = 1) {q : ℂ[X]} {P : ℕ →₀ W}
    (hP : ∀ k, P k = ∑ p ∈ antidiagonal k, q.coeff p.1 • c p.2) :
    ∃ Q : ℕ →₀ W, (∀ k, Q k = ∑ p ∈ antidiagonal k, (r * q).coeff p.1 • c p.2) ∧
      (Q.sum fun _ w => w) = P.sum fun _ w => w := by
  refine ⟨(r • PolynomialModule.ofCoeff ℂ P).coeff, fun k => ?_, ?_⟩
  · rw [PolynomialModule.smul_apply, ← sum_antidiagonal_mul]
    exact sum_congr rfl fun p _ => congrArg _ (hP p.2)
  · have h := PolynomialModule.eval_smul r (PolynomialModule.ofCoeff ℂ P) 1
    rw [hr, one_smul] at h
    simpa [PolynomialModule.eval] using h

/-- **A sequence has at most one rational sum.** -/
theorem IsRationalSum.unique (hx : IsRationalSum c x) (hy : IsRationalSum c y) : x = y := by
  obtain ⟨q, P, hq, hP, rfl⟩ := hx
  obtain ⟨r, Q, hr, hQ, rfl⟩ := hy
  obtain ⟨P', hP', eP⟩ := exists_mul hr hP
  obtain ⟨Q', hQ', eQ⟩ := exists_mul hq hQ
  obtain rfl : P' = Q' := Finsupp.ext fun k => by rw [hP', hQ', mul_comm]
  rw [← eP, eQ]

/-- Linear maps carry rational sums along. -/
theorem IsRationalSum.map (hx : IsRationalSum c x) (L : W →ₗ[ℂ] W') :
    IsRationalSum (fun k => L (c k)) (L x) := by
  obtain ⟨q, P, hq, hP, rfl⟩ := hx
  refine ⟨q, P.mapRange L (map_zero L), hq, fun k => by simp [hP], ?_⟩
  rw [Finsupp.sum_mapRange_index fun _ => rfl, Finsupp.sum, Finsupp.sum, map_sum]

/-- Multiples of rational sums. -/
theorem IsRationalSum.smul (hx : IsRationalSum c x) (a : ℂ) : IsRationalSum (a • c) (a • x) :=
  hx.map (a • LinearMap.id)

/-- Rational sums add. -/
theorem IsRationalSum.add (hx : IsRationalSum c x) (hy : IsRationalSum d y) :
    IsRationalSum (c + d) (x + y) := by
  obtain ⟨q, P, hq, hP, rfl⟩ := hx
  obtain ⟨r, Q, hr, hQ, rfl⟩ := hy
  obtain ⟨P', hP', eP⟩ := exists_mul hr hP
  obtain ⟨Q', hQ', eQ⟩ := exists_mul hq hQ
  refine ⟨r * q, P' + Q', by rw [eval_mul, hr, hq, one_mul], fun k => ?_, ?_⟩
  · rw [Finsupp.add_apply, hP', hQ', mul_comm q r, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => (smul_add _ _ _).symm
  · rw [← eP, ← eQ, Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl]

/-- A sequence that ends has its usual sum. -/
theorem isRationalSum_sum {N : ℕ} (hc : ∀ k, N ≤ k → c k = 0) :
    IsRationalSum c (∑ k ∈ range N, c k) := by
  refine ⟨1, Finsupp.onFinset (range N) c fun k hk => ?_, eval_one, fun k => ?_, ?_⟩
  · exact mem_range.2 (not_le.1 fun h => hk (hc k h))
  · rw [Finsupp.onFinset_apply, sum_eq_single (0, k)]
    · simp
    · rintro ⟨i, j⟩ hij h
      rw [coeff_one, if_neg, zero_smul]
      rintro rfl
      exact h (by simpa using hij)
    · simp
  · rw [Finsupp.onFinset_sum (g := fun _ w => w) _ fun _ => rfl]

/-- **A sequence that ends has its usual sum** and no other. -/
theorem isRationalSum_iff_eq_sum {N : ℕ} (hc : ∀ k, N ≤ k → c k = 0) :
    IsRationalSum c x ↔ x = ∑ k ∈ range N, c k :=
  ⟨fun h => h.unique (isRationalSum_sum hc), fun h => h ▸ isRationalSum_sum hc⟩

/-- Finite sums of rational sums. -/
theorem isRationalSum_finsetSum {ι : Type*} (s : Finset ι) {c : ι → ℕ → W} {x : ι → W}
    (h : ∀ i ∈ s, IsRationalSum (c i) (x i)) :
    IsRationalSum (fun m => ∑ i ∈ s, c i m) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRationalSum_sum (c := fun _ => (0 : W)) (N := 0) fun _ _ => rfl
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- A sequence that begins later has the same rational sum. -/
theorem IsRationalSum.shift (h : IsRationalSum c x) (l : ℕ) :
    IsRationalSum (fun m => if m < l then 0 else c (m - l)) x := by
  obtain ⟨q, P, hq, hP, rfl⟩ := h
  obtain ⟨Q, hQ, e⟩ := exists_mul (r := X ^ l) (by simp) hP
  refine ⟨q, Q, hq, fun k => ?_, e.symm⟩
  rw [hQ, mul_comm, ← sum_antidiagonal_mul]
  refine Finset.sum_congr rfl fun p _ => congrArg _ ?_
  beta_reduce
  split_ifs with hl
  · exact Finset.sum_eq_zero fun p' hp' => by
      rw [coeff_X_pow, if_neg (by have := mem_antidiagonal.1 hp'; omega), zero_smul]
  · rw [Finset.sum_eq_single (l, p.2 - l)]
    · simp
    · intro p' hp' hne
      rw [coeff_X_pow, if_neg, zero_smul]
      rintro rfl
      exact hne (Prod.ext rfl (by have := mem_antidiagonal.1 hp'; omega))
    · intro hn
      exact absurd (HasAntidiagonal.mem_antidiagonal.2 (by omega)) hn

/-- A constant sequence with a rational sum is zero. -/
theorem IsRationalSum.eq_zero_of_const {w : W} (h : IsRationalSum (fun _ => w) x) : w = 0 := by
  obtain ⟨q, P, hq, hP, -⟩ := h
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset (P.support ∪ range q.natDegree)
  simp only [mem_union, Finsupp.mem_support_iff, mem_range, not_or, not_not, not_lt] at hk
  rw [← hk.1, hP, ← Finset.sum_smul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i _ => q.coeff i]
  have h1 := eval_eq_sum_range' (Nat.lt_succ_of_le hk.2) 1
  simp only [hq, one_pow, mul_one] at h1
  rw [← h1, one_smul]

/-- **Rational sums in an algebra** as values of quotients of a polynomial by a polynomial with
numbers as coefficients. -/
theorem isRationalSum_iff_powerSeries {A : Type*} [Ring A] [Algebra ℂ A] {c : ℕ → A} {x : A} :
    IsRationalSum c x ↔ ∃ (q : ℂ[X]) (P : A[X]), q.eval 1 = 1 ∧
      PowerSeries.mk c * (q.map (algebraMap ℂ A)).toPowerSeries = P.toPowerSeries ∧
      x = P.eval 1 := by
  have h (q : ℂ[X]) (k : ℕ) : PowerSeries.coeff k
      (PowerSeries.mk c * (q.map (algebraMap ℂ A)).toPowerSeries) =
        ∑ p ∈ antidiagonal k, q.coeff p.1 • c p.2 := by
    rw [PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [Algebra.smul_def, Algebra.commutes]
  constructor
  · rintro ⟨q, P, hq, hP, rfl⟩
    refine ⟨q, P.sum fun k a => monomial k a, hq, PowerSeries.ext fun k => ?_, ?_⟩
    · rw [h, ← hP, coeff_coe, Finsupp.sum, finsetSum_coeff]
      simp [coeff_monomial]
    · simp [Finsupp.sum, eval_finsetSum]
  · rintro ⟨q, P, hq, hP, rfl⟩
    refine ⟨q, Finsupp.onFinset P.support P.coeff fun k => mem_support_iff.2, hq, fun k => ?_, ?_⟩
    · rw [← h, hP, coeff_coe, Finsupp.onFinset_apply]
    · rw [Finsupp.onFinset_sum _ fun _ => rfl, eval_eq_sum, sum]
      simp

/-- **The binomial series** `∑ C(n + k, n) a^k = (1 - a)^{-(n + 1)}` for `a ≠ 1`. -/
theorem isRationalSum_choose (n : ℕ) {a : ℂ} (ha : a ≠ 1) (w : W) :
    IsRationalSum (fun k => (((n + k).choose n : ℂ) * a ^ k) • w) (((1 - a) ^ (n + 1))⁻¹ • w) := by
  have h1 : (1 - a) ^ (n + 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 ha.symm)
  suffices h : IsRationalSum (fun k => ((n + k).choose n : ℂ) * a ^ k) ((1 - a) ^ (n + 1))⁻¹ from
    h.map (LinearMap.toSpanSingleton ℂ W w)
  refine ⟨C ((1 - a) ^ (n + 1))⁻¹ * (1 - C a * X) ^ (n + 1),
    Finsupp.single 0 ((1 - a) ^ (n + 1))⁻¹, by simp [h1], fun k => ?_, by simp⟩
  have h2 := congrArg (PowerSeries.rescale a) (PowerSeries.invOneSubPow ℂ (n + 1)).inv_val
  have e : PowerSeries.rescale a (PowerSeries.invOneSubPow ℂ (n + 1)).inv =
      (((1 - C a * X) ^ (n + 1) : ℂ[X]) : PowerSeries ℂ) := by
    simp [PowerSeries.invOneSubPow, PowerSeries.rescale_X]
  have e' : PowerSeries.rescale a (PowerSeries.invOneSubPow ℂ (n + 1)).val =
      PowerSeries.mk fun k => ((n + k).choose n : ℂ) * a ^ k := by
    ext k
    simp [PowerSeries.invOneSubPow, mul_comm]
  rw [map_mul, map_one, e, e'] at h2
  have h3 := apply_sum_antidiagonal LinearMap.id (C ((1 - a) ^ (n + 1))⁻¹ * (1 - C a * X) ^ (n + 1))
    (fun k => ((n + k).choose n : ℂ) * a ^ k) k
  simp only [LinearMap.id_apply, Polynomial.coe_mul, mul_assoc, h2, mul_one] at h3
  rw [h3, Polynomial.coe_C, PowerSeries.coeff_C, Finsupp.single_apply]
  exact ite_congr (propext eq_comm) (fun _ => rfl) fun _ => rfl

end FurtherNotions.GiventalAction
