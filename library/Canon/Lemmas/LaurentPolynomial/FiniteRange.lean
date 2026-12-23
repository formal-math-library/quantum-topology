import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

/-!
# Laurent polynomials with finitely many values along a power function

A Laurent polynomial `f` with integer coefficients for which the numbers `f(t) t^{-a}`, `t > 1`
real, lie in a finite set is zero or a monomial `r T^n` with `n = a`
(`LaurentPolynomial.eq_zero_or_eq_C_mul_T_of_finite`).

The function `t ↦ f(t) t^{-a}` is continuous on the interval `(1, ∞)` with values in a finite
set, hence constant. So `f(2t) = 2^a f(t)` for all `t > 1`, and comparing coefficients gives
`2^k = 2^a` for every exponent `k` of `f`.
-/

open Finset

namespace LaurentPolynomial

/-- The value of a Laurent polynomial at a unit is the sum of its terms. -/
theorem eval₂_eq_sum {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) (u : Sˣ)
    (f : R[T;T⁻¹]) :
    eval₂ φ u f = ∑ k ∈ f.coeff.support, φ (f.coeff k) * ((u ^ k : Sˣ) : S) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [single_eq_C_mul_T, eval₂_C_mul_T]

/-- A real combination of integer powers `t ^ k` that vanishes at every `t > 1` has zero
coefficients. -/
private theorem eq_zero_of_forall_sum_mul_zpow_eq_zero (s : Finset ℤ) (b : ℤ → ℝ)
    (h : ∀ t : ℝ, 1 < t → ∑ k ∈ s, b k * t ^ k = 0) : ∀ k ∈ s, b k = 0 := by
  classical
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ k ∈ s, 0 ≤ k + N := by
    refine ⟨∑ k ∈ s, k.natAbs, fun k hk => ?_⟩
    have h1 : k.natAbs ≤ ∑ j ∈ s, j.natAbs :=
      Finset.single_le_sum (f := fun j : ℤ => j.natAbs) (fun _ _ => Nat.zero_le _) hk
    omega
  let p : Polynomial ℝ := ∑ k ∈ s, Polynomial.monomial (k + N).toNat (b k)
  have hp : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p
      (Set.Infinite.mono ?_ (Set.Ioi_infinite (1 : ℝ)))
    intro t ht
    have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
    have hterm : ∀ k ∈ s, b k * t ^ (k + N).toNat = t ^ N * (b k * t ^ k) := by
      intro k hk
      have : t ^ (k + N).toNat = t ^ k * t ^ N := by
        rw [← zpow_natCast t (k + N).toNat, Int.toNat_of_nonneg (hN k hk), zpow_add₀ ht0,
          zpow_natCast]
      rw [this]
      ring
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, p, Polynomial.eval_finsetSum,
      Polynomial.eval_monomial]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, h t ht, mul_zero]
  intro k hk
  have hcoeff := congrArg (fun q : Polynomial ℝ => q.coeff (k + N).toNat) hp
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Polynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single k] at hcoeff
  · simpa using hcoeff
  · intro j hj hjk
    rw [if_neg]
    intro heq
    have h1 := Int.toNat_of_nonneg (hN j hj)
    have h2 := Int.toNat_of_nonneg (hN k hk)
    omega
  · intro hk'
    exact absurd hk hk'

/-- A Laurent polynomial `f` with integer coefficients such that `f(t) t^{-a}` takes values in a
finite set for real `t > 1` is zero or a monomial `r T^n` with `n = a`. -/
theorem eq_zero_or_eq_C_mul_T_of_finite (f : LaurentPolynomial ℤ) (a : ℝ)
    {S : Set ℝ} (hS : S.Finite)
    (h : ∀ u : ℝˣ, 1 < (u : ℝ) →
      LaurentPolynomial.eval₂ (Int.castRingHom ℝ) u f * (u : ℝ) ^ (-a) ∈ S) :
    f = 0 ∨ ∃ n : ℤ, (n : ℝ) = a ∧ ∃ r : ℤ, f = C r * T n := by
  set G : ℝ → ℝ := fun t => ∑ k ∈ f.coeff.support, (f.coeff k : ℝ) * t ^ k with hG
  have hval : ∀ t : ℝ, 1 < t → G t * t ^ (-a) ∈ S := by
    intro t ht
    have := h (Units.mk0 t (zero_lt_one.trans ht).ne') ht
    rw [eval₂_eq_sum] at this
    simpa [hG, Units.val_zpow_eq_zpow_val] using this
  have hcont : ContinuousOn (fun t => G t * t ^ (-a)) (Set.Ioi 1) := by
    intro t ht
    have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
    refine ContinuousAt.continuousWithinAt
      (ContinuousAt.mul ?_ (Real.continuousAt_rpow_const t (-a) (Or.inl ht0)))
    exact tendsto_finsetSum _ fun k _ =>
      continuousAt_const.mul (continuousAt_zpow₀ t k (Or.inl ht0))
  have hconst : ∀ t : ℝ, 1 < t → G t * t ^ (-a) = G 2 * 2 ^ (-a) := fun t ht =>
    isPreconnected_Ioi.constant_of_mapsTo hS.isDiscrete hcont (fun t ht => hval t ht) ht
      (by norm_num : (1 : ℝ) < 2)
  have hscale : ∀ t : ℝ, 1 < t →
      ∑ k ∈ f.coeff.support, ((2 : ℝ) ^ k - 2 ^ a) * (f.coeff k : ℝ) * t ^ k = 0 := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have e1 := hconst t ht
    have e2 := hconst (2 * t) (by linarith)
    have e3 : (2 * t) ^ (-a) = 2 ^ (-a) * t ^ (-a) := Real.mul_rpow (by norm_num) ht0.le
    have hta : t ^ (-a) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
    have h2a : (2 : ℝ) ^ (-a) * 2 ^ a = 1 := by
      rw [← Real.rpow_add (by norm_num)]
      simp
    have e4 : G (2 * t) = 2 ^ a * G t := by
      have : G (2 * t) * 2 ^ (-a) = G t := by
        apply mul_right_cancel₀ hta
        rw [mul_assoc, ← e3, e2, ← e1]
      calc G (2 * t) = G (2 * t) * (2 ^ (-a) * 2 ^ a) := by rw [h2a, mul_one]
        _ = 2 ^ a * G t := by rw [← mul_assoc, this, mul_comm]
    have e5 : G (2 * t) = ∑ k ∈ f.coeff.support, (2 : ℝ) ^ k * (f.coeff k : ℝ) * t ^ k := by
      simp only [hG, mul_zpow]
      exact Finset.sum_congr rfl fun k _ => by ring
    have e6 : 2 ^ a * G t = ∑ k ∈ f.coeff.support, (2 : ℝ) ^ a * (f.coeff k : ℝ) * t ^ k := by
      simp only [hG, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [← e5, ← e6, e4, sub_self]
  have hzero := eq_zero_of_forall_sum_mul_zpow_eq_zero f.coeff.support
    (fun k => ((2 : ℝ) ^ k - 2 ^ a) * (f.coeff k : ℝ)) hscale
  have hsupp : ∀ k ∈ f.coeff.support, (k : ℝ) = a := by
    intro k hk
    have hck : (f.coeff k : ℝ) ≠ 0 := by exact_mod_cast Finsupp.mem_support_iff.1 hk
    have h2 : (2 : ℝ) ^ k = 2 ^ a := by
      rcases mul_eq_zero.1 (hzero k hk) with h1 | h1
      · exact sub_eq_zero.1 h1
      · exact absurd h1 hck
    rw [← Real.rpow_intCast] at h2
    exact (Real.rpow_right_inj (by norm_num) (by norm_num)).1 h2
  by_cases hf : f = 0
  · exact Or.inl hf
  · right
    obtain ⟨n, hn⟩ : ∃ n, n ∈ f.coeff.support := by
      by_contra hne
      push Not at hne
      apply hf
      ext k
      simpa using Finsupp.notMem_support_iff.1 (hne k)
    refine ⟨n, hsupp n hn, f.coeff n, ?_⟩
    ext k
    rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
    by_cases hk : k = n
    · rw [hk, Finsupp.single_eq_same]
    · have hks : k ∉ f.coeff.support := fun hks =>
        hk (by exact_mod_cast (hsupp k hks).trans (hsupp n hn).symm)
      rw [Finsupp.single_eq_of_ne hk, Finsupp.notMem_support_iff.1 hks]

end LaurentPolynomial
