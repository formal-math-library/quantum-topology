/-
Symmetric Laurent polynomials of small span from their values at roots of unity.
-/
import Canon.Alexander.NormalizedPolynomial
import Canon.Lemmas.FloerLinks.Greene.PeriodicSum
import Canon.Lemmas.LaurentPolynomial.FiniteRange

/-!
# Symmetric Laurent polynomials modulo `T ^ p - 1`

A symmetric Laurent polynomial of degree at most `p / 2` is determined by its values at the
`p`-th roots of unity: reduced modulo `T ^ p - 1` only the coefficients at `± p / 2` meet, and
they are equal.  Two normalised Alexander polynomials need only agree at the roots other than
one, their value at one being one.  So a knot with a lens space surgery of slope `p` and genus at
most `p / 2` has its Alexander polynomial determined by the torsion of the lens space.

## Main results

* `FloerLinks.Greene.sum_folded_mul_zpow`: the values from the sums over the classes.
* `FloerLinks.Greene.eq_of_eval_rootsOfUnity`: the uniqueness.
* `FloerLinks.Greene.eq_of_isNormalizedAlexanderPolynomial`: for Alexander polynomials.
-/

open LaurentPolynomial
open scoped LaurentPolynomial

namespace FloerLinks.Greene

open Finset

variable {p : ℕ} [NeZero p]

/-- The reduction of a Laurent polynomial modulo `T ^ p - 1` has its values at the roots. -/
theorem sum_folded_mul_zpow (Δ : ℤ[T;T⁻¹]) {c : ℤ → ℤ}
    (hc : ∀ i, c i = ∑ k ∈ Δ.coeff.support, if (p : ℤ) ∣ k - i then Δ.coeff k else 0) {t : ℂˣ}
    (ht : t ^ p = 1) :
    ∑ i ∈ range p, (c i : ℂ) * (t : ℂ) ^ (i : ℤ) = eval₂ (Int.castRingHom ℂ) t Δ := by
  have hω : (t : ℂ) ^ p = 1 := by simpa using congrArg Units.val ht
  have hp0 : (0 : ℤ) < p := by exact_mod_cast NeZero.pos p
  rw [LaurentPolynomial.eval₂_eq_sum]
  simp only [hc, Int.cast_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = i % p :=
    ⟨_, Int.toNat_of_nonneg (Int.emod_nonneg _ hp0.ne')⟩
  have hrp : r < p := by have := Int.emod_lt_of_pos i hp0; omega
  have hd : (p : ℤ) ∣ i - r := by rw [hr]; exact Int.dvd_self_sub_emod
  obtain ⟨e, he⟩ := hd
  rw [sum_eq_single r]
  · rw [if_pos ⟨e, he⟩, Units.val_zpow_eq_zpow_val, show i = r + (p : ℤ) * e by omega,
      zpow_add₀ t.ne_zero, zpow_mul, zpow_natCast (t : ℂ) p, hω, one_zpow, mul_one,
      Int.coe_castRingHom]
  · intro j hj hne
    rw [if_neg, Int.cast_zero, zero_mul]
    intro hd'
    refine hne (Int.ofNat_inj.1 (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd
      (show (p : ℤ) ∣ (j : ℤ) - r from ?_) ?_)))
    · simpa using dvd_sub (⟨e, he⟩ : (p : ℤ) ∣ i - r) hd'
    · have := mem_range.1 hj
      rw [abs_lt]
      omega
  · exact fun hn => absurd (mem_range.2 hrp) hn

/-- A symmetric Laurent polynomial of degree at most `p / 2` that vanishes at all `p`-th roots of
unity is zero. -/
theorem eq_zero_of_eval_rootsOfUnity {D : ℤ[T;T⁻¹]} (hD : invert D = D)
    (hs : ∀ i, D.coeff i ≠ 0 → 2 * |i| ≤ (p : ℤ))
    (h : ∀ t : ℂˣ, t ^ p = 1 → eval₂ (Int.castRingHom ℂ) t D = 0) : D = 0 := by
  classical
  set f : ℤ → ℂ := fun k => ∑ i ∈ D.coeff.support, if (p : ℤ) ∣ i - k then (D.coeff i : ℂ) else 0
  have hf : Function.Periodic f (p : ℤ) := fun k => by
    simp only [f, sub_add_eq_sub_sub, dvd_sub_self_right]
  have hp0 : (0 : ℤ) < p := by exact_mod_cast NeZero.pos p
  have hfzero : ∀ k, f k = 0 := eq_zero_of_forall_sum_zpow_eq_zero hf fun ω hω => by
    have h0 : ω ≠ 0 := fun e => by simp [e, zero_pow (NeZero.ne p)] at hω
    have ht : Units.mk0 ω h0 ^ p = 1 := Units.ext (by simpa using hω)
    rw [← h _ ht, ← sum_folded_mul_zpow D (c := fun k => ∑ i ∈ D.coeff.support,
      if (p : ℤ) ∣ i - k then D.coeff i else 0) (fun _ => rfl) ht]
    refine sum_congr rfl fun i _ => ?_
    simp [f, apply_ite]
  ext k
  by_contra hk
  have hsym : ∀ i, D.coeff (-i) = D.coeff i := fun i => by
    conv_rhs => rw [← hD, invert_apply]
  -- the coefficients that meet `k` are at `k` and, at the middle, at `-k`
  have hmeet : ∀ i, D.coeff i ≠ 0 → (p : ℤ) ∣ i - k → i = k ∨ i = -k := fun i hi ⟨c, hc⟩ => by
    have h1 := abs_le.1 (show |i| ≤ |i| from le_rfl)
    have h2 := hs i hi
    have h3 := hs k hk
    have h4 : |c| ≤ 1 := by
      by_contra h5
      have : 2 * (p : ℤ) ≤ |(p : ℤ) * c| := by
        rw [abs_mul, abs_of_pos hp0]
        nlinarith
      rw [← hc] at this
      have := abs_sub i k
      omega
    rcases (show c = 0 ∨ c = 1 ∨ c = -1 by rw [abs_le] at h4; omega) with rfl | rfl | rfl
    · left; omega
    all_goals
      right
      have := le_abs_self i
      have := neg_abs_le i
      have := le_abs_self k
      have := neg_abs_le k
      omega
  have hmem : ∀ i, i ∈ D.coeff.support ↔ D.coeff i ≠ 0 := fun i => Finsupp.mem_support_iff
  have e := hfzero k
  simp only [f] at e
  by_cases hp : (p : ℤ) ∣ -k - k ∧ -k ≠ k
  · rw [sum_eq_add k (-k) (Ne.symm hp.2) (fun i hi hne => if_neg fun hd =>
        (hmeet i ((hmem i).1 hi) hd).elim hne.1 hne.2)
      (fun hn => absurd ((hmem k).2 hk) hn) (fun hn => absurd ((hmem _).2 (by rwa [hsym])) hn),
      if_pos (by simp), if_pos hp.1, hsym, ← two_mul, mul_eq_zero] at e
    exact hk (by simpa using e)
  · rw [sum_eq_single k (fun i hi hne => if_neg fun hd => ?_)
      (fun hn => absurd ((hmem k).2 hk) hn), if_pos (by simp)] at e
    · exact hk (by simpa using e)
    · obtain rfl | rfl := hmeet i ((hmem i).1 hi) hd
      · exact hne rfl
      · exact hp ⟨hd, hne⟩

/-- **Symmetric Laurent polynomials of degree at most `p / 2`** with one value at every `p`-th
root of unity are equal. -/
theorem eq_of_eval_rootsOfUnity {D D' : ℤ[T;T⁻¹]} (hD : invert D = D) (hD' : invert D' = D')
    (hs : ∀ i, D.coeff i ≠ 0 → 2 * |i| ≤ (p : ℤ))
    (hs' : ∀ i, D'.coeff i ≠ 0 → 2 * |i| ≤ (p : ℤ))
    (h : ∀ t : ℂˣ, t ^ p = 1 →
      eval₂ (Int.castRingHom ℂ) t D = eval₂ (Int.castRingHom ℂ) t D') : D = D' := by
  rw [← sub_eq_zero]
  refine eq_zero_of_eval_rootsOfUnity (p := p) (by rw [map_sub, hD, hD']) (fun i hi => ?_)
    fun t ht => by rw [map_sub, h t ht, sub_self]
  by_cases h1 : D.coeff i = 0
  · exact hs' i fun h2 => hi (by simp [h1, h2])
  · exact hs i h1

/-- **Equal torsion gives equal Alexander polynomials.**  Normalised Alexander polynomials of
degree at most `p / 2` that agree at the `p`-th roots of unity other than one are equal. -/
theorem eq_of_isNormalizedAlexanderPolynomial {C C' : Type*} [TopologicalSpace C]
    [TopologicalSpace C'] {D D' : ℤ[T;T⁻¹]} (hD : Alexander.IsNormalizedAlexanderPolynomial C D)
    (hD' : Alexander.IsNormalizedAlexanderPolynomial C' D')
    (hs : ∀ i, D.coeff i ≠ 0 → 2 * |i| ≤ (p : ℤ))
    (hs' : ∀ i, D'.coeff i ≠ 0 → 2 * |i| ≤ (p : ℤ))
    (h : ∀ t : ℂˣ, t ^ p = 1 → t ≠ 1 →
      eval₂ (Int.castRingHom ℂ) t D = eval₂ (Int.castRingHom ℂ) t D') : D = D' := by
  refine eq_of_eval_rootsOfUnity hD.2.1 hD'.2.1 hs hs' fun t ht => ?_
  rcases eq_or_ne t 1 with rfl | ht1
  · have e : ∀ F : ℤ[T;T⁻¹], eval₂ (Int.castRingHom ℂ) 1 F =
        ((eval₂ (RingHom.id ℤ) 1 F : ℤ) : ℂ) := fun F => by
      simp [LaurentPolynomial.eval₂_eq_sum]
    rw [e, e, hD.2.2, hD'.2.2]
  · exact h t ht ht1

end FloerLinks.Greene
