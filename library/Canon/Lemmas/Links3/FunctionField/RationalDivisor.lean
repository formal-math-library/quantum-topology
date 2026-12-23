/-
Divisors of the field of rational functions in one variable.
-/
import Canon.Lemmas.Links3.FunctionField.Divisor
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Divisors of the field of rational functions

Over any field the divisor of a rational function has degree zero, and the rational functions with
no pole except one of order at most `n` at infinity are the polynomials of degree at most `n`.

## Main results

* `Published3.FunctionField.placeDegree_placeInfty`.
* `Published3.FunctionField.principalDivisor_irreducible`.
* `Published3.FunctionField.degree_principalDivisor_ratFunc`.
* `Published3.FunctionField.forall_mem_divisorLattice_single_placeInfty_iff`.
-/

open AlgebraicSet IsDedekindDomain Polynomial WithZero

namespace Published3.FunctionField

variable {k : Type*} [Field k]

/-- The coefficients of the divisor of a rational function. -/
theorem principalDivisor_ratFunc_apply (f : RatFunc k) (x : Place k (RatFunc k)) :
    principalDivisor f x = x.ord f :=
  principalDivisor_apply_of_finite (finite_support_ord_ratFunc f) x

/-- The place at infinity has degree one. -/
theorem placeDegree_placeInfty : placeDegree (placeInfty k) = 1 := by
  refine placeDegree_eq_one_of_forall _ fun ⟨z, hmem⟩ => ?_
  have hz : z.num.natDegree ≤ z.denom.natDegree := by
    have := (placeInfty k).ord_nonneg_iff.2 hmem
    rw [ord_placeInfty, RatFunc.intDegree] at this
    omega
  -- the value is the quotient of the coefficients of highest degree
  refine ⟨z.num.coeff z.denom.natDegree, (mem_maximalIdeal_iff _ _).2 ?_⟩
  set c := z.num.coeff z.denom.natDegree
  set r : k[X] := z.num - Polynomial.C c * z.denom
  have hr : r.degree < z.denom.natDegree := by
    refine (degree_lt_iff_coeff_zero _ _).2 fun m hm => ?_
    rcases hm.eq_or_lt with rfl | hm
    · simp [r, c, (RatFunc.monic_denom z).coeff_natDegree]
    · simp [r, coeff_eq_zero_of_natDegree_lt hm, coeff_eq_zero_of_natDegree_lt (hz.trans_lt hm)]
  have hd : algebraMap k[X] (RatFunc k) z.denom ≠ 0 := by simpa using z.denom_ne_zero
  have he : z - algebraMap k (RatFunc k) c =
      algebraMap k[X] (RatFunc k) r / algebraMap k[X] (RatFunc k) z.denom := by
    rw [eq_div_iff hd, map_sub, map_mul, sub_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    congr 1
    nth_rw 1 [← RatFunc.num_div_denom z]
    exact div_mul_cancel₀ _ hd
  change z - algebraMap k (RatFunc k) c = 0 ∨
    0 < (placeInfty k).ord (z - algebraMap k (RatFunc k) c)
  rcases eq_or_ne r 0 with h0 | h0
  · exact Or.inl (by rw [he, h0, map_zero, zero_div])
  · refine Or.inr ?_
    rw [he, ord_placeInfty, RatFunc.intDegree_div (by simpa using h0) hd,
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
    have := (natDegree_lt_iff_degree_lt h0).2 hr
    omega

/-- The divisor of an irreducible polynomial. -/
theorem principalDivisor_irreducible (u : HeightOneSpectrum k[X]) {p : k[X]}
    (hp : u.asIdeal = Ideal.span {p}) :
    (principalDivisor (algebraMap k[X] (RatFunc k) p) : Place k (RatFunc k) →₀ ℤ) =
      Finsupp.single (placeOfPrime u) 1 - Finsupp.single (placeInfty k) (p.natDegree : ℤ) := by
  classical
  ext x
  rw [principalDivisor_ratFunc_apply, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
  rcases x.eq_placeInfty_or_exists_eq_placeOfPrime with rfl | ⟨w, rfl⟩
  · rw [if_neg (placeOfPrime_ne_placeInfty u), if_pos rfl, ord_placeInfty,
      RatFunc.intDegree_polynomial, zero_sub]
  · rw [if_neg (placeOfPrime_ne_placeInfty w).symm, sub_zero]
    by_cases hw : u = w
    · rw [if_pos (congrArg _ hw), ← hw, ord_placeOfPrime_generator u hp]
    · rw [if_neg fun h => hw (placeOfPrime_injective h),
        ord_placeOfPrime_of_notMem w fun hmem => ?_]
      refine hw (HeightOneSpectrum.ext (u.isMaximal.eq_of_le w.isPrime.ne_top ?_))
      rwa [hp, Ideal.span_singleton_le_iff_mem]

/-- The divisor of a product of rational functions. -/
theorem principalDivisor_mul_ratFunc {f g : RatFunc k} (hf : f ≠ 0) (hg : g ≠ 0) :
    (principalDivisor (f * g) : Place k (RatFunc k) →₀ ℤ) =
      principalDivisor f + principalDivisor g := by
  ext x
  rw [Finsupp.add_apply, principalDivisor_ratFunc_apply, principalDivisor_ratFunc_apply,
    principalDivisor_ratFunc_apply, x.ord_mul hf hg]

/-- The divisor of a polynomial has degree zero. -/
theorem degree_principalDivisor_polynomial (p : k[X]) :
    degree (principalDivisor (algebraMap k[X] (RatFunc k) p) : Place k (RatFunc k) →₀ ℤ) = 0 := by
  have hconst : ∀ f : RatFunc k, (∀ x : Place k (RatFunc k), x.ord f = 0) →
      degree (principalDivisor f : Place k (RatFunc k) →₀ ℤ) = 0 := fun f hf => by
    have h : (principalDivisor f : Place k (RatFunc k) →₀ ℤ) = 0 :=
      Finsupp.ext fun x => (principalDivisor_ratFunc_apply f x).trans (hf x)
    rw [h]
    exact Finsupp.sum_zero_index
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact hconst _ fun x => by rw [map_zero, Place.ord_zero]
  | unit u hu =>
    obtain ⟨c, -, rfl⟩ := Polynomial.isUnit_iff.1 hu
    refine hconst _ fun x => ?_
    rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, Place.ord_algebraMap]
  | mul a i ha hi h =>
    let u : HeightOneSpectrum k[X] :=
      ⟨Ideal.span {i}, (Ideal.span_singleton_prime hi.ne_zero).2 hi.prime,
        by simpa using hi.ne_zero⟩
    rw [map_mul, principalDivisor_mul_ratFunc (by simpa using hi.ne_zero) (by simpa using ha),
      degree_add, h, add_zero, principalDivisor_irreducible u rfl, sub_eq_add_neg,
      ← Finsupp.single_neg, degree_add, degree_single, degree_single, placeDegree_placeInfty,
      placeDegree_placeOfPrime u rfl]
    ring

/-- **The divisor of a rational function has degree zero**, over any field. -/
theorem degree_principalDivisor_ratFunc (f : RatFunc k) :
    degree (principalDivisor f : Place k (RatFunc k) →₀ ℤ) = 0 := by
  rcases eq_or_ne f 0 with rfl | hf
  · simpa using degree_principalDivisor_polynomial (0 : k[X])
  have hd : algebraMap k[X] (RatFunc k) f.denom ≠ 0 := by simpa using f.denom_ne_zero
  have h : f * algebraMap k[X] (RatFunc k) f.denom = algebraMap k[X] (RatFunc k) f.num := by
    nth_rw 1 [← RatFunc.num_div_denom f]
    exact div_mul_cancel₀ _ hd
  have h' := degree_principalDivisor_polynomial f.num
  rwa [← h, principalDivisor_mul_ratFunc hf hd, degree_add, degree_principalDivisor_polynomial,
    add_zero] at h'

/-- The rational functions with no pole but one of order at most `n` at infinity are the polynomials
of degree at most `n`. -/
theorem forall_mem_divisorLattice_single_placeInfty_iff (n : ℕ) (f : RatFunc k) :
    (∀ x, f ∈ divisorLattice (Finsupp.single (placeInfty k) (n : ℤ)) x) ↔
      ∃ p : k[X], p.natDegree ≤ n ∧ algebraMap k[X] (RatFunc k) p = f := by
  classical
  constructor
  · intro h
    obtain ⟨p, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (RatFunc k) f fun u => by
      refine (mem_placeOfPrime_ring_iff u f).1 ((placeOfPrime u).ord_nonneg_iff.1 ?_)
      rcases h (placeOfPrime u) with rfl | h
      · exact (Place.ord_zero _).ge
      · rwa [Finsupp.single_eq_of_ne (placeOfPrime_ne_placeInfty u), neg_zero] at h
    refine ⟨p, ?_, rfl⟩
    rcases h (placeInfty k) with h | h
    · rw [show p = 0 by simpa using h, natDegree_zero]
      exact n.zero_le
    · rw [Finsupp.single_eq_same, ord_placeInfty, RatFunc.intDegree_polynomial] at h
      omega
  · rintro ⟨p, hp, rfl⟩ x
    refine Or.inr ?_
    rcases x.eq_placeInfty_or_exists_eq_placeOfPrime with rfl | ⟨w, rfl⟩
    · rw [Finsupp.single_eq_same, ord_placeInfty, RatFunc.intDegree_polynomial]
      omega
    · rw [Finsupp.single_eq_of_ne (placeOfPrime_ne_placeInfty w), neg_zero, Place.ord_nonneg_iff]
      exact w.valuation_le_one _

end Published3.FunctionField
