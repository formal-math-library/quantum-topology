/-
The divisors of degree zero on the line are the divisors of rational functions.
-/
import Canon.Lemmas.Links3.FunctionField.RationalDivisor

/-!
# Divisors of degree zero on the line

Over any field `k`, a divisor of `k(X)` of degree zero is the divisor of a rational function.
-/

namespace Published3.FunctionField

open AlgebraicSet IsDedekindDomain Polynomial

variable {k : Type*} [Field k]

/-- The divisor of a power of a rational function. -/
theorem principalDivisor_zpow_ratFunc (f : RatFunc k) (n : ℤ) :
    (principalDivisor (f ^ n) : Place k (RatFunc k) →₀ ℤ) = n • principalDivisor f := by
  ext x
  rw [Finsupp.smul_apply, principalDivisor_ratFunc_apply, principalDivisor_ratFunc_apply]
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, x.ord_pow, smul_eq_mul]
  · rw [zpow_neg, zpow_natCast, x.ord_inv, x.ord_pow, smul_eq_mul, neg_mul]

/-- A divisor on the line differs from a multiple of the point at infinity by the divisor of a
rational function. -/
theorem exists_principalDivisor_eq_sub_single (D : Place k (RatFunc k) →₀ ℤ) :
    ∃ f : RatFunc k, f ≠ 0 ∧ principalDivisor f = D - .single (placeInfty k) (degree D) := by
  induction D using Finsupp.induction_linear with
  | zero =>
    refine ⟨1, one_ne_zero, ?_⟩
    ext x
    simp [principalDivisor_ratFunc_apply, degree]
  | add D E hD hE =>
    obtain ⟨f, hf, hf'⟩ := hD
    obtain ⟨g, hg, hg'⟩ := hE
    refine ⟨f * g, mul_ne_zero hf hg, ?_⟩
    rw [principalDivisor_mul_ratFunc hf hg, hf', hg', degree_add, Finsupp.single_add,
      add_sub_add_comm]
  | single x n =>
    rw [degree_single]
    rcases x.eq_placeInfty_or_exists_eq_placeOfPrime with rfl | ⟨u, rfl⟩
    · refine ⟨1, one_ne_zero, ?_⟩
      ext x
      simp [principalDivisor_ratFunc_apply, placeDegree_placeInfty]
    · obtain ⟨p, hp⟩ := (IsPrincipalIdealRing.principal u.asIdeal).principal
      have hp0 : algebraMap k[X] (RatFunc k) p ≠ 0 := by
        rw [ne_eq, map_eq_zero_iff _ (RatFunc.algebraMap_injective k)]
        rintro rfl
        exact u.ne_bot (by simpa using hp)
      refine ⟨algebraMap k[X] (RatFunc k) p ^ n, zpow_ne_zero n hp0, ?_⟩
      rw [principalDivisor_zpow_ratFunc, principalDivisor_irreducible u hp,
        placeDegree_placeOfPrime u hp, smul_sub, Finsupp.smul_single, Finsupp.smul_single,
        smul_eq_mul, smul_eq_mul, mul_one]

/-- **Divisors on the line**: a divisor of degree zero is the divisor of a rational function. -/
theorem exists_principalDivisor_eq {D : Place k (RatFunc k) →₀ ℤ} (hD : degree D = 0) :
    ∃ f : RatFunc k, f ≠ 0 ∧ principalDivisor f = D := by
  simpa [hD] using exists_principalDivisor_eq_sub_single D

/-- The place of a point of the line has the degree one. -/
theorem placeDegree_placeAt (a : k) : placeDegree (placeAt a) = 1 :=
  (placeDegree_placeOfPrime (idealXSubC a) rfl).trans (natDegree_X_sub_C a)

end Published3.FunctionField
