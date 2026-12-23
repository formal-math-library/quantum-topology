import Canon.Lemmas.AlgebraicSet.RatFuncPlaces
import Canon.Lemmas.Links3.FunctionField.Approximation

/-!
# Approximation of rational functions

Rational functions in one variable over a field that are given at all places of the projective line,
regular at almost all of them, can be matched by one rational function, up to regular functions.

## Main results

* `AlgebraicSet.exists_forall_sub_mem_placeOfPrime`: the places of the affine line.
* `AlgebraicSet.exists_sub_mem_placeInfty`: a rational function is the sum of a polynomial and of a
  function that is regular at infinity.
-/

namespace AlgebraicSet

open IsDedekindDomain Polynomial

variable {k : Type*} [Field k]

/-- Approximation at all places of the affine line. -/
theorem exists_forall_sub_mem_placeOfPrime (r : Place k (RatFunc k) → RatFunc k)
    (hr : ∀ᶠ x in Filter.cofinite, r x ∈ x.ring) :
    ∃ f, ∀ u : HeightOneSpectrum k[X], r (placeOfPrime u) - f ∈ (placeOfPrime u).ring :=
  exists_forall_valuation_sub_le_one (fun u => r (placeOfPrime u))
    (Set.Finite.preimage placeOfPrime_injective.injOn (Filter.eventually_cofinite.1 hr))

/-- A rational function is regular at infinity if its degree is not positive. -/
theorem mem_placeInfty_ring_iff {f : RatFunc k} :
    f ∈ (placeInfty k).ring ↔ f = 0 ∨ f.intDegree ≤ 0 := by
  classical
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  change RatFunc.inftyValuation k f ≤ 1 ↔ _
  rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_nonzero k hf, ← WithZero.exp_zero,
    WithZero.exp_le_exp, or_iff_right hf]

/-- A rational function is the sum of a polynomial and of a function that is regular at
infinity. -/
theorem exists_sub_mem_placeInfty (g : RatFunc k) :
    ∃ p : k[X], g - algebraMap k[X] (RatFunc k) p ∈ (placeInfty k).ring := by
  have hb : algebraMap k[X] (RatFunc k) g.denom ≠ 0 := by simpa using g.denom_ne_zero
  refine ⟨g.num / g.denom, mem_placeInfty_ring_iff.2 ?_⟩
  have h : g - algebraMap k[X] (RatFunc k) (g.num / g.denom) =
      algebraMap k[X] (RatFunc k) (g.num % g.denom) / algebraMap k[X] (RatFunc k) g.denom := by
    rw [eq_div_iff hb, sub_mul, EuclideanDomain.mod_eq_sub_mul_div, map_sub, map_mul]
    nth_rewrite 1 [← g.num_div_denom]
    rw [div_mul_cancel₀ _ hb, mul_comm]
  rw [h]
  rcases eq_or_ne (g.num % g.denom) 0 with h0 | h0
  · exact .inl (by rw [h0, map_zero, zero_div])
  · refine .inr ?_
    rw [RatFunc.intDegree_div (by simpa using h0) hb, RatFunc.intDegree_polynomial,
      RatFunc.intDegree_polynomial, sub_nonpos, Nat.cast_le]
    exact natDegree_le_natDegree (EuclideanDomain.mod_lt _ g.denom_ne_zero).le

end AlgebraicSet
