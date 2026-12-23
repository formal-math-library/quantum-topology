/-
Products of coefficients of Laurent polynomials with an integral product.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Gauss's lemma for Laurent polynomials

If the product of two Laurent polynomials over the field of fractions of an integrally closed domain
has coefficients in the domain, then so does each product of a coefficient of the first with a
coefficient of the second.

## Main results

* `LaurentPolynomial.coeff_mul_coeff_mem_valuationSubring`
* `LaurentPolynomial.coeff_mul_coeff_mem_range`
-/

open scoped LaurentPolynomial

namespace LaurentPolynomial

variable {K : Type*} [Field K]

/-- A Laurent polynomial that is not zero has a first coefficient of greatest value. -/
private theorem exists_first_max (V : ValuationSubring K) {f : K[T;T⁻¹]} (hf : f ≠ 0) :
    ∃ i, f.coeff i ≠ 0 ∧ (∀ j, V.valuation (f.coeff j) ≤ V.valuation (f.coeff i)) ∧
      ∀ j < i, V.valuation (f.coeff j) < V.valuation (f.coeff i) := by
  have hs : f.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.2 fun h => hf (AddMonoidAlgebra.coeff_eq_zero.1 h)
  obtain ⟨i, hi, hmax⟩ := f.coeff.support.exists_max_image
    (fun i => toLex (V.valuation (f.coeff i), -i)) hs
  have hi0 := Finsupp.mem_support_iff.1 hi
  have h (j) : V.valuation (f.coeff j) < V.valuation (f.coeff i) ∨
      V.valuation (f.coeff j) = V.valuation (f.coeff i) ∧ -j ≤ -i := by
    by_cases hj : f.coeff j = 0
    · exact .inl (by simpa [hj, zero_lt_iff] using hi0)
    · exact Prod.Lex.toLex_le_toLex.1 (hmax j (Finsupp.mem_support_iff.2 hj))
  exact ⟨i, hi0, fun j => (h j).elim le_of_lt fun h => h.1.le,
    fun j hj => (h j).resolve_right fun h => by omega⟩

/-- **Gauss's lemma for a valuation ring**: if the product has coefficients in the ring, so do the
products of the coefficients. -/
theorem coeff_mul_coeff_mem_valuationSubring (V : ValuationSubring K) {f g : K[T;T⁻¹]}
    (h : ∀ n, (f * g).coeff n ∈ V) (i j : ℤ) : f.coeff i * g.coeff j ∈ V := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  obtain ⟨a, ha, ha1, ha2⟩ := exists_first_max V hf
  obtain ⟨b, hb, hb1, hb2⟩ := exists_first_max V hg
  have key : V.valuation ((f * g).coeff (a + b)) = V.valuation (f.coeff a * g.coeff b) := by
    rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum,
      ← Finset.add_sum_erase _ _ (Finsupp.mem_support_iff.2 ha), neg_add_cancel_left]
    refine Valuation.map_add_eq_of_lt_left _ (Valuation.map_sum_lt _
      (V.valuation.ne_zero_iff.2 (mul_ne_zero ha hb)) fun c hc => ?_)
    have h0 {x : K} (hx : x ≠ 0) : 0 < V.valuation x := zero_lt_iff.2 (V.valuation.ne_zero_iff.2 hx)
    rw [map_mul, map_mul]
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hc) with hca | hca
    · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (ha2 c hca) (hb1 _) zero_le (h0 hb)
    · exact mul_lt_mul_of_le_of_lt_of_pos_of_nonneg (ha1 c) (hb2 _ (by omega))
        (h0 (Finsupp.mem_support_iff.1 (Finset.mem_of_mem_erase hc))) zero_le
  rw [← V.valuation_le_one_iff]
  refine le_trans ?_ (key.symm.trans_le ((V.valuation_le_one_iff _).2 (h _)))
  rw [map_mul, map_mul]
  exact mul_le_mul' (ha1 i) (hb1 j)

/-- **Gauss's lemma for an integrally closed domain**: if the product of two Laurent polynomials
over the field of fractions has coefficients in the domain, so do the products of their
coefficients. -/
theorem coeff_mul_coeff_mem_range {A : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Algebra A K] [IsFractionRing A K] {f g : K[T;T⁻¹]}
    (h : ∀ n, (f * g).coeff n ∈ (algebraMap A K).range) (i j : ℤ) :
    f.coeff i * g.coeff j ∈ (algebraMap A K).range := by
  have : IsIntegrallyClosedIn (integralClosure A K).toSubring K :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure A K) K)
  refine IsIntegrallyClosed.isIntegral_iff.1 (not_not.1 fun hn => ?_)
  obtain ⟨V, hV, hn⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure A K).toSubring) hn
  refine hn (coeff_mul_coeff_mem_valuationSubring V (fun n => hV ?_) i j)
  obtain ⟨a, ha⟩ := h n
  exact ha ▸ (integralClosure A K).algebraMap_mem a

end LaurentPolynomial
