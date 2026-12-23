/-
Associates of monic Laurent polynomials.
-/
import Canon.Algebra.LaurentBreadth
import Canon.Lemmas.LaurentPolynomial.Units

/-!
# Associates of monic Laurent polynomials

Over a domain the units of the Laurent polynomials are the monomials with unit coefficient, so an
associate of a monic Laurent polynomial is monic.

* `LaurentPolynomial.IsMonic.of_associated`: the statement.
-/

open scoped LaurentPolynomial

namespace LaurentPolynomial

/-- An associate of a monic Laurent polynomial over a domain is monic. -/
theorem IsMonic.of_associated {R : Type*} [CommRing R] [IsDomain R] {f g : R[T;T⁻¹]}
    (hf : f.IsMonic) (h : Associated f g) : g.IsMonic := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨k, a, ha, hu⟩ := isUnit_iff_exists_C_mul_T.1 u.isUnit
  obtain ⟨n, hdeg, hn⟩ := hf
  have hc : ∀ j, (f * (u : R[T;T⁻¹])).coeff j = f.coeff (j - k) * a := fun j => by
    rw [hu, ← single_eq_C_mul_T, sub_eq_add_neg]
    exact AddMonoidAlgebra.coeff_mul_single_apply f a k j
  refine ⟨n + k, le_antisymm ?_ ?_, by rw [hc, add_sub_cancel_right]; exact hn.mul ha⟩
  · refine Finset.max_le fun j hj => WithBot.coe_le_coe.2 ?_
    rw [Finsupp.mem_support_iff, hc] at hj
    have hle : ((j - k : ℤ) : WithBot ℤ) ≤ f.degree :=
      Finset.le_max (Finsupp.mem_support_iff.2 (left_ne_zero_of_mul hj))
    rw [hdeg, WithBot.coe_le_coe] at hle
    omega
  · refine Finset.le_max (Finsupp.mem_support_iff.2 ?_)
    rw [hc, add_sub_cancel_right]
    exact (hn.mul ha).ne_zero

end LaurentPolynomial
