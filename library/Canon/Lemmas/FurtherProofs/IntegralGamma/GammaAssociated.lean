/-
The number `Γ` of associated Laurent polynomials.
-/
import Canon.Lemmas.Casson.GammaUnits
import Canon.Lemmas.LaurentPolynomial.Units

/-!
# `Γ` of associated Laurent polynomials

The units of `ℤ[T;T⁻¹]` are the monomials `± T ^ n`, and `Γ` does not see them.

## Main results

* `Casson.IsWalkerInvariant.gamma_congr`
-/

open scoped LaurentPolynomial

namespace Casson.IsWalkerInvariant

/-- `Γ` is the same for associated Laurent polynomials. -/
theorem gamma_congr {f g : ℤ[T;T⁻¹]} (h : Associated f g) : gamma g = gamma f := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨n, hn | hn⟩ := LaurentPolynomial.int_isUnit_iff.1 u.isUnit
  · rw [hn, mul_comm, LaurentPolynomial.T]
    exact gamma_single_mul n one_ne_zero f
  · rw [hn, mul_comm, LaurentPolynomial.T, ← AddMonoidAlgebra.single_neg]
    exact gamma_single_mul n (by decide) f

end Casson.IsWalkerInvariant
