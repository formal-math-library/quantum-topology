/-
First properties of Conway-normalised Laurent polynomials.
-/
import Canon.Alexander.Normalized
import Canon.Lemmas.Alexander.Unknot

/-!
# First properties of Conway-normalised Laurent polynomials

## Main results

* `Alexander.isConwayNormalized_one`, `Alexander.IsConwayNormalized.mul`: the normalised
  Laurent polynomials form a submonoid.
* `Alexander.IsConwayNormalized.eq_of_associated`: two associated normalised Laurent polynomials
  are equal, so an Alexander polynomial has at most one normalised representative.

## The normalised Alexander polynomial is unique

Two Alexander polynomials of a space differ by a unit `± T ^ n` of `ℤ[T;T⁻¹]`, possibly after the
substitution `T ↦ T⁻¹`. A Conway-normalised Laurent polynomial is fixed by this substitution, and
two associated Conway-normalised Laurent polynomials are equal. So a space has at most one
Conway-normalised Alexander polynomial, and one may speak of *the* normalised Alexander polynomial
of a knot.

* `Alexander.IsConwayNormalized.eq_of_isAlexanderPolynomial`: uniqueness.
* `Alexander.isAlexanderPolynomial_unknot_complement_and_isConwayNormalized_iff`: the normalised
  Alexander polynomial of the unknot is `1`.
-/

open scoped LaurentPolynomial
open LaurentPolynomial

namespace FurtherProofs.RationalSurgery.Alexander

open _root_.Alexander
open FurtherProofs.RationalSurgery

/-- The constant `1`, the Alexander polynomial of the unknot, is Conway-normalised. -/
theorem isConwayNormalized_one : IsConwayNormalized 1 :=
  ⟨map_one _, map_one _⟩

/-- A Conway-normalised Laurent polynomial is not zero. -/
theorem IsConwayNormalized.ne_zero {Δ : ℤ[T;T⁻¹]} (h : IsConwayNormalized Δ) : Δ ≠ 0 := by
  rintro rfl
  have h2 := h.2
  rw [map_zero] at h2
  exact zero_ne_one h2

/-- Two associated Laurent polynomials that are both Conway-normalised are equal: a class of
Laurent polynomials up to units `± T ^ k` has at most one normalised member. -/
theorem IsConwayNormalized.eq_of_associated {Δ₁ Δ₂ : ℤ[T;T⁻¹]} (h₁ : IsConwayNormalized Δ₁)
    (h₂ : IsConwayNormalized Δ₂) (h : Associated Δ₁ Δ₂) : Δ₁ = Δ₂ := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨n, hu | hu⟩ := int_isUnit_iff.mp u.isUnit
  · have h3 : invert (Δ₁ * (u : ℤ[T;T⁻¹])) = Δ₁ * u := h₂.1
    rw [map_mul, h₁.1, hu, invert_T] at h3
    have h4 : (T (-n) : ℤ[T;T⁻¹]) = T n := mul_left_cancel₀ h₁.ne_zero h3
    have h5 : -n = n := T_injective h4
    have h6 : n = 0 := by omega
    rw [hu, h6, T_zero, mul_one]
  · have h3 : invert (Δ₁ * (u : ℤ[T;T⁻¹])) = Δ₁ * u := h₂.1
    rw [map_mul, h₁.1, hu, map_neg, invert_T] at h3
    have h4 : (-T (-n) : ℤ[T;T⁻¹]) = -T n := mul_left_cancel₀ h₁.ne_zero h3
    have h5 : -n = n := T_injective (neg_injective h4)
    have h6 : n = 0 := by omega
    have h7 := h₂.2
    rw [hu, h6, T_zero, mul_neg, mul_one, map_neg, h₁.2] at h7
    omega

/-! ### Uniqueness of the normalised Alexander polynomial -/

/-- A space has at most one Conway-normalised Alexander polynomial. -/
theorem IsConwayNormalized.eq_of_isAlexanderPolynomial {C : Type*} [TopologicalSpace C]
    {Δ Δ' : ℤ[T;T⁻¹]} (hΔ : IsConwayNormalized Δ) (hΔ' : IsConwayNormalized Δ')
    (h : IsAlexanderPolynomial C Δ) (h' : IsAlexanderPolynomial C Δ') : Δ = Δ' := by
  rcases h.associated_or h' with ha | ha
  · exact hΔ.eq_of_associated hΔ' ha
  · rw [hΔ'.1] at ha
    exact hΔ.eq_of_associated hΔ' ha

/-- The Conway-normalised Alexander polynomial of the unknot of the three-sphere is `1`, and no
other Laurent polynomial is one. -/
theorem isAlexanderPolynomial_unknot_complement_and_isConwayNormalized_iff (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial ↥(Knot.unknot.toSphere.complement) Δ ∧ IsConwayNormalized Δ ↔
      Δ = 1 := by
  have h1 : IsAlexanderPolynomial ↥(Knot.unknot.toSphere.complement) 1 :=
    (isAlexanderPolynomial_unknot_complement_iff 1).mpr isUnit_one
  constructor
  · rintro ⟨h, hn⟩
    exact hn.eq_of_isAlexanderPolynomial isConwayNormalized_one h h1
  · rintro rfl
    exact ⟨h1, isConwayNormalized_one⟩

end FurtherProofs.RationalSurgery.Alexander
