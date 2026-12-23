/-
Q-deformed A-polynomials are unique up to a unit.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.FigureEightAPolynomial

/-!
# Uniqueness of Q-deformed A-polynomials

Two primitive operators of least order of one sequence are proportional over `ℚ(a, q)(x)`, hence
differ by a unit of `ℤ[a^±1, q^±1]`.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

open Polynomial
open scoped LaurentPolynomial

namespace Homfly.SymColour

set_option maxSynthPendingDepth 3 in
/-- Two Q-deformed A-polynomials of one sequence differ by a unit of `ℤ[a^±1]`. -/
theorem exists_unit_mul_eq_of_isQDeformedAPolynomial {f : ℕ → AQField} {A A' : ℤ[T;T⁻¹][X][X]}
    (hA : IsQDeformedAPolynomial f A) (hA' : IsQDeformedAPolynomial f A') :
    ∃ r : ℤ[T;T⁻¹], IsUnit r ∧ A' = C (C r) * A := by
  obtain ⟨γ, hγ, hrec, hmin, rfl⟩ := hA
  obtain ⟨γ', hγ', hrec', hmin', rfl⟩ := hA'
  let := laurentToAQField.toAlgebra
  have := isFractionRing_laurentToAQField
  have := uniqueFactorizationMonoid_laurent
  have hinj : Function.Injective (mapRingHom laurentToAQField) :=
    map_injective _ laurentToAQField_injective
  have hne : ∀ δ : ℤ[T;T⁻¹][T;T⁻¹][X][X], δ.IsPrimitive →
      δ.map (mapRingHom laurentToAQField) ≠ 0 :=
    fun δ hδ => (Polynomial.map_ne_zero_iff hinj).2 hδ.ne_zero
  have he := natDegree_map_eq_of_injective hinj γ
  have he' := natDegree_map_eq_of_injective hinj γ'
  obtain ⟨u, v, hu, hv, huv⟩ := recursion_C_mul_eq hrec hrec' (hne _ hγ) (hne _ hγ')
    (fun β hβ h => he.le.trans (hmin β hβ h))
    (he'.le.trans (hmin' _ (hne _ hγ) hrec))
  obtain ⟨r, hr, rfl⟩ := exists_isUnit_mul_eq (F := AQField) hγ hγ' hu hv huv
  refine ⟨LaurentPolynomial.eval₂ (RingHom.id ℤ[T;T⁻¹]) 1 r, hr.map _, ?_⟩
  rw [Polynomial.map_mul, map_C, coe_mapRingHom, map_C]

end Homfly.SymColour

end
