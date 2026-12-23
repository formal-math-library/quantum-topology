/-
The polynomials of series of coloured open diagrams for the weight system of `sl_2`.
-/
import Canon.Lemmas.Jacobi.SO3PolynomialProduct
import Canon.Lemmas.Jacobi.WheelsPairing.Series
import Canon.Lemmas.LieSuper.SlTwoEpsilon
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Series of polynomials of `sl_2` and pairings through struts

A series of coloured open diagrams gives the series in `ℏ` of the polynomials in vectors of three
coordinates of its terms, the term of degree `d` scaled by `(-2) ^ d`. This is an algebra map that
commutes with the exponential, and the weight system of `sl_2` of a pairing through struts is
computed from it by Wick pairings.

* `Jacobi.slTwoPolynomialSeries`
* `Jacobi.slTwoPolynomialSeries_exp`
* `Jacobi.coeff_slWeightSeries_two_pairingSeries`
-/

noncomputable section

namespace Jacobi

open Finset PowerSeries

variable {p : ℕ}

/-- The polynomial of the cross product, as an algebra map on coloured open diagrams. -/
def so3PolynomialHom :
    TangleSpace ℂ (colourKinds p) →ₐ[ℂ] MvPolynomial (Colour p × Fin 3) ℂ :=
  AlgHom.ofLinearMap (so3Polynomial ℂ p) so3Polynomial_one so3Polynomial_mul

/-- The polynomials of a series, as a ring map: the term of degree `d` is scaled by
`(-2) ^ d`. -/
def slTwoPolynomialSeries :
    GradedCompletion (TangleSpace.degreePart ℂ (colourKinds p)) →+*
      PowerSeries (MvPolynomial (Colour p × Fin 3) ℂ) :=
  ((rescale (MvPolynomial.C (-2 : ℂ))).comp
    (PowerSeries.map (so3PolynomialHom (p := p)).toRingHom)).comp
      (GradedCompletion (TangleSpace.degreePart ℂ (colourKinds p))).val.toRingHom

/-- The coefficient of degree `d`. -/
theorem coeff_slTwoPolynomialSeries
    (x : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds p))) (d : ℕ) :
    coeff d (slTwoPolynomialSeries x) = MvPolynomial.C ((-2 : ℂ) ^ d) *
      so3Polynomial ℂ p (GradedCompletion.component _ d x) := by
  rw [slTwoPolynomialSeries, RingHom.comp_apply, RingHom.comp_apply, coeff_rescale,
    PowerSeries.coeff_map, map_pow]
  rfl

/-- The map commutes with the exponential, degree by degree. -/
theorem coeff_slTwoPolynomialSeries_exp
    (x : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds p))) (d : ℕ) :
    coeff d (slTwoPolynomialSeries (GradedCompletion.exp x)) =
      ∑ n ∈ range (d + 1), MvPolynomial.C ((n.factorial : ℂ)⁻¹) *
        coeff d (slTwoPolynomialSeries x ^ n) := by
  rw [coeff_slTwoPolynomialSeries, GradedCompletion.component_apply, GradedCompletion.exp]
  simp only [PowerSeries.coeff_mk, map_sum, mul_sum, map_smul, ← map_pow slTwoPolynomialSeries,
    coeff_slTwoPolynomialSeries, MvPolynomial.smul_eq_C_mul, map_inv₀, map_natCast]
  refine sum_congr rfl fun n _ => ?_
  rw [GradedCompletion.component_apply, SubmonoidClass.coe_pow]
  ring

/-- The weight system of `sl_2` on a pairing through struts of a series without strut components
is a sum of Wick pairings of homogeneous parts. -/
theorem coeff_slWeightSeries_two_pairingSeries (A : Matrix (Colour p) (Colour p) ℂ)
    (P : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds p)))
    (hP : ∀ d, GradedCompletion.component _ d P ∈ strutFreePart ℂ p) (n : ℕ) :
    PowerSeries.coeff n (slWeightSeries ℂ 2 (pairingSeries A P)) =
      (-2) ^ n * ∑ d ∈ Icc n (4 * n), MvPolynomial.wickPairing (scalarExtension ℂ p A)
        (MvPolynomial.homogeneousComponent (2 * d - 2 * n) (so3Polynomial ℂ p
          (GradedCompletion.component _ d P))) := by
  rw [coeff_slWeightSeries_two, component_pairingSeries]
  congr 1
  simp only [map_sum]
  rw [Finset.sum_congr rfl fun d _ => epsilonWeight_vertexProj_strutPairing A (hP d)
    (GradedCompletion.component_mem _ _), ← sum_filter]
  refine sum_congr (Finset.ext fun d => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_range, mem_Icc]
  omega

end Jacobi

end
