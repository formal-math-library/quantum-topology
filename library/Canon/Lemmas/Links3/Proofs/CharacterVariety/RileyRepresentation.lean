import Canon.Other.Proofs.Lemmas.CharacterVariety.FigureEight.Eigenvalues
import Canon.Published2.FigureEightGroup
import Canon.Published2.RileyForm

/-!
# Riley's representations of the trefoil and of the figure eight

`Canon.CharacterVariety.TrefoilGroup.upperMatrix` and `lowerMatrix` are the two matrices of Riley's
normal form over the Laurent polynomials, with the eigenvalue `T` and the only parameter for which
the relation of the trefoil group holds. `Canon.CharacterVariety.FigureEightGroup.riley` and `curve`
are the Riley polynomial and the A-polynomial of the figure eight.

## Main results

* `Published3.Links.Riley.upperMatrix_eq` and `Published3.Links.Riley.lowerMatrix_eq`
* `Published3.Links.Riley.riley_eq_eval`
* `Published3.Links.Riley.curve_eq_aeval`
-/

open Matrix
open scoped MatrixGroups

namespace Published3.Links.Riley

open Canon.CharacterVariety

section Trefoil

open LaurentPolynomial Published2.RileyForm

theorem coe_inv_unit_T : (((isUnit_T 1).unit⁻¹ : (ℂ[T;T⁻¹])ˣ) : ℂ[T;T⁻¹]) = T (-1) :=
  Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec, ← T_add]; simp)

/-- The first matrix of the trefoil is the one of Riley's normal form with the eigenvalue `T`. -/
theorem upperMatrix_eq : TrefoilGroup.upperMatrix = firstMeridian (isUnit_T 1).unit := by
  have h (u : (ℂ[T;T⁻¹])ˣ) : (firstMeridian u).1 = !![↑u, 1; 0, ↑u⁻¹] := rfl
  refine Subtype.ext (TrefoilGroup.coe_upperMatrix.trans ?_)
  rw [h, coe_inv_unit_T, IsUnit.unit_spec]

/-- The second matrix of the trefoil is the one of Riley's normal form with the eigenvalue `T` and
the parameter `1 - T² - T⁻²`. -/
theorem lowerMatrix_eq :
    TrefoilGroup.lowerMatrix = secondMeridian (isUnit_T 1).unit (1 - T 2 - T (-2)) := by
  have h (u : (ℂ[T;T⁻¹])ˣ) (v : ℂ[T;T⁻¹]) : (secondMeridian u v).1 = !![↑u, 0; v, ↑u⁻¹] := rfl
  refine Subtype.ext (TrefoilGroup.coe_lowerMatrix.trans ?_)
  rw [h, coe_inv_unit_T, IsUnit.unit_spec]

end Trefoil

section FigureEight

open FigureEightGroup

/-- The Riley polynomial of the figure eight at a non-zero eigenvalue `μ` of the meridian, as a
function of the entry `τ`. -/
theorem riley_eq_eval (μ : ℂˣ) (τ : ℂ) :
    riley μ τ = (Published2.FigureEightGroup.rileyPolynomial μ).eval τ := by
  simp [riley, Published2.FigureEightGroup.rileyPolynomial]
  ring

/-- At `μ = 0`, which is no eigenvalue of a matrix in `SL₂(ℂ)` and where the official polynomial is
not defined, the formula of the proofs has the value `τ² - 3 τ + 3`. -/
theorem riley_zero (τ : ℂ) : riley 0 τ = τ ^ 2 - 3 * τ + 3 := by
  simp [riley]
  ring

/-- The curve of the figure eight is its A-polynomial, written as a polynomial in `l` over the
polynomials in `m`. -/
theorem curve_eq_aeval :
    curve = MvPolynomial.aeval
      ![(Polynomial.X : Polynomial (Polynomial ℂ)), Polynomial.C Polynomial.X]
      Published2.FigureEightGroup.aPolynomial := by
  have h2 : (Polynomial.C 2 : Polynomial (Polynomial ℂ)) = 2 := map_ofNat _ 2
  simp [curve, Published2.FigureEightGroup.aPolynomial, h2]
  ring

end FigureEight

end Published3.Links.Riley
