/-
The figure-eight augmentation polynomial against the cubic of the coloured invariants.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.FigureEightAPolynomial
import Canon.Lemmas.KnotContact.FigureEightPolynomial

/-!
# The substitution for the figure-eight knot

At `λ = L⁻¹ α⁻¹`, `μ = M`, `V = α²` the augmentation polynomial of the figure-eight knot is
`α⁻¹ L⁻³` times the cubic of the coloured invariants.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `KnotContact.exists_unit_aeval_figureEightPoly`: the substitution.
-/

noncomputable section

-- the iterated polynomial rings need one more step of pending instance search
set_option maxSynthPendingDepth 4

namespace KnotContact

open MvPolynomial
open scoped LaurentPolynomial

/-- **The substitution** `λ = L⁻¹ α⁻¹`, `μ = M`, `V = α²` into the polynomial gives the cubic of
the coloured invariants times a unit. -/
theorem exists_unit_aeval_figureEightPoly :
    ∃ u : (ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹])ˣ,
      aeval (![LaurentPolynomial.T (-1) *
            LaurentPolynomial.C (LaurentPolynomial.C (LaurentPolynomial.T (-1))),
          LaurentPolynomial.C (LaurentPolynomial.T 1),
          LaurentPolynomial.C (LaurentPolynomial.C (LaurentPolynomial.T 2))] :
            Fin 3 → ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹]) (figureEightPoly ℤ) =
        u * Polynomial.toLaurent (Homfly.SymColour.figureEightCubic.map
          (Polynomial.toLaurent (R := ℤ[T;T⁻¹]))) := by
  set a : ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹] :=
    LaurentPolynomial.C (LaurentPolynomial.C (LaurentPolynomial.T 1)) with ha
  set a' : ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹] :=
    LaurentPolynomial.C (LaurentPolynomial.C (LaurentPolynomial.T (-1))) with ha'
  set x : ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹] := LaurentPolynomial.C (LaurentPolynomial.T 1) with hx
  set y : ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹] := LaurentPolynomial.T 1 with hy
  set y' : ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹] := LaurentPolynomial.T (-1) with hy'
  have haa : a * a' = 1 := by
    simp only [ha, ha']
    rw [← map_mul, ← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
      map_one, map_one]
  have hyy : y * y' = 1 := by
    rw [hy, hy', ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have h2 : LaurentPolynomial.C (LaurentPolynomial.C (LaurentPolynomial.T 2)) = a ^ 2 := by
    rw [ha, ← map_pow, ← map_pow, LaurentPolynomial.T_pow]
    norm_num
  have hA : Polynomial.toLaurent (Homfly.SymColour.figureEightCubic.map
      (Polynomial.toLaurent (R := ℤ[T;T⁻¹]))) =
      a ^ 2 * x ^ 2 * (a ^ 2 * x - 1) - a * (a ^ 4 * x ^ 5 - 2 * a ^ 4 * x ^ 4 + 2 * x - 1) * y +
        (a ^ 6 * x ^ 5 - 2 * a ^ 4 * x ^ 4 + 2 * a ^ 2 * x - 1) * y ^ 2 -
        a ^ 3 * x ^ 2 * (x - 1) * y ^ 3 := by
    simp [Homfly.SymColour.figureEightCubic, Homfly.SymColour.figureEightCubicAt, ha, hx, hy,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_ofNat]
    ring
  obtain ⟨w, hw⟩ : IsUnit (a' * y' ^ 3) :=
    (IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact haa)).mul
      ((IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hyy)).pow 3)
  refine ⟨w, ?_⟩
  rw [hw, hA, aeval_figureEightPoly, h2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  linear_combination
    (x ^ 2 * (a ^ 2 * x - 1) * y' ^ 3 * a' * a ^ 2 * (a * a' + 1) -
        (a ^ 4 * x ^ 5 - 2 * a ^ 4 * x ^ 4 + 2 * x - 1) * a' * a * y' ^ 2 +
        x ^ 2 * (x - 1) * a ^ 2) * haa +
      ((a ^ 4 * x ^ 5 - 2 * a ^ 4 * x ^ 4 + 2 * x - 1) * a * a' * y' ^ 2 -
        (a ^ 6 * x ^ 5 - 2 * a ^ 4 * x ^ 4 + 2 * a ^ 2 * x - 1) * a' * y' * (y * y' + 1) +
        x ^ 2 * (x - 1) * a ^ 3 * a' * ((y * y') ^ 2 + y * y' + 1)) * hyy

end KnotContact
