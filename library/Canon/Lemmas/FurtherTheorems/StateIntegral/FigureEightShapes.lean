/-
The integral over the logarithmic shapes for the figure-eight knot as a state integral.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightAngleValues
import Canon.Lemmas.FurtherTheorems.StateIntegral.ShapeComparison

/-!
# The integral over the shapes for the figure-eight knot

For the Neumann–Zagier matrices of the figure-eight knot the integral over the logarithmic shapes is
the state integral with the square of the sum of the variables as its quadratic form, up to a
factor.

## Main results

* `FurtherTheorems.StateIntegral.FigureEight.hasStateIntegral_of_hasShapeIntegral`
-/

noncomputable section

open AndersenKashaev Complex MeasureTheory

open scoped Matrix Real

namespace FurtherTheorems.StateIntegral.FigureEight

variable {b s : ℂ} {D : NeumannZagierDatum Bool} {l m : Bool → ℤ} {θ : Bool → ℝ}

/-- The heights of the lines at strict angle structures, and those at which the integral
converges. -/
theorem integrable_strictAngles_iff (hD : HasMatrices D) (hb : 0 < b.re)
    (hθ : θ ∈ strictAngles D) :
    let y : Bool → ℝ := fun j => width b / 2 * (1 - θ j / π)
    (∀ j, y j ∈ Set.Ioo 0 (width b / 2)) ∧
      ((Integrable fun x => integrand D b l m (shapes b θ x)) ↔
        ∀ j, y false + y true - width b / 2 + (frequency b (l j) (m j)).re ∈ Set.Ioo 0 (y j)) :=
  have h := integral_strictAngles (l := l) (m := m) hD hb hθ
  ⟨h.1, h.2.1⟩

/-- The factor between the two forms of the integral. -/
theorem shapeFactor_eq (hD : HasMatrices D) (hb : b ≠ 0) : shapeFactor D b l m =
    exp (-(π * I * (b + b⁻¹) * ∑ j, (l j * b - m j / b))) := by
  rw [shapeFactor, gaussianFactor, quadraticMatrix_eq hD, inv_B_mulVec hD]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_bool, Matrix.of_apply]
  field_simp
  ring

/-- **The integral over the shapes as a state integral.** -/
theorem hasStateIntegral_of_hasShapeIntegral (hD : HasMatrices D)
    (h : HasShapeIntegral D b l m s) :
    HasStateIntegral (Matrix.of fun _ _ => 1) 1 (fun j => l j - 1 / 2) (fun j => m j + 1 / 2) b
      (exp (π * I * (b + b⁻¹) * ∑ j, (l j * b - m j / b)) * (s / (4 * π ^ 2))) := by
  convert (hasStateIntegral_datum_iff hD).1 h.hasStateIntegral using 1
  rw [shapeFactor_eq hD (Complex.ne_zero_of_re_pos h.1), exp_neg, Fintype.card_bool]
  have := exp_ne_zero (π * I * (b + b⁻¹) * ∑ j, (l j * b - m j / b))
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
  norm_num

end FurtherTheorems.StateIntegral.FigureEight

end
