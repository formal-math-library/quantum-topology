/-
Almost complex structures on the symmetric square of the plane that are tamed by the product
area form without being compatible with it.
-/
import Canon.Lemmas.HeegaardFloer.ShearedStructure
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Sheared almost complex structures of the symmetric square of the plane

In the coordinates `(s, p)` of the sum and the product on the symmetric square of the plane, the
endomorphism `(v, w) ↦ (i v, i w + F conj v)` has square `-1`, whatever the complex number `F`.
For a function `F` that is small against the distance of the two points and vanishes near the
diagonal, it is tamed by the form induced by the product area form; where `F` is not zero it is
not compatible with that form.

## Main definitions

* `HeegaardFloer.ShearedSquare.squareJ F`: the field of endomorphisms.
* `HeegaardFloer.ShearedSquare.squareBump`: a smooth function of absolute value at most `1 / 4`
  that vanishes near the diagonal and near the divisor of the point `0`.
-/

open scoped Manifold ContDiff

namespace HeegaardFloer
namespace ShearedSquare

/-- The field of endomorphisms `(v, w) ↦ (i v, i w + F conj v)`. -/
noncomputable def squareJ (F : (Fin 2 → ℂ) → ℂ) (x : Fin 2 → ℂ) :
    (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
  (Complex.I • ContinuousLinearMap.id ℂ (Fin 2 → ℂ)).restrictScalars ℝ +
    (ContinuousLinearMap.single ℝ (fun _ : Fin 2 => ℂ) 1).comp
      (F x • (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj (0 : Fin 2)))

/-- The value of the field. -/
theorem squareJ_apply (F : (Fin 2 → ℂ) → ℂ) (x y : Fin 2 → ℂ) :
    squareJ F x y =
      ![Complex.I * y 0, Complex.I * y 1 + F x * (starRingEnd ℂ) (y 0)] := by
  funext k
  fin_cases k <;> simp [squareJ]

/-- Its square is `-1`. -/
theorem squareJ_squareJ (F : (Fin 2 → ℂ) → ℂ) (x y : Fin 2 → ℂ) :
    squareJ F x (squareJ F x y) = -y := by
  rw [squareJ_apply, squareJ_apply]
  funext k
  fin_cases k
  · simp [← mul_assoc]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, Complex.conj_I,
      Fin.mk_one, Fin.isValue, Pi.neg_apply]
    linear_combination (y 1) * Complex.I_mul_I

/-- Where the function vanishes the field is multiplication by `i`. -/
theorem squareJ_of_eq_zero {F : (Fin 2 → ℂ) → ℂ} {x : Fin 2 → ℂ} (h : F x = 0) (y : Fin 2 → ℂ) :
    squareJ F x y = Complex.I • y := by
  rw [squareJ_apply, h]
  funext k
  fin_cases k <;> simp

/-- For a smooth function the field is smooth. -/
theorem contDiff_squareJ {F : (Fin 2 → ℂ) → ℂ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (squareJ F) := by
  unfold squareJ
  exact contDiff_const.add (contDiff_const.clm_comp (hF.smul contDiff_const))

/-- A smooth function of values in `[0, 1 / 4]` that vanishes where the square of the
difference of the two points has absolute value less than `1` and where their product has
absolute value less than `1 / 2`. -/
noncomputable def squareBump (x : Fin 2 → ℂ) : ℂ :=
  ((Real.smoothTransition (‖x 0 ^ 2 - 4 * x 1‖ ^ 2 - 1) *
    Real.smoothTransition (‖x 1‖ ^ 2 - 1 / 4) / 4 : ℝ) : ℂ)

/-- The function is smooth. -/
theorem contDiff_squareBump : ContDiff ℝ ∞ squareBump := by
  have h0 : ContDiff ℝ ∞ fun x : Fin 2 → ℂ => x 0 ^ 2 - 4 * x 1 :=
    ((contDiff_apply ℝ ℂ (0 : Fin 2)).pow 2).sub
      (contDiff_const.mul (contDiff_apply ℝ ℂ (1 : Fin 2)))
  refine Complex.ofRealCLM.contDiff.comp (((Real.smoothTransition.contDiff.comp
    ((h0.norm_sq ℝ).sub contDiff_const)).mul (Real.smoothTransition.contDiff.comp
    (((contDiff_apply ℝ ℂ (1 : Fin 2)).norm_sq ℝ).sub contDiff_const))).div_const 4)

/-- The function has absolute value at most `1 / 4`. -/
theorem norm_squareBump_le (x : Fin 2 → ℂ) : ‖squareBump x‖ ≤ 1 / 4 := by
  rw [squareBump, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
    have := Real.smoothTransition.nonneg (‖x 0 ^ 2 - 4 * x 1‖ ^ 2 - 1)
    have := Real.smoothTransition.nonneg (‖x 1‖ ^ 2 - 1 / 4)
    positivity)]
  have := Real.smoothTransition.le_one (‖x 0 ^ 2 - 4 * x 1‖ ^ 2 - 1)
  have := Real.smoothTransition.le_one (‖x 1‖ ^ 2 - 1 / 4)
  have := Real.smoothTransition.nonneg (‖x 1‖ ^ 2 - 1 / 4)
  nlinarith

/-- The function vanishes near the diagonal and near the divisor of `0`. -/
theorem squareBump_eq_zero {x : Fin 2 → ℂ}
    (hx : x ∈ {x : Fin 2 → ℂ | ‖x 0 ^ 2 - 4 * x 1‖ < 1} ∪ {x | ‖x 1‖ < 1 / 2}) :
    squareBump x = 0 := by
  rw [squareBump]
  rcases hx with h | h <;> rw [Set.mem_ofPred_eq] at h
  · rw [Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg (x 0 ^ 2 - 4 * x 1)])]
    simp
  · rw [Real.smoothTransition.zero_of_nonpos (x := ‖x 1‖ ^ 2 - 1 / 4)
      (by nlinarith [norm_nonneg (x 1)])]
    simp

/-- At the coordinates `(0, -4)` of the pair `{2, -2}` the value is `1 / 4`. -/
theorem squareBump_pair : squareBump ![0, -4] = 1 / 4 := by
  rw [squareBump, Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le]
  all_goals norm_num

end ShearedSquare
end HeegaardFloer
