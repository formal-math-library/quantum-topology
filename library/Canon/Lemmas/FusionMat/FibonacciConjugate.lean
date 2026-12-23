import Canon.Lemmas.FusionMat.FibonacciComplex
import Canon.Lemmas.FusionMat.FibonacciGlobalDim
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# The Galois conjugate of the complex Fibonacci category

The parameter `a` of a Fibonacci category is a root of `a² + a = 1`.  The root
`φ - 1 = (√5 - 1)/2` gives the category `Fib complexDatum`, of global dimension
`2 + φ = (5 + √5)/2`; the other root `-φ` gives a category of global dimension
`3 - φ = (5 - √5)/2`.

* `FSymbol.Fibonacci.complexDatum_a`: the parameter of `complexDatum` is `φ - 1`.
* `FSymbol.Fibonacci.conjugateDatum`: the parameters with `a = -φ`.
* `FSymbol.Fibonacci.Fib.globalDim_complexDatum`, `globalDim_conjugateDatum`: the dimensions.
-/

open CategoryTheory Real

namespace FSymbol.Fibonacci

/-- The parameter of the complex Fibonacci category is `φ - 1`. -/
theorem complexDatum_a : complexDatum.a = ((goldenRatio - 1 : ℝ) : ℂ) := by
  change zeta - zeta ^ 4 - 1 = _
  rw [zeta_invPhi, Real.cos_pi_div_five]
  congr 1
  rw [goldenRatio]
  ring

/-- The parameters with `a = -φ` and `b = i √φ`. -/
noncomputable def conjugateDatum : Datum ℂ where
  a := ((-goldenRatio : ℝ) : ℂ)
  b := Complex.I * ((√goldenRatio : ℝ) : ℂ)
  b_mul_self := by
    have h : ((√goldenRatio : ℝ) : ℂ) * ((√goldenRatio : ℝ) : ℂ) = (goldenRatio : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt goldenRatio_pos.le]
    rw [Complex.ofReal_neg]
    linear_combination ((√goldenRatio : ℝ) : ℂ) ^ 2 * Complex.I_mul_I - h
  a_mul_self_add := by
    have h : ((goldenRatio : ℝ) : ℂ) ^ 2 = (goldenRatio : ℂ) + 1 := by
      exact_mod_cast goldenRatio_sq
    rw [Complex.ofReal_neg]
    linear_combination h

namespace Fib

/-- The complex Fibonacci category has global dimension `2 + φ`. -/
theorem globalDim_complexDatum [RightRigidCategory (Fib complexDatum)] :
    TensorCat.globalDim ℂ (Fib complexDatum) = ((2 + goldenRatio : ℝ) : ℂ) := by
  rw [globalDim_eq, complexDatum_a, ← Complex.ofReal_inv, ← Complex.ofReal_pow]
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_add]
  congr 1
  have h : (goldenRatio - 1)⁻¹ = goldenRatio :=
    inv_eq_of_mul_eq_one_right (by nlinarith [goldenRatio_sq])
  rw [h, goldenRatio_sq]
  ring

/-- The conjugate Fibonacci category has global dimension `3 - φ`. -/
theorem globalDim_conjugateDatum [RightRigidCategory (Fib conjugateDatum)] :
    TensorCat.globalDim ℂ (Fib conjugateDatum) = ((3 - goldenRatio : ℝ) : ℂ) := by
  rw [globalDim_eq, show conjugateDatum.a = ((-goldenRatio : ℝ) : ℂ) from rfl,
    ← Complex.ofReal_inv, ← Complex.ofReal_pow,
    show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_add]
  congr 1
  have h : (-goldenRatio)⁻¹ = 1 - goldenRatio :=
    inv_eq_of_mul_eq_one_right (by nlinarith [goldenRatio_sq])
  rw [h]
  nlinarith [goldenRatio_sq]

end Fib

end FSymbol.Fibonacci
