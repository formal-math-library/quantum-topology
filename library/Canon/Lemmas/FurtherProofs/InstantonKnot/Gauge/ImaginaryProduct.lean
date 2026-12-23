/-
The product of self-dual two-forms with imaginary one-forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Symbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormProduct

/-!
# The product of self-dual two-forms with imaginary one-forms

The product of self-dual two-forms with one-forms preserves the forms with imaginary values.

## Main definition

* `FurtherProofs.InstantonKnot.imaginaryProduct`: the product.

## Main results

* `FurtherProofs.InstantonKnot.imaginarySymbol_imaginaryProduct`: it commutes with the symbol of
  the deformation operator.
* `FurtherProofs.InstantonKnot.QuaternionBundle.isParallelPairing_imaginaryProduct`: the product
  is parallel.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The product of pairs of a function and a self-dual two-form with imaginary one-forms. -/
def imaginaryProduct : (PiLp 2 fun _ : Fin 4 => ℝ) →ₗ[ℝ] ImaginaryForm 4 →ₗ[ℝ] ImaginaryForm 4 :=
  ((formProduct ℍ[ℝ]).compl₂ toForm.toLinearMap).compr₂ imaginaryPart.toLinearMap

theorem toForm_imaginaryProduct (w : PiLp 2 fun _ : Fin 4 => ℝ) (a : ImaginaryForm 4) :
    toForm (imaginaryProduct w a) = formProduct ℍ[ℝ] w (toForm a) :=
  toForm_imaginaryPart fun i => by
    change (∑ k, productMatrix w i k • toForm a k).re = 0
    simp [Fin.sum_univ_four]

/-- Self-dual two-forms are complex structures up to their length. -/
theorem imaginaryProduct_imaginaryProduct {w : PiLp 2 fun _ : Fin 4 => ℝ} (hw : w 0 = 0)
    (a : ImaginaryForm 4) : imaginaryProduct w (imaginaryProduct w a) = -(‖w‖ ^ 2 • a) :=
  toForm.injective <| by
    rw [toForm_imaginaryProduct, toForm_imaginaryProduct, formProduct_formProduct hw, map_neg,
      map_smul]

/-- **The product commutes with the symbol** of the deformation operator. -/
theorem imaginarySymbol_imaginaryProduct (w : PiLp 2 fun _ : Fin 4 => ℝ) (k : Fin 4)
    (a : ImaginaryForm 4) :
    imaginarySymbol k (imaginaryProduct w a) = imaginaryProduct w (imaginarySymbol k a) :=
  toForm.injective <| by
    rw [toForm_imaginarySymbol, toForm_imaginaryProduct, toForm_imaginaryProduct,
      toForm_imaginarySymbol, valueSymbol_formProduct]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}

/-- **The product with imaginary one-forms is parallel.** -/
theorem QuaternionBundle.isParallelPairing_imaginaryProduct (F : QuaternionBundle T) :
    IsParallelPairing (MetricBundle.trivial T ℝ).values F.imaginaryForms F.imaginaryForms
      imaginaryProduct where
  turn {k x} hk w a := toForm.injective <| by
    have h := isParallel_toForm (F := F)
    refine (h.turn hk _).symm.trans ?_
    refine (congrArg (F.forms.turn k x) (toForm_imaginaryProduct w a)).trans ?_
    refine (F.toMetricBundle.isParallelPairing_formProduct.turn hk w _).trans ?_
    rw [toForm_imaginaryProduct]
    exact congrArg _ (h.turn hk a)
  form {k x} hk i w a := toForm.injective <| by
    have h := isParallel_toForm (F := F)
    refine (h.form hk i _).symm.trans ?_
    refine (congrArg (F.forms.form k i x) (toForm_imaginaryProduct w a)).trans ?_
    refine (F.toMetricBundle.isParallelPairing_formProduct.form hk i w _).trans ?_
    rw [map_add, toForm_imaginaryProduct, toForm_imaginaryProduct]
    exact congrArg (_ + formProduct ℍ[ℝ] w ·) (h.form hk i a)

end FurtherProofs.InstantonKnot
