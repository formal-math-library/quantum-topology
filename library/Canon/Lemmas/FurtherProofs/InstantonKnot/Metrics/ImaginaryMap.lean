/-
Matrices acting on the components of one-forms with imaginary values.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FormMap

/-!
# Matrices and one-forms with imaginary values

If the frames of a four-manifold change, the components of a one-form with imaginary values change
by matrices.

## Main definition

* `FurtherProofs.InstantonKnot.imaginaryMap B`: the matrix `B` acting on the components.

## Main results

* `FurtherProofs.InstantonKnot.imaginaryMap_mul`: products.
* `FurtherProofs.InstantonKnot.imaginaryMap_one`: the unit matrix.
-/

open scoped Quaternion
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The action of products of matrices on the components of one-forms. -/
theorem formMap_mul_id (A B : Matrix (Fin 4) (Fin 4) ℝ) (a : FormSpace) :
    formMap (A * B) (.id ℝ ℍ[ℝ]) a = formMap A (.id ℝ _) (formMap B (.id ℝ _) a) := by
  rw [formMap_formMap, ContinuousLinearMap.id_comp]

/-- The matrix `B` acting on the components of a one-form with imaginary values. -/
def imaginaryMap (B : Matrix (Fin 4) (Fin 4) ℝ) : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4 :=
  imaginaryPart ∘L formMap B (.id ℝ _) ∘L toForm.toContinuousLinearMap

theorem toForm_imaginaryMap (B : Matrix (Fin 4) (Fin 4) ℝ) (a : ImaginaryForm 4) :
    toForm (imaginaryMap B a) = formMap B (.id ℝ _) (toForm a) :=
  toForm_imaginaryPart fun i => by
    show formMap B (.id ℝ _) (toForm a) i ∈ imaginary
    rw [formMap_apply]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (re_toForm a j)

theorem imaginaryMap_mul (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    imaginaryMap (A * B) = imaginaryMap A ∘L imaginaryMap B :=
  ContinuousLinearMap.ext fun a => toForm.injective <| by
    rw [ContinuousLinearMap.comp_apply, toForm_imaginaryMap, toForm_imaginaryMap,
      toForm_imaginaryMap, formMap_mul_id]

theorem imaginaryMap_one : imaginaryMap 1 = .id ℝ _ :=
  ContinuousLinearMap.ext fun a => toForm.injective <| by
    rw [toForm_imaginaryMap, formMap_one_id]
    rfl

end FurtherProofs.InstantonKnot
