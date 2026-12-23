/-
Isomorphisms of the one-forms at a point.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ImaginaryForms

/-!
# Isomorphisms of one-forms at a point

An invertible matrix acting on the components and an automorphism of the quaternions acting on the
values make an isomorphism of the one-forms at a point.  It keeps the one-forms with imaginary
values.

## Main definitions

* `FurtherProofs.InstantonKnot.formEquiv`: the isomorphism.
* `FurtherProofs.InstantonKnot.imaginaryEquiv`: its restriction to the one-forms with imaginary
  values.
-/

open scoped Quaternion

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {A : Matrix (Fin n) (Fin n) ℝ}

/-- An invertible matrix acting on the components of one-forms, and an isomorphism acting on their
values. -/
def formEquiv (hA : IsUnit A.det) (U : V ≃ₗᵢ[ℝ] W) :
    (PiLp 2 fun _ : Fin n => V) ≃L[ℝ] PiLp 2 fun _ : Fin n => W :=
  .equivOfInverse (formMap A (U : V →L[ℝ] W)) (formMap A⁻¹ (U.symm : W →L[ℝ] V))
    (fun a => by
      rw [formMap_formMap, Matrix.nonsing_inv_mul _ hA]
      simp)
    fun a => by
      rw [formMap_formMap, Matrix.mul_nonsing_inv _ hA]
      simp

@[simp]
theorem formEquiv_apply (hA : IsUnit A.det) (U : V ≃ₗᵢ[ℝ] W) (a : PiLp 2 fun _ : Fin n => V) :
    formEquiv hA U a = formMap A (U : V →L[ℝ] W) a := rfl

/-- Automorphisms keep imaginary values. -/
private theorem re_formMap {A : Matrix (Fin n) (Fin n) ℝ} {U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : ∀ p q, U (p * q) = U p * U q) (a : ImaginaryForm n) (i : Fin n) :
    (formMap A (U : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (toForm a) i).re = 0 := by
  rw [formMap_apply_eq, re_apply_of_map_mul hU]
  exact QuaternionBundle.re_sum_eq_zero fun l => by simp

variable {U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

private theorem symm_mul (hU : ∀ p q, U (p * q) = U p * U q) (p q : ℍ[ℝ]) :
    U.symm (p * q) = U.symm p * U.symm q := U.injective (by simp [hU])

/-- The isomorphism of the one-forms with imaginary values. -/
def imaginaryEquiv (hA : IsUnit A.det) (hU : ∀ p q, U (p * q) = U p * U q) :
    ImaginaryForm n ≃L[ℝ] ImaginaryForm n :=
  .equivOfInverse (imaginaryPart ∘L formMap A (U : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∘L
      toForm.toContinuousLinearMap)
    (imaginaryPart ∘L formMap A⁻¹ (U.symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∘L toForm.toContinuousLinearMap)
    (fun a => toForm.injective <| by
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
      rw [toForm_imaginaryPart (re_formMap (symm_mul hU) _), toForm_imaginaryPart (re_formMap hU a)]
      exact (formEquiv hA U).symm_apply_apply _)
    fun a => toForm.injective <| by
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
      rw [toForm_imaginaryPart (re_formMap hU _), toForm_imaginaryPart (re_formMap (symm_mul hU) a)]
      exact (formEquiv hA U).apply_symm_apply _

variable (hA : IsUnit A.det) (hU : ∀ p q, U (p * q) = U p * U q) (a : ImaginaryForm n)

theorem toForm_imaginaryEquiv :
    toForm (imaginaryEquiv hA hU a) = formMap A (U : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (toForm a) :=
  toForm_imaginaryPart (re_formMap hU a)

theorem toForm_imaginaryEquiv_symm : toForm ((imaginaryEquiv hA hU).symm a) =
    formMap A⁻¹ (U.symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (toForm a) :=
  toForm_imaginaryPart (re_formMap (symm_mul hU) a)

end FurtherProofs.InstantonKnot
