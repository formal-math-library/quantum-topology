/-
Quotients by the twisted holomorphic forms under the symmetries of the covering.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoverField
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoverForm

/-!
# The symmetries of the quotients

The elements of the cokernel on the covering of the cylinder are twisted by the half turns and
unchanged under the translation by `i` and a half turn.  Their quotients by a twisted holomorphic
form have the same symmetries up to the signs by which the half turns act on this form.

## Main results

* `FurtherProofs.PropertyP.IsCoverField.formRe_add_I`: the translation.
* `FurtherProofs.PropertyP.IsCoverField.formRe_smul`: the half turns.
-/

open scoped Manifold Quaternion
open Manifold
open FloerAnalysis.Diag.Hyperelliptic
open Complex (I)

noncomputable section

namespace FurtherProofs.PropertyP

variable {n : Fin 3 → Curve 2 → ℝ} {u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r}
  {p : curveRoots.Cover} {a : Fin 2 → ℤˣ} {A : Fin 4 → ℂ × curveRoots.Cover → ℍ[ℝ]}
  {w : ℂ × curveRoots.Cover → FormSpace} {κ : ℂ} {l : Fin 3}

/-- At most one component does not change its sign. -/
theorem exists_quaternionSign_eq {g : Fin 2 → ℤˣ} (hg : g ≠ 1) :
    ∃ l₀, ∀ l, l ≠ l₀ → quaternionSign g l = -1 := by
  rcases Int.units_eq_one_or (g 0) with h0 | h0 <;> rcases Int.units_eq_one_or (g 1) with h1 | h1
  · exact absurd (funext fun i => by fin_cases i <;> simp [h0, h1]) hg
  · refine ⟨1, fun l hl => ?_⟩
    fin_cases l <;> simp_all [quaternionSign]
  · refine ⟨0, fun l hl => ?_⟩
    fin_cases l <;> simp_all [quaternionSign]
  · refine ⟨2, fun l hl => ?_⟩
    fin_cases l <;> simp_all [quaternionSign]

/-- The half turns change the signs of the twisted holomorphic forms. -/
theorem sheetForm_smul (g : Fin 2 → ℤˣ) (l : Fin 3) (p : curveRoots.Cover) :
    sheetForm l (g • p) = (quaternionSign g l : ℤ) * sheetForm l p := by
  obtain ⟨v, hv⟩ := IsCoverLift.exists_eq p
  rw [← hv.coverForm_eq_sheetForm, ← (hv.smul g).coverForm_eq_sheetForm,
    coverForm_scaleLift one_ne_zero]

theorem pairTwist_conj_partUnit (g : Fin 2 → ℤˣ) (l : Fin 3) :
    pairTwist g * partUnit l * (pairTwist g)⁻¹ = (quaternionSign g l : ℤ) • partUnit l := by
  have h0 : pairTwist g ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_pairTwist]; exact one_ne_zero)
  have h3 : ∀ x, unitJ * (unitI * x) = -(unitI * (unitJ * x)) := fun x => by
    rw [← mul_assoc, unitJ_mul_unitI, neg_mul, mul_assoc]
  rw [mul_inv_eq_iff_eq_mul₀ h0]
  rcases Int.units_eq_one_or (g 0) with h1 | h1 <;>
    rcases Int.units_eq_one_or (g 1) with h2 | h2 <;> fin_cases l <;>
    simp [pairTwist, partUnit, quaternionSign, h1, h2, h3, mul_assoc, unitJ_mul_unitI]

/-- The coefficients do not change if the components do not change. -/
theorem coordCoeff_smul (hp : curveRoots.proj p ∈ ordinary 2) (g : Fin 2 → ℤˣ) (B : Fin 3 → ℍ[ℝ]) :
    coordCoeff u B (g • p) = coordCoeff u B p := by
  funext l
  have h1 : ∀ m, frameDeriv (curveRoots.liftFrame u) m coverCoord (g • p) =
      frameDeriv (curveRoots.liftFrame u) m coverCoord p := fun m =>
    (((curveRoots.isTwist u).isFrameIdentification g).frameDeriv_comp (x := p) (Set.mem_univ p) m
      (f := coverCoord) (hasMFDerivAt_restrictScalars
        (mdifferentiableAt_coverCoord (p := g • p) hp.1)).mdifferentiableAt).symm
  simp only [coordCoeff, h1]

/-- The half turns change the signs of the coefficients. -/
theorem coordCoeff_conj (g : Fin 2 → ℤˣ) (B : Fin 3 → ℍ[ℝ]) (l : Fin 3) :
    coordCoeff u (fun k => pairTwist g * B k * (pairTwist g)⁻¹) p l =
      (quaternionSign g l : ℤ) * coordCoeff u B p l := by
  rcases Int.units_eq_one_or (quaternionSign g l) with h | h <;>
    simp [coordCoeff, complexCoeff, quaternionPart_pairTwist, h]

namespace IsCoverField

variable {hn : IsStableFrame 𝓘(ℝ, ℂ) n u} (h : IsCoverField hn a A w)
  (hp : curveRoots.proj p ∈ ordinary 2)

include h hp

/-- The quotient under the translation by `i`. -/
theorem formRe_add_I (ha : quaternionSign a l = 1) (z : ℂ) :
    formRe u κ l w (z + I, a • p) = formRe u κ l w (z, p) ∧
      formIm u κ l w (z + I, a • p) = formIm u κ l w (z, p) := by
  simp only [formRe_eq_sum, formIm_eq_sum, h.form_add_I, sheetForm_smul, ha, coordCoeff_smul hp]
  simp

/-- The half turns act on the quotient as on a quaternion, up to the sign of the form. -/
theorem formRe_smul (g : Fin 2 → ℤˣ) (z : ℂ) :
    formRe u κ l w (z, g • p) =
        (quaternionSign g l : ℤ) • (pairTwist g * formRe u κ l w (z, p) * (pairTwist g)⁻¹) ∧
      formIm u κ l w (z, g • p) =
        (quaternionSign g l : ℤ) • (pairTwist g * formIm u κ l w (z, p) * (pairTwist g)⁻¹) := by
  simp only [formRe_eq_sum, formIm_eq_sum, h.form_smul, twistForm_apply, coordCoeff_smul hp,
    coordCoeff_conj, sheetForm_smul, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum,
    mul_smul_comm, smul_mul_assoc, pairTwist_conj_partUnit]
  constructor <;> refine Finset.sum_congr rfl fun j _ => ?_ <;>
    rcases Int.units_eq_one_or (quaternionSign g l) with h1 | h1 <;>
    rcases Int.units_eq_one_or (quaternionSign g j) with h2 | h2 <;>
    simp [h1, h2, -Complex.mul_re, -Complex.mul_im]

end IsCoverField

end FurtherProofs.PropertyP
