/-
Forms relative to the twisted holomorphic forms on the covering.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CurveCoord

/-!
# Quotients by a twisted holomorphic form

On the covering of the curve of genus two a self-dual form `w` without component along the Kähler
form is the real part of `F dx`, with three complex functions `F`.  This file defines their
quotients by one of the three twisted holomorphic forms, up to a constant factor.

## Main definitions

* `FurtherProofs.PropertyP.sheetForm`: the inverse of the coefficient of the holomorphic form.
* `FurtherProofs.PropertyP.formRe`, `FurtherProofs.PropertyP.formIm`: the real and imaginary
  parts of the quotients, as quaternions.
-/

open scoped Manifold Quaternion
open Manifold
open FloerAnalysis.Diag.Hyperelliptic

noncomputable section

namespace FurtherProofs.PropertyP

/-- The product `coverForm` as a function on the covering. -/
def sheetForm (l : Fin 3) (p : curveRoots.Cover) : ℂ := coverForm l (IsCoverLift.exists_eq p).choose

theorem IsCoverLift.coverForm_eq_sheetForm {p : curveRoots.Cover} {v : Fin 4 → ℂ}
    (hv : IsCoverLift p v) (l : Fin 3) : coverForm l v = sheetForm l p :=
  (IsCoverLift.exists_eq p).choose_spec.coverForm_eq hv l

variable (u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r) (κ : ℂ) (l : Fin 3)
  (w : ℂ × curveRoots.Cover → FormSpace) (q : ℂ × curveRoots.Cover)

/-- The real part of the quotient of `w` by the holomorphic form `l`, times `κ`. -/
def formRe : ℍ[ℝ] :=
  (κ * sheetForm l q.2).re • coordRe u (fun k => w q k.succ) q.2 -
    (κ * sheetForm l q.2).im • coordIm u (fun k => w q k.succ) q.2

/-- The imaginary part of the quotient. -/
def formIm : ℍ[ℝ] :=
  (κ * sheetForm l q.2).im • coordRe u (fun k => w q k.succ) q.2 +
    (κ * sheetForm l q.2).re • coordIm u (fun k => w q k.succ) q.2

theorem formRe_eq_sum : formRe u κ l w q =
    ∑ j, (κ * sheetForm l q.2 * coordCoeff u (fun k => w q k.succ) q.2 j).re • partUnit j := by
  simp only [formRe, coordRe, coordIm, Finset.smul_sum, ← Finset.sum_sub_distrib, smul_smul,
    ← sub_smul, Complex.mul_re (κ * _)]

theorem formIm_eq_sum : formIm u κ l w q =
    ∑ j, (κ * sheetForm l q.2 * coordCoeff u (fun k => w q k.succ) q.2 j).im • partUnit j := by
  simp only [formIm, coordRe, coordIm, Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul,
    ← add_smul, Complex.mul_im (κ * _)]
  exact Finset.sum_congr rfl fun j _ => by rw [add_comm]

end FurtherProofs.PropertyP
