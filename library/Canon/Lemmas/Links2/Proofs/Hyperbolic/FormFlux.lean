/-
The flux of a one-form with values in the traceless matrices and the boundary term of the
Weitzenböck formula.
-/
import Canon.Lemmas.Links2.Proofs.Hyperbolic.FlatFormNorm
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Covariance
import Canon.Published2.WeitzenboeckFlux

/-!
# The flux of a one-form with values in the traceless matrices

The proof of infinitesimal rigidity takes the flux of a one-form at a point of hyperbolic 3-space in
the triangular frame.  When the form is moved to the point `(0, 1)` by the isometry that belongs to
this frame, its flux is that of the Weitzenböck formula, up to the factor `-2`.

## Main results

* `Published2.Links.FlatForm.flux_atBase`: the two fluxes agree up to the factor `-2`.
-/

noncomputable section

open Hyperbolic Hyperbolic.UpperHalfSpace SpineCalculus.InfinitesimalRigidity Matrix
open scoped MatrixGroups Matrix.Norms.Frobenius

namespace Published2.Links.FlatForm

/-- A one-form at the point `x`, with values in the traceless matrices, moved to the point `(0, 1)`:
the isometry `(w, s) ↦ (t w + z, t s)` carries this point to `x = (z, t)`. -/
def atBase (A : ℂ × ℝ →L[ℝ] Fin 3 → ℂ) (x : UpperHalfSpace) :
    ℂ × ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  conjugation (toPointMatrix x)⁻¹ ∘L toMatrix ∘L A ∘L (x.t • .id ℝ (ℂ × ℝ))

/-- The form moved to the point `(0, 1)` is the form in the triangular frame. -/
theorem atBase_apply (A : ℂ × ℝ →L[ℝ] Fin 3 → ℂ) (x : UpperHalfSpace) (v : ℂ × ℝ) :
    atBase A x v = toMatrix (frameForm (coords x) A v) := by
  rw [frameForm, frameAd_coords, toMatrix_adVec]
  rfl

/-- The inner product of two triples is that of their matrices. -/
theorem trace_toMatrix (v w : Fin 3 → ℂ) :
    (toMatrix v * (toMatrix w)ᴴ).trace.re = frobInner v w := by
  rw [toMatrix_apply, toMatrix_apply, frobInner, trace_fin_two, mul_apply, mul_apply]
  simp [Fin.sum_univ_two]
  ring

/-- The action of an infinitesimal translation on a triple is that on its matrix. -/
theorem lie_toMatrix (v : ℂ × ℝ) (w : Fin 3 → ℂ) :
    ⁅WeitzenboeckFlux.infinitesimalTranslation v, toMatrix w⁆ = toMatrix (symAct v w) := by
  rw [toMatrix_apply, toMatrix_apply, WeitzenboeckFlux.infinitesimalTranslation, Ring.lie_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symAct, bracket] <;> ring

/-- The flux of a one-form `A` at the point `x` in the triangular frame is, up to the factor `-2`,
the flux of the Weitzenböck formula of the form moved to the point `(0, 1)`. -/
theorem flux_atBase (A : ℂ × ℝ →L[ℝ] Fin 3 → ℂ) (x : UpperHalfSpace) (v : ℂ × ℝ) :
    WeitzenboeckFlux.flux (atBase A x) v = -2 * formFlux (coords x) A v := by
  change ∑ i, (atBase A x (tangentBasis i) * ⁅WeitzenboeckFlux.infinitesimalTranslation v,
    atBase A x (tangentBasis i)⁆ᴴ).trace.re - 2 * ∑ i, (atBase A x v *
      ⁅WeitzenboeckFlux.infinitesimalTranslation (tangentBasis i),
        atBase A x (tangentBasis i)⁆ᴴ).trace.re = _
  simp only [atBase_apply, lie_toMatrix, trace_toMatrix, formFlux, fluxForm, symTrace, frameTriple,
    Fin.sum_univ_three, frobInner_add_right, frobInner_comm (symAct _ _)]
  ring

end Published2.Links.FlatForm

end
