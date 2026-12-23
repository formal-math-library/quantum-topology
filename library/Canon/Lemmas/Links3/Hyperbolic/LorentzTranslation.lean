/-
The linear map of a horizontal translation of hyperbolic 3-space.
-/
import Canon.Lemmas.Hyperbolic.GlideReflection
import Canon.Published3.Hyperbolic.LorentzAction

/-!
# The linear map of a translation

## Main result

* `Published3.HyperboloidModel.lorentzAction_translation_one`: the Lorentz transformation of the
  translation `(z, t) ↦ (z + 1, t)`.
-/

open Complex Matrix Hyperboloid

namespace Published3.HyperboloidModel

/-- The Lorentz transformation of the translation `(z, t) ↦ (z + 1, t)`. -/
theorem lorentzAction_translation_one :
    (lorentzAction (Hyperbolic.translation 1)).1.1 =
      !![3 / 2, 1, 0, -(1 / 2); 1, 1, 0, -1; 0, 0, 1, 0; 1 / 2, 1, 0, 1 / 2] := by
  refine (eq_of_mulVec_eq fun p => ?_).symm
  have e : (lorentzAction (Hyperbolic.translation 1)).1.1 *ᵥ (ofHalfSpace p).1 =
      (ofHalfSpace (Hyperbolic.translation 1 p)).1 := by
    rw [← ofHalfSpace_isometryOfLorentz]
    exact congrArg (fun f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace =>
      (ofHalfSpace (f p)).1) (lorentzAction.symm_apply_apply _)
  have h : p.t ≠ 0 := p.t_pos.ne'
  rw [e]
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four, ofHalfSpace, normSq_apply] <;>
    field_simp <;> ring

end Published3.HyperboloidModel
