/-
The action of complex matrices on Hermitian forms, in the proofs and officially.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.StraightVolume
import Canon.Published2.LorentzModel.Hyperboloid

/-!
# The action on Hermitian forms

`Canon.UpperHalfSpace3.congrLinear g` is a linear map of `ℝ⁴`, whose vectors are the coordinates
`(a, c, Re b, Im b)` of the Hermitian matrix with rows `a, b` and `conj b, c`.  The official
`LorentzModel.hermitianAction g` is the map `H ↦ g H gᴴ` of the Hermitian matrices themselves.

## Main result

* `Published2.Links.HermitianAction.formEquiv_congrLinear`: for every complex matrix `g` the first
  map is the second in these coordinates.
-/

noncomputable section

open Canon.UpperHalfSpace3 Published2.LorentzModel

namespace Published2.Links.HermitianAction

/-- The Hermitian matrix with given coordinates, as an isomorphism of real vector spaces. -/
def formEquiv : (Fin 4 → ℝ) ≃ₗ[ℝ] selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) where
  toFun x := ⟨coordForm x, isHermitian_coordForm x⟩
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coordForm, Complex.ext_iff]
    ring
  map_smul' c x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coordForm, Complex.ext_iff]
  invFun H := formCoords H.1
  left_inv := formCoords_coordForm
  right_inv H := Subtype.ext (coordForm_formCoords H.2)

/-- **The action on Hermitian forms.**  For every complex matrix `g` of size two and all coordinates
`x`, the form with the coordinates `congrLinear g x` is the image of the form with the coordinates
`x` under the official action of `g`. -/
theorem formEquiv_congrLinear (g : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 4 → ℝ) :
    formEquiv (congrLinear g x) = hermitianAction g (formEquiv x) :=
  formEquiv.apply_symm_apply (hermitianAction g (formEquiv x))

end Published2.Links.HermitianAction

end
