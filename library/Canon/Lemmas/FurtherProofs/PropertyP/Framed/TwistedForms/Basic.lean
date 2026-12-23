/-
Definitions and first lemmas: symmetries of the deformation operator.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symbol

/-!
# Symmetries of the deformation operator: definitions and first lemmas

## Main definitions

* `FurtherProofs.PropertyP.mapForm T`: the linear map `T` applied to each coefficient.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- A linear map of the quaternions applied to each coefficient of a form. -/
def mapForm (T : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : FormSpace →L[ℝ] FormSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => WithLp.toLp 2 fun i => T (a i)
      map_add' := fun a b => by ext i : 1; simp
      map_smul' := fun c a => by ext i : 1; simp }

@[simp]
theorem mapForm_apply (T : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a : FormSpace) (i : Fin 4) :
    mapForm T a i = T (a i) := rfl

end FurtherProofs.PropertyP
