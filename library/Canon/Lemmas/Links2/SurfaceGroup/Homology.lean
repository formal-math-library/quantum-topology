import Canon.Published2.SurfaceGroup.Homology
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The action on the first homology of a surface

* `Published2.SurfaceGroup.homologyMatrix_mulVec`: the matrix of an endomorphism sends the class of
  an element to the class of its image.
* `Published2.SurfaceGroup.homologyMatrix_comp`: the matrix of a composite.
-/

namespace Published2.SurfaceGroup

variable (R : Type*) [CommRing R] {g : ℕ}

theorem homologyClass_of (x : Fin g ⊕ Fin g) :
    homologyClass R g (PresentedGroup.of x) = Multiplicative.ofAdd (Pi.single x 1) :=
  PresentedGroup.toGroup.of _

/-- The matrix of `φ` sends the class of `x` to the class of `φ x`. -/
theorem homologyMatrix_mulVec (φ : SurfaceGroup g →* SurfaceGroup g) (x : SurfaceGroup g) :
    (homologyMatrix R φ).mulVec (homologyClass R g x).toAdd =
      (homologyClass R g (φ x)).toAdd := by
  have h : (AddMonoidHom.toMultiplicative (homologyMatrix R φ).mulVecLin.toAddMonoidHom).comp
      (homologyClass R g) = (homologyClass R g).comp φ := by
    refine PresentedGroup.ext fun y => ?_
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, homologyClass_of]
    exact congrArg Multiplicative.ofAdd (Matrix.mulVec_single_one _ y)
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h x)

/-- The matrix of a composite is the product of the matrices. -/
theorem homologyMatrix_comp (φ ψ : SurfaceGroup g →* SurfaceGroup g) :
    homologyMatrix R (φ.comp ψ) = homologyMatrix R φ * homologyMatrix R ψ :=
  Matrix.ext fun x y => (congrFun (homologyMatrix_mulVec R φ (ψ (PresentedGroup.of y))) x).symm

/-- The matrix of the identity. -/
theorem homologyMatrix_id : homologyMatrix R (MonoidHom.id (SurfaceGroup g)) = 1 := by
  ext x y
  change (homologyClass R g (PresentedGroup.of y)).toAdd x = _
  rw [homologyClass_of, toAdd_ofAdd, Matrix.one_apply, Pi.single_apply]

end Published2.SurfaceGroup
