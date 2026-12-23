import Canon.Lemmas.Hyperbolic.VisualSphere.Basic
import Canon.Published3.Hyperbolic.LightCone
import Canon.Published3.Hyperbolic.LorentzAction

/-!
# The sphere at infinity in the hyperboloid model

The proofs on visual distances embed hyperbolic 3-space in Minkowski space and let its isometries
act by Lorentz transformations on the null vectors. The embedding, this action and the maps between
null vectors and the sphere at infinity are the official ones.

## Main results

* `toHyperboloid_eq`: the vector of a point.
* `lorentzMap_eq`: the Lorentz transformation of an isometry.
* `ofNullVector_eq`, `sphereNullVector_eq`: null vectors and points of the sphere at infinity.
-/

open Matrix Hyperboloid Published3.HyperboloidModel

namespace Published3.Links.VisualSphere

/-- The vector of a point of hyperbolic space is the official one. -/
theorem toHyperboloid_eq (p : Hyperbolic.UpperHalfSpace) :
    _root_.Hyperbolic.UpperHalfSpace.toHyperboloid p = (ofHalfSpace p).1 := by
  rw [_root_.Hyperbolic.UpperHalfSpace.toHyperboloid, add_comm 1]
  rfl

/-- The Lorentz product is the official Minkowski form. -/
theorem lorentz_eq (v w : Fin 4 → ℝ) :
    _root_.Hyperbolic.UpperHalfSpace.lorentz v w = minkowskiForm v w := by
  rw [_root_.Hyperbolic.UpperHalfSpace.lorentz_apply, minkowskiForm_four]
  ring

/-- **Isometries.** The Lorentz transformation of an isometry is given by its official matrix. -/
theorem lorentzMap_eq (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (v : Fin 4 → ℝ) : _root_.Hyperbolic.lorentzMap g v = (lorentzAction g).1.1 *ᵥ v := by
  refine _root_.Hyperbolic.lorentzMap_eq_of_forall (T := mulVecLin (lorentzAction g).1.1)
    (fun p => ?_) v
  rw [toHyperboloid_eq, toHyperboloid_eq, mulVecLin_apply, ← ofHalfSpace_isometryOfLorentz]
  exact congrArg (fun f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace =>
    (ofHalfSpace (f p)).1) (lorentzAction.symm_apply_apply g)

/-- **Null vectors.** The point of the sphere at infinity of a null vector with positive first
coordinate is the official one. -/
theorem ofNullVector_eq (u : lightCone 3) :
    _root_.Hyperbolic.ofNullVector u.1 ((lorentz_eq _ _).trans u.2.1) u.2.2 = spherePoint u := by
  refine Subtype.ext ?_
  ext i
  fin_cases i <;> rfl

/-- **Points at infinity.** The null vector over a point of the sphere at infinity is the official
one. -/
theorem sphereNullVector_eq (ξ : _root_.Hyperbolic.IdealSphere) :
    _root_.Hyperbolic.sphereNullVector ξ = (sphereVector ξ).1 := by
  funext i
  fin_cases i <;> rfl

end Published3.Links.VisualSphere
