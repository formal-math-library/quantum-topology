import Canon.Khovanov.Lee
import Canon.Lemmas.Khovanov.Basepoint.Equiv
import Canon.Lemmas.Khovanov.ReducedSlide

/-!
# Lee's differential on the cube of circles

The proof that reduced Khovanov homology depends only on the component of the marked arc uses Lee's
differential over any commutative ring, on the generators of the cube of circles. Its coefficients
are the official ones, and over the rational numbers it is the official differential.
-/

namespace Published2.Links.Khovanov

open Diagram KhovanovB

variable (D : PD)

/-- The matrix of Lee's differential on the generators of the cube of circles is the official one on
enhanced states. -/
theorem planarLeeCube_apply (x y : EnhancedState D) :
    planarLeeCube D (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D y) =
      leeIncidence D x y := by
  have hm : leeMulCoeff = LeeCube.leeMul := by decide
  have hΔ : leeComulCoeff = LeeCube.leeComul := by decide
  rw [leeIncidence, cubeIncidence_eq_of_isPlanar D.isPlanar, hm, hΔ]
  rfl

/-- Over every commutative ring the differential of the proof is the linear map with the official
coefficients: the value at `y` of the differential of `f` is the sum over `x` of `f x` times the
official coefficient of `y` in the differential of `x`. -/
theorem leeEnd_apply (R : Type*) [CommRing R] (f : EnhancedState D → R) (y : EnhancedState D) :
    leeEnd R D (BasepointEquiv.chainsEquiv R D f) (EnhancedState.equivSigma D y) =
      ∑ x, f x * (leeIncidence D x y : R) := by
  simp only [leeEnd, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.map_apply]
  refine (Fintype.sum_equiv (EnhancedState.equivSigma D) _ _ fun x ↦ ?_).symm
  rw [planarLeeCube_apply]
  exact congrArg (fun z ↦ f z * (leeIncidence D x y : R))
    ((EnhancedState.equivSigma D).symm_apply_apply x).symm

/-- Over the rational numbers the differential of the proof is the official differential of Lee's
complex, the chains of both being the functions on the same generators. -/
theorem leeEnd_rat : leeEnd ℚ D = (BasepointEquiv.chainsEquiv ℚ D).conj (leeDifferential D) := by
  refine LinearMap.ext fun f ↦ funext fun z ↦ ?_
  obtain ⟨f, rfl⟩ := (BasepointEquiv.chainsEquiv ℚ D).surjective f
  obtain ⟨y, rfl⟩ := (EnhancedState.equivSigma D).surjective z
  rw [leeEnd_apply, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact congrArg (leeDifferential D f) ((EnhancedState.equivSigma D).symm_apply_apply y).symm

end Published2.Links.Khovanov
