import Canon.Lemmas.Khovanov.Basepoint.Equiv
import Canon.Lemmas.Khovanov.Torsion.MarkedClass

/-!
# Multiplication by `x` at a marked point

Two proofs on Khovanov homology use a version of their own of multiplication by `x` at an arc. Both
are the official endomorphism of the chains, over every commutative ring, for every diagram and
every arc.
-/

namespace Published2.Links.Khovanov

open Diagram KhovanovB

variable (R : Type*) [CommRing R] (D : PD) (a : D.Edge)

/-- Multiplication by `x` at an arc, composed of a restriction to the states with the label `1` at
the arc and the change of that label, is the official one. -/
theorem xAt_eq_basepointMap : xAt R D a = basepointMap R D a :=
  LinearMap.ext fun f ↦ funext fun y ↦ xAt_apply R a f y

/-- The matrix of multiplication by `x` at an arc acts on the chains of the cube of circles as the
official endomorphism acts on the chains of enhanced states, both being functions on the same
generators. -/
theorem vecMulLinear_markMatrix :
    (markMatrix R D a).vecMulLinear =
      (BasepointEquiv.chainsEquiv R D).conj (basepointMap R D a) :=
  LinearMap.ext fun f ↦ by
    rw [LinearEquiv.conj_apply_apply, BasepointEquiv.chainsEquiv_basepointMap,
      LinearEquiv.apply_symm_apply]

/-- The entry of the matrix of multiplication by `x` at two enhanced states is the coefficient of
the second one in the official endomorphism, applied to the first one. -/
theorem markMatrix_apply [DecidableEq (EnhancedState D)] (x y : EnhancedState D) :
    markMatrix R D a (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D y) =
      basepointMap R D a (Pi.single x 1) y := by
  classical
  have h := congrFun (basepointMap_equivSigma (R := R) a
    (Pi.single (EnhancedState.equivSigma D x) 1)) y
  rw [Matrix.single_one_vecMul] at h
  refine h.symm.trans (congrFun (congrArg (basepointMap R D a) (funext fun z ↦ ?_)) y)
  simp [Pi.single_apply]

end Published2.Links.Khovanov
