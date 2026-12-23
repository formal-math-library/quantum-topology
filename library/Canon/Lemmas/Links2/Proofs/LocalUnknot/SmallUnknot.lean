/-
The small unknot through a basepoint is an unknot in a ball.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SmallUnknot
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Published2.LocalUnknot

/-!
# The small unknot through a basepoint is an unknot in a ball

Two parts of the library draw an unknot in a ball of a three-manifold: one as the unit circle of the plane
`z = 0`, the other as a vertical circle of diameter one through the centre of the ball.  An affine
change of the parametrisation of the ball, which preserves the orientation, carries one to the
other.

## Main results

* `Published2.Links.LocalUnknot.smallUnknot_eq`: the vertical circle of the ball `ψ` is the round
  circle of the ball `ψ ∘ circleMap`.
* `Published2.Links.LocalUnknot.unknotInBall_eq`: the round circle of the ball `φ` is the vertical
  circle of the ball `φ ∘ circleMap.symm`.
* `Published2.Links.LocalUnknot.preserves_circleMap`: `circleMap` preserves the orientation.
-/

noncomputable section

open Function
open scoped Manifold ContDiff

namespace Published2.Links.LocalUnknot

/-- The linear map `(x, y, z) ↦ (-x, z, y) / 2`. -/
def circleTurn : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => !₂[-v 0 / 2, v 2 / 2, v 1 / 2]
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v => by ext i; fin_cases i <;> simp <;> ring
      invFun := fun v => !₂[-(2 * v 0), 2 * v 2, 2 * v 1]
      left_inv := fun v => by ext i; fin_cases i <;> simp <;> ring
      right_inv := fun v => by ext i; fin_cases i <;> simp }

/-- The affine map `(x, y, z) ↦ (1 - x, z, y) / 2`, which carries the unit circle of the plane
`z = 0` to the vertical circle of diameter one through the origin and `(1, 0, 0)`. -/
def circleMap : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) where
  toEquiv := circleTurn.toEquiv.trans (Equiv.addLeft !₂[1 / 2, 0, 0])
  contMDiff_toFun := (contDiff_const.add circleTurn.contDiff).contMDiff
  contMDiff_invFun := (circleTurn.symm.contDiff.comp (contDiff_const.add contDiff_id)).contMDiff

theorem circleMap_unknotCurve (t : ℝ) :
    circleMap (Knot.unknotCurve t) = FloerAnalysis.unknotCurve t := by
  ext i
  show (!₂[1 / 2, 0, 0] : EuclideanSpace ℝ (Fin 3)) i + circleTurn (Knot.unknotCurve t) i = _
  fin_cases i <;> simp [circleTurn, Knot.unknotCurve, FloerAnalysis.unknotCurve]
  ring

/-- The affine map preserves the orientation. -/
theorem preserves_circleMap :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) circleMap := by
  have h : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      circleTurn := by
    refine Manifold.Orientation.euclidean_preserves_of_det_pos _ ?_
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, circleTurn]
    norm_num
  exact (Manifold.Orientation.euclidean_preserves_add_left !₂[1 / 2, 0, 0]).comp h
    (differentiable_id.const_add _).mdifferentiable circleTurn.differentiable.mdifferentiable

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- **The small unknot through the centre of a ball is the unknot in a ball**, the same ball with
its parametrisation changed by an affine map. -/
theorem smallUnknot_eq {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ) (hi : Injective ψ) :
    FloerAnalysis.smallUnknot ψ hψ hi = LocalUnknot.unknotInBall (ψ ∘ circleMap)
      (fun x => (circleMap.isLocalDiffeomorph x).comp (hg := hψ _))
      (hi.comp circleMap.injective) := by
  ext _ t
  exact congrArg ψ (circleMap_unknotCurve t).symm

/-- **The unknot in a ball is the small unknot through the centre of a ball**, the same ball with
its parametrisation changed by an affine map. -/
theorem unknotInBall_eq {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) (hi : Injective φ) :
    LocalUnknot.unknotInBall φ hφ hi = FloerAnalysis.smallUnknot (φ ∘ circleMap.symm)
      (fun x => (circleMap.symm.isLocalDiffeomorph x).comp (hg := hφ _))
      (hi.comp circleMap.symm.injective) := by
  ext _ t
  exact congrArg φ ((congrArg circleMap.symm (circleMap_unknotCurve t)).symm.trans
    (circleMap.symm_apply_apply _)).symm

end Published2.Links.LocalUnknot
