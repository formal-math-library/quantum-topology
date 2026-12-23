/-
A linked ball as a copy of the standard ball.
-/
import Canon.Lemmas.FloerLinks.Ball.ParamDiffeo
import Canon.Lemmas.FoamCategories.Ball.ShellChart
import Canon.Lemmas.Manifold.OutwardTransfer

/-!
# Linked balls as standard balls

Every linked ball is diffeomorphic to the unit ball by an orientation-preserving map, and such a
map carries the unit sphere to the oriented boundary.

## Main results

* `FloerLinks.Ball.exists_preserves_diffeomorph`: the diffeomorphism.
* `FloerLinks.Ball.isBoundary_comp_retract`: its boundary is the image of the sphere.
-/

open Set Function Metric Module Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.Ball

open FoamCat

/-- Every linked ball is the standard ball, by an orientation-preserving diffeomorphism. -/
theorem exists_preserves_diffeomorph (X : BallLink) :
    ∃ P : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X.space,
      UnitBall.orientation.Preserves X.orientation P :=
  let ⟨_, hφ⟩ := X.exists_parametrization'
  ⟨paramDiffeo hφ, preserves_paramDiffeo hφ⟩

/-- An orientation-preserving diffeomorphism from the unit ball carries the unit sphere to the
oriented boundary. -/
theorem isBoundary_comp_retract {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {o : Manifold.Orientation (𝓡∂ 4) W} {P : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W}
    (hP : UnitBall.orientation.Preserves o P) :
    (sphereOrientation 3).IsBoundary
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        P (UnitBall.retract (p : EuclideanSpace ℝ (Fin 4)))) o := by
  let Ψ : W ≃ₘ^1⟮𝓡∂ 4, 𝓡∂ 4⟯ UnitBall.Pt :=
    ⟨P.symm.toEquiv, P.symm.contMDiff.of_le (by simp), P.contMDiff.of_le (by simp)⟩
  exact Manifold.Orientation.IsBoundary.of_diffeomorph UnitBall.isBoundary_retract_sphere rfl Ψ
    (hP.of_inverse P.apply_symm_apply (P.contMDiff.mdifferentiable (by simp))
      (P.symm.contMDiff.mdifferentiable (by simp)))

end FloerLinks.Ball

end
