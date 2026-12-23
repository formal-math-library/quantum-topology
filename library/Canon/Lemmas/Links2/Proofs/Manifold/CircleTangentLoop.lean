/-
The loop of unit tangent vectors of the circle is its tangent framing.
-/
import Canon.Lemmas.Manifold.CircleSpinCount
import Canon.Lemmas.Manifold.CircleTangentLoop
import Canon.Published2.CircleFraming

/-!
# The tangent framing of the circle

The proofs parametrise the positive unit tangent vectors of the circle by the complex numbers of
absolute value one. On the points of the unit circle of the plane they are the official tangent
framing.

## Main result

* `Published2.Links.Manifold.circleTangentLoop_comp_circleOfPoint`
-/

open _root_.Manifold Module
open scoped Manifold

namespace Published2.Links.Manifold

/-- The loop of the proofs, read on the unit circle of the plane, is the official framing. -/
theorem circleTangentLoop_comp_circleOfPoint :
    circleTangentLoop.comp circleOfPoint = circleFraming := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (1 + 1))
  refine ContinuousMap.ext fun x => ?_
  obtain ⟨z, rfl⟩ : ∃ z, circlePoint z = x := ⟨_, circlePoint_circleOfPoint x⟩
  obtain ⟨v, h0, h1⟩ := CircleRotation.exists_velocity_eq 1 (circlePoint z)
  rw [ContinuousMap.comp_apply, circleOfPoint_circlePoint]
  refine Subtype.ext (Prod.ext rfl (funext fun i => Eq.trans ?_ h0.symm))
  refine congrArg (Bundle.TotalSpace.mk _) (injective_mvfderiv_subtypeVal_sphere (n := 1) _ ?_)
  rw [mvfderiv_coe_circleVelocity, h1, one_smul]
  rfl

end Published2.Links.Manifold
