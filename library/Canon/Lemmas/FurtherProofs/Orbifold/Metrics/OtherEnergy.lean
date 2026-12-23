/-
The energy of connections over an orbifold for another Riemannian metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.OtherEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Basic

/-!
# The energy for another metric

The charge of a connection over an orbifold of dimension four does not depend on the Riemannian
metric, up to the ratio of the volumes.  So the charge and the self-dual part of the curvature for
one metric bound the energy for any other metric which is not far from it, up to a factor.

## Main definition

* `FurtherProofs.Orbifold.MetricFrame.Stretch.distortion`: the distance of two metrics, which does
  not depend on factors.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.energyDensity_le_distortion_mul`: the energy.
-/

open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 4}

/-- The distance of the metric `G` from the given one at the point `x`.  It does not change if `G`
is multiplied by a factor. -/
def MetricFrame.Stretch.distortion (G : T.Stretch) (x : X) : ℝ :=
  (∑ i, ∑ j, (G.toFun x)⁻¹ i j ^ 2) ^ 2 * (G.toFun x).det

/-- **The energy for another metric.**  The charge and the self-dual part of the curvature for the
metric `G` bound the energy. -/
theorem QuaternionBundle.energyDensity_le_distortion_mul [I.Boundaryless] (F : QuaternionBundle T)
    (G : T.Stretch) {x : X} {A : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (hA : F.forms.IsSmoothAt A x) :
    F.energyDensity A x ≤ G.distortion x * ((G.toFun x).det⁻¹ *
      ∑ i, ‖(F.stretch G).selfDualCurvature (G.components A) i x‖ ^ 2 +
        2 * F.chargeDensity A x) := by
  have h := F.onCover.energyDensity_le_distortion_mul G.cover (x := lift x) (A := A ∘ proj) hA
  rw [InstantonKnot.MetricFrame.Stretch.distortion, show G.cover.toFun (lift x) = G.toFun x from
    congrArg G.toFun (proj_lift x)] at h
  exact h

end FurtherProofs.Orbifold
