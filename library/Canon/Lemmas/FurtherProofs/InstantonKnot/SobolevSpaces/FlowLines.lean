/-
The operators along a trajectory of a critical connection slide.
-/

import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PerturbationTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.SlidingOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Trajectory
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Framings

/-!
# Operators along a trajectory

The operators which define the sign of a trajectory run along the trajectory and are switched to
complex linear ones at another time.  They form a sliding family, whose limits are the linearised
and the complex linear operator of the trajectory and the operators which orient its ends.

## Main definition

* `FurtherProofs.InstantonKnot.Official.withLimits`: a path of connections with its limits.

## Main result

* `FurtherProofs.InstantonKnot.Official.exists_isSlidingFamily_of_isFlowLine`: the family.
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible hiding switchTime

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.Official

section Limits

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}

/-- A path of connections with its limits. -/
def withLimits (α β : FrameOneForm A) (B : ℝ → FrameOneForm A) : EReal → FrameOneForm A :=
  EReal.rec (motive := fun _ => FrameOneForm A) α B β

end Limits

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {g : BifoldMetric A} {P : BifoldBundle A} [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
  [T2Space M] (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) (ξ : UnitField g) {w : Set M}
  {π : InstantonWeb.Perturbation A univ w} {L : SpinLift P (univ \ (∅ ∪ w))}
  {α β : FrameOneForm A} {B : ℝ → FrameOneForm A} (hα : P.IsConnection α) (hβ : P.IsConnection β)
  (hB : IsFlowLine g π L α β B)

/-- The manifold carries the Borel sets. -/
private local instance : MeasurableSpace M := borel M

/-- The manifold carries the Borel sets. -/
private local instance : BorelSpace M := ⟨rfl⟩

include hβ hB

/-- **The operators along a trajectory** slide. -/
theorem exists_isSlidingFamily_of_isFlowLine : ∃ K, IsSlidingFamily (I := I) g ho hA hα K
    (switchedOperator ξ π L (withLimits α β B)) := by
  obtain ⟨S, hS⟩ := exists_isTermOf (I := I) g ho hA π L hα
  obtain ⟨b, c, h₀⟩ := QuaternionBundle.exists_isDirac_hessian
    (quaternionBundle (I := I) g ho hA hα).isConnection_zero.1
  have hT := isDirac_neg h₀
  have h := isTrajectory_of_isFlowLine g ho hA hα hS hα hβ hB
  obtain ⟨K, hK, hK'⟩ := exists_isSlidingTerm ho hA ξ hα hT h
  exact ⟨K, hT.solvableOperator, _, _, hK, hK', isPathOperator_switchedOperator ho hA ξ hα hT h hS
    (fun q => by
      induction q
      exacts [hα, hB.1 _, hβ]) fun q => by induction q <;> rfl⟩

end FurtherProofs.InstantonKnot.Official
