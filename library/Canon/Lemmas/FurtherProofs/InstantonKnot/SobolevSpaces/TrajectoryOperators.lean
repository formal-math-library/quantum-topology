/-
The operators along a trajectory on the weighted Sobolev spaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PerturbationTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.SlidingOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Trajectory
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.TrajectoryBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Framings

/-!
# Operators along a trajectory

The official sign of a trajectory is that of a transport along operators which run through the
trajectory and are switched to complex linear ones.  Their terms depend on two times, which may be
infinite.  So on the weighted Sobolev spaces they have framings, and where they are complex linear
they have complex framings.

## Main results

* `FurtherProofs.InstantonKnot.Official.exists_isSlidingFamily_of_isTrajectory`,
  `FurtherProofs.InstantonKnot.Official.exists_isSlidingFamily_of_isFlowLine`: the operators along
  a trajectory.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module UniformSpace InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible hiding switchTime

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {g : BifoldMetric A} {P : BifoldBundle A} [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
  [T2Space M] (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) (ξ : UnitField g)
  {w : Set M} {π : InstantonWeb.Perturbation A univ w} {L : SpinLift P (univ \ (∅ ∪ w))}

/-- The manifold carries the Borel sets. -/
private local instance : MeasurableSpace M := borel M

/-- The manifold carries the Borel sets. -/
private local instance : BorelSpace M := ⟨rfl⟩

/-- **The operators along a trajectory** slide, and where they are switched they commute with the
complex structure. -/
theorem exists_isSlidingFamily_of_isTrajectory {B : FrameOneForm A} (hB : P.IsConnection B)
    {S : SliceTerm (quaternionBundle (I := I) g ho hA hB)} (hS : IsTermOf g ho hA π L hB S)
    {X Y : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a : ℝ → M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : S.IsTrajectory X Y a) {C : EReal → FrameOneForm A} (hC : ∀ q, P.IsConnection (C q))
    (he : ∀ q, toForm (I := I) g ho hA (C q - B) = withEnds X Y a q) :
    (∃ K, IsSlidingFamily (I := I) g ho hA hB K (switchedOperator ξ π L C)) ∧
      ∀ u ∈ weightedSections P, switchedOperator ξ π L C ⊥ 0 (fun t => ξ.pairI (u t)) =
        fun t => ξ.pairI (switchedOperator ξ π L C ⊥ 0 u t) := by
  obtain ⟨_, _, h₀⟩ := QuaternionBundle.exists_isDirac_hessian
    (quaternionBundle (I := I) g ho hA hB).isConnection_zero.1
  have hT := isDirac_neg h₀
  obtain ⟨K, hK, hK'⟩ := exists_isSlidingTerm ho hA ξ hB hT h
  have hD := isPathOperator_switchedOperator ho hA ξ hB hT h hS hC he
  refine ⟨⟨K, hT.solvableOperator, _, _, hK, hK', hD⟩, fun u hu => ?_⟩
  refine h.apply_comm hT hK (isPathSpace_weightedSections g ho hA hB hT) hD
    (isBoundedTerm_fieldEnd ho hA ξ hB hT) (fieldEnd_fieldEnd ho hA ξ hB)
    (τ := fun u t => ξ.pairI (u t)) (fun u v huv => ?_) ⟨u, hu⟩
  have e (t : ℝ) (v : weightedSubmodule (P := P)) :
      ((pairEquiv g ho hA hB).symm (sectionPath g ho hA hB v t)).1 = v.1 t :=
    congrArg Subtype.val ((pairEquiv g ho hA hB).symm_apply_apply _)
  refine funext fun t => (congrArg ξ.pairI (e t u).symm).trans ?_
  rw [← symm_fieldEnd, ← e, huv]

/-- **The operators along an official trajectory** slide, and where they are switched they commute
with the complex structure. -/
theorem exists_isSlidingFamily_of_isFlowLine {α β : FrameOneForm A} {B : ℝ → FrameOneForm A}
    (hα : P.IsConnection α) (hβ : P.IsConnection β) (h : IsFlowLine g π L α β B) :
    (∃ K, IsSlidingFamily (I := I) g ho hA hα K (switchedOperator ξ π L (closedPath α β B))) ∧
      ∀ u ∈ weightedSections P, switchedOperator ξ π L (closedPath α β B) ⊥ 0
          (fun t => ξ.pairI (u t)) =
        fun t => ξ.pairI (switchedOperator ξ π L (closedPath α β B) ⊥ 0 u t) := by
  obtain ⟨S, hS⟩ := exists_isTermOf (I := I) g ho hA π L hα
  refine exists_isSlidingFamily_of_isTrajectory ho hA ξ hα hS
    (isTrajectory_of_isFlowLine g ho hA hα hS hα hβ h) (fun q => ?_) fun q => ?_
  · induction q with
    | bot => exact hα
    | coe t => exact h.1 t
    | top => exact hβ
  · induction q <;> rfl

end FurtherProofs.InstantonKnot.Official
