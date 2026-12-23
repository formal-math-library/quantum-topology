/-
The operators that orient connections over a bifold have framings on the weighted Sobolev spaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ConstantTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SwitchFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PerturbationTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlidingHessians
import Canon.Lemmas.FurtherProofs.Orbifold.SobolevSpaces.Framings
import Canon.Lemmas.FurtherProofs.Orbifold.SobolevSpaces.PathOperator

/-!
# The operators of connections over a bifold on weighted Sobolev spaces

The operator of a connection over a closed bifold is the linearised equation of its constant path
late and complex linear early.  On the weighted Sobolev spaces it is Fredholm for all small weights,
whatever the connection: it need not be critical, and its Hessian may have a kernel.  So the
operator has framings, and they are those of smooth sections.

## Main results

* `FurtherProofs.Orbifold.Official.exists_isSlidingFamily_const`: constant paths of connections.
* `FurtherProofs.Orbifold.Official.isFraming_endOperator_iff`: framings of smooth sections.
* `FurtherProofs.Orbifold.Official.exists_isFraming_endOperator`: the framing.
-/

open scoped Manifold ContDiff
open Set Manifold Module InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible (FramePairPath IsFraming IsTestBorder UnitField endOperator testForms
  weightedSections)
open FurtherProofs.InstantonKnot (exists_isSlidingTerm_const isDirac_neg)
open FurtherProofs.InstantonKnot.Official (switchedOperator switchedOperator_zero_zero)
open SingularInstanton (Border)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Coord 3) H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {g : BifoldMetric A} {P : BifoldBundle A} [IsManifold I ∞ M] [BoundarylessManifold I M]
  [CompactSpace M] [T2Space M] (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
  (ξ : UnitField g) {w : Set M} (π : InstantonWeb.Perturbation A univ w)
  (L : SpinLift P (univ \ (S ∪ w))) {α : FrameOneForm A} (hα : P.IsConnection α)

/-- **The operators of a constant path** slide, and their terms depend on the first time alone. -/
theorem exists_isSlidingFamily_const : ∃ K, IsSlidingFamily g ho hA hα K
    (switchedOperator ξ π L fun _ => α) ∧ ∀ p q q', K (p, q) = K (p, q') := by
  borelize M
  obtain ⟨F, -, hF⟩ := exists_isSmoothTerm g ho hA π L hα
  obtain ⟨_, _, h₀⟩ := (quaternionBundle g ho hA hα).exists_isDirac_hessian
    (quaternionBundle g ho hA hα).isConnection_zero.1
  have hT := isDirac_neg h₀
  have hZ := isConnection_toForm g ho hA hα (isOneForm_sub hα hα)
  obtain ⟨K, h1, h2, h3⟩ := exists_isSlidingTerm_const (F.isBoundedTerm_hessian_sub hT hZ)
    ((F.isSymmetric_hessian _).sub (QuaternionBundle.isSymmetric_hessian _))
    (isBoundedTerm_fieldEnd ho hA ξ hα hT) (inner_fieldEnd ho hA ξ hα)
    (isBoundedTerm_neg_hessian ho hA ξ hα hT)
  exact ⟨K, ⟨hT.solvableOperator, _, _, h1, h2, fun _ _ => isPathOperator_pathOperator ho hA ξ hα hF
    (fun _ => hα) (fun _ => by rw [sub_neg_eq_add, sub_add_cancel]) _⟩, h3⟩

/-- **The operators of a constant path** slide. -/
theorem exists_isSlidingFamily : ∃ K, IsSlidingFamily g ho hA hα K
    (switchedOperator ξ π L fun _ => α) :=
  (exists_isSlidingFamily_const ho hA ξ π L hα).imp fun _ h => h.1

variable {π L} {b : Border (FramePairPath A) (FramePairPath A)}

include ho hA hα

/-- **Framings of the operator of a connection** are its framings on smooth sections. -/
theorem isFraming_endOperator_iff : IsFraming P (endOperator ξ π L α) b ↔ IsTestBorder P b ∧
    b.IsFraming (endOperator ξ π L α) (weightedSections P) (weightedSections P) (testForms A) := by
  rw [← switchedOperator_zero_zero]
  exact (exists_isSlidingFamily ho hA ξ π L hα).choose_spec.isFraming_iff 0 0

/-- **The operator of a connection has a framing.** -/
theorem exists_isFraming_endOperator : ∃ b, IsFraming P (endOperator ξ π L α) b := by
  rw [← switchedOperator_zero_zero]
  exact (exists_isSlidingFamily ho hA ξ π L hα).choose_spec.exists_isFraming 0 0

end FurtherProofs.Orbifold.Official
