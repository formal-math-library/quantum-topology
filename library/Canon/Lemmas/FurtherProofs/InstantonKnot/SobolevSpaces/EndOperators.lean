/-
The operators that orient connections have framings on the weighted Sobolev spaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PerturbationTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.SlidingOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ConstantTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Framings

/-!
# The operators of connections on weighted Sobolev spaces

The operator of a connection is the linearised equation of its constant path late and complex linear
early.  On the weighted Sobolev spaces it is Fredholm for all small weights, whatever the
connection: it need not be critical, and its Hessian may have a kernel, as for the trivial
connection.  So the operator has framings, and they are those of smooth sections.

## Main results

* `FurtherProofs.InstantonKnot.Official.exists_isSlidingFamily_const`: constant paths of
  connections.
* `FurtherProofs.InstantonKnot.Official.isFraming_endOperator_iff`: framings of smooth sections.
* `FurtherProofs.InstantonKnot.Official.exists_isFraming_endOperator`: the framing.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module InstantonWeb GaugeAnalysis
open FarTopology.Excision.ParallelFrame (spinCLM)
open InstantonFloer.Admissible hiding switchTime
open SingularInstanton (Border)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Constant

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {S : SliceTerm F}

/-- The term of a perturbation has order zero. -/
private theorem isBoundedTerm_of_isDirac {Z : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hZ : F.IsConnection Z) {h1 : F.forms.IsSmooth Z} {b c}
    (hT : F.imaginaryPairs.readings.IsDirac (finBasis ℝ E) (-F.hessian h1) b c) :
    IsBoundedTerm hT.solvableOperator (S.hessianTerm hZ) := by
  obtain ⟨_, _, h₀⟩ := QuaternionBundle.exists_isDirac_hessian hZ.1
  exact (SliceTerm.isBoundedTerm_hessianTerm hZ hZ).of_isDirac h₀ hT

end Constant

namespace Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {g : BifoldMetric A} {P : BifoldBundle A} [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
  [T2Space M] (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) (ξ : UnitField g) {w : Set M}
  (π : InstantonWeb.Perturbation A univ w) (L : SpinLift P (univ \ (∅ ∪ w))) {α : FrameOneForm A}
  (hα : P.IsConnection α)

/-- The manifold carries the Borel sets. -/
private local instance : MeasurableSpace M := borel M

/-- The manifold carries the Borel sets. -/
private local instance : BorelSpace M := ⟨rfl⟩

/-- The operators of a constant path on paths of smooth pairs. -/
theorem isPathOperator_const {S : SliceTerm (quaternionBundle (I := I) g ho hA hα)}
    (hS : IsTermOf g ho hA π L hα S) {Z : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hZ : (quaternionBundle (I := I) g ho hA hα).IsConnection Z)
    {h1 : (quaternionBundle (I := I) g ho hA hα).forms.IsSmooth Z}
    (e : toForm (I := I) g ho hA (α - α) = Z) {b c}
    (hT : (quaternionBundle (I := I) g ho hA hα).imaginaryPairs.readings.IsDirac
      (finBasis ℝ (EuclideanSpace ℝ (Fin 3)))
      (-(quaternionBundle (I := I) g ho hA hα).hessian h1) b c) (s : ℝ → ℝ) :
    IsPathOperator (-(quaternionBundle (I := I) g ho hA hα).hessian h1)
      (fun t => switchedTerm (-(quaternionBundle (I := I) g ho hA hα).hessian h1)
        (S.hessianTerm hZ) (fieldEnd ho hA ξ hα) (s t))
      (sectionPath g ho hA hα) (pathOperator ξ π L (fun _ => α) s) := by
  subst e
  refine isPathOperator_pathOperator ho hA ξ hα π hS (fun _ => hα) (fun t v x => ?_) hT s
  rw [sub_neg_eq_add, add_comm]
  rfl

/-- **The operators of a constant path** slide, and their terms depend on the first time alone. -/
theorem exists_isSlidingFamily_const : ∃ K, IsSlidingFamily (I := I) g ho hA hα K
    (switchedOperator ξ π L fun _ => α) ∧ ∀ p q q', K (p, q) = K (p, q') := by
  have hS := exists_isTermOf (I := I) g ho hA π L hα
  have h₀ := QuaternionBundle.exists_isDirac_hessian
    (quaternionBundle (I := I) g ho hA hα).isConnection_zero.1
  have hT := isDirac_neg h₀.choose_spec.choose_spec
  have h := exists_isSlidingTerm_const (isBoundedTerm_of_isDirac (S := hS.choose)
    (quaternionBundle (I := I) g ho hA hα).isConnection_zero hT)
    (SliceTerm.isSymmetric_hessianTerm _) (isBoundedTerm_fieldEnd ho hA ξ hα hT)
    (inner_fieldEnd ho hA ξ hα) (isBoundedTerm_neg_hessian ho hA ξ hα hT)
  refine ⟨h.choose, ⟨hT.solvableOperator, _, _, h.choose_spec.1, h.choose_spec.2.1,
    fun _ _ => isPathOperator_const ho hA ξ π L hα hS.choose_spec
      (quaternionBundle (I := I) g ho hA hα).isConnection_zero ?_ hT _⟩, h.choose_spec.2.2⟩
  rw [sub_self]
  exact funext fun p => PiLp.ext fun j => (toForm_apply ho hA _ p j).trans
    (Finset.sum_eq_zero fun μ _ => (congrArg _ (map_zero spinCLM)).trans (smul_zero _))

/-- **The operators of a constant path** slide. -/
theorem exists_isSlidingFamily : ∃ K, IsSlidingFamily (I := I) g ho hA hα K
    (switchedOperator ξ π L fun _ => α) :=
  (exists_isSlidingFamily_const ho hA ξ π L hα).imp fun _ h => h.1

variable [Nonempty M] {π L} {b : Border (FramePairPath A) (FramePairPath A)}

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

end Official

end FurtherProofs.InstantonKnot
