/-
Solutions of the linearised equation along a trajectory are sections of the official operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.OfficialSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.RegularSlice
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.SlidingOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.TrajectoryPieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.Operator

/-!
# Solutions along a trajectory

The solutions of the linearised equation along a trajectory decay exponentially.  So they are paths
of pairs which the operators of the official signs take to zero.

## Main results

* `FurtherProofs.InstantonKnot.Official.exists_weightedSection`,
  `FurtherProofs.InstantonKnot.FloerSlice.exists_weightedSection`: the path of a solution.
-/

open scoped Manifold ContDiff Topology Quaternion NNReal
open Set Filter Manifold MeasureTheory UniformSpace InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible (UnitField pathOperator pathOperator_eq_restrictPair)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

namespace Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [I.Boundaryless] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A}
  (hB : P.IsConnection B)

/-- Forms over the cylinder as paths of smooth pairs. -/
private theorem sectionPath_apply {u : weightedSubmodule P} {v : ℝ × M → ImaginaryForm 4}
    (hu : u.1 = pairPath (I := I) g ho hA P fun p => InstantonKnot.toForm (v p)) (t : ℝ) (x : M) :
    sectionPath g ho hA hB u t x = imaginaryPair (v (t, x)) := by
  have h : sectionPath g ho hA hB u t x = toPair (I := I) g ho hA (u.1 t) x := rfl
  rw [h, hu]
  exact Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (congrFun (toSection_ofSection g ho hA P
    (f := fun x => InstantonKnot.toForm (v (t, x)) 0) fun _ => re_toForm _ _) x)
      (congrFun (toForm_ofForm g ho hA P (a := timeSlice (fun p => InstantonKnot.toForm (v p)) t)
        fun _ _ => re_toForm _ _) x)))

variable [MeasurableSpace M] [BorelSpace M]

/-- The path of a form over the cylinder as a square integrable function. -/
private theorem sliceEquiv_toPairJets
    {J : (quaternionBundle (I := I) g ho hA hB).cylinder.imaginaryForms.jets}
    {v : ℝ × M → ImaginaryForm 4}
    (hv : (quaternionBundle (I := I) g ho hA hB).cylinder.imaginaryForms.IsJet J.1 v)
    {u : weightedSubmodule P}
    (hu : u.1 = pairPath (I := I) g ho hA P fun p => InstantonKnot.toForm (v p)) :
    (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.sliceEquiv
      ((quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder.jetValue
        ((quaternionBundle (I := I) g ho hA hB).toPairJets J)) =ᵐ[volume] fun t =>
          (sectionPath g ho hA hB u t :
            Completion (SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs)) :=
  have h := QuaternionBundle.isJet_toPairJets hv
  (h.isSmooth.coeFn_sliceEquiv h.fst_ae_eq).trans (.of_forall fun t => congrArg _
    (DFunLike.ext _ _ fun x => (sectionPath_apply g ho hA hB hu t x).symm))

/-- **Solutions of the linearised equation along a trajectory** are sections of the official
operators. -/
theorem exists_weightedSection [SecondCountableTopology M] {w : Set M}
    {π : InstantonWeb.Perturbation A univ w} {L : SpinLift P (univ \ (∅ ∪ w))}
    {S : SliceTerm (quaternionBundle (I := I) g ho hA hB)} (hS : IsTermOf g ho hA π L hB S)
    (hS' : S.IsRegular) {X Y : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {a : ℝ → M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : S.IsTrajectory X Y a) (ξ : UnitField g)
    {C : ℝ≥0} (hC : (quaternionBundle (I := I) g ho hA hB).cylinder.imaginaryForms.IsEmbedded C)
    {J : (quaternionBundle (I := I) g ho hA hB).cylinder.imaginaryForms.jets}
    {v : ℝ × M → ImaginaryForm 4}
    (hv : (quaternionBundle (I := I) g ho hA hB).cylinder.imaginaryForms.IsJet J.1 v)
    (hA' : (quaternionBundle (I := I) g ho hA hB).cylinder.IsConnection (pathForm a))
    (hb : ∃ K, ∀ p, ‖pathForm a p‖ ≤ K) (hJ : S.line.sliceDeriv hA' hb hC 0 J = 0) :
    ∃ u : weightedSubmodule P,
      u.1 = pairPath (I := I) g ho hA P (fun p => InstantonKnot.toForm (v p)) ∧
      pathOperator ξ π L (fun t => B + ofForm (I := I) g ho hA P (a t)) (fun _ => 0) u = 0 ∧
      (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.sliceEquiv
        ((quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder.jetValue
          ((quaternionBundle (I := I) g ho hA hB).toPairJets J)) =ᵐ[volume] fun t =>
            (sectionPath g ho hA hB u t : Completion
              (SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs)) := by
  have h1 := exists_eq_pairPath g ho hA hB
    (realises_of_isTrajectory g ho hA hB hS h hS' hA' hb hC) hJ hv
  exact ⟨⟨h1.choose.1, mem_weightedSections_of_mem_cylinderSections h1.choose.2⟩,
    h1.choose_spec.2.1, (pathOperator_eq_restrictPair g ξ π L _ _).trans h1.choose_spec.2.2,
    sliceEquiv_toPairJets g ho hA hB hv h1.choose_spec.2.1⟩

end Official

/-- **Solutions of the linearised equation along a trajectory** of a Floer slice. -/
theorem FloerSlice.exists_weightedSection {N : FloerSlice}
    {X Y : N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {a : ℝ → N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : N.datum.term.IsTrajectory X Y a)
    {J : N.datum.bundle.cylinder.imaginaryForms.jets} {v : ℝ × N.datum.Slice → ImaginaryForm 4}
    (hv : N.datum.bundle.cylinder.imaginaryForms.IsJet J.1 v)
    (hJ : N.datum.operator (pathForm a) J = 0) :
    ∃ u : weightedSubmodule (P := N.reference.bundle),
      u.1 = N.pairPath (fun p => toForm (v p)) ∧
      pathOperator N.orientation.field N.data.perturbation N.reference.spin
        (fun t => N.connection (a t)) (fun _ => 0) u = 0 ∧
      N.datum.bundle.imaginaryPairs.sliceEquiv (N.datum.bundle.imaginaryPairs.cylinder.jetValue
        (N.datum.bundle.toPairJets J)) =ᵐ[volume] fun t =>
          Completion.coe' (α := SmoothSection N.datum.bundle.imaginaryPairs)
            (Official.sectionPath N.data.metric N.data.isOriented
              (fun i => (N.data.isPositive i).1) N.reference.isConnection u t) := by
  let := borel N.Space
  have : BorelSpace N.Space := ⟨rfl⟩
  have : SecondCountableTopology N.Space := inferInstanceAs (SecondCountableTopology N.datum.Slice)
  have hC := N.datum.bundle.cylinder.imaginaryForms.isEmbedded
    N.datum.frame.exists_isSobolevPiece_cylinder.choose_spec
  have hA := SliceDatum.isField_pathForm (by simp) h
  exact Official.exists_weightedSection N.data.metric N.data.isOriented
    (fun i => (N.data.isPositive i).1) N.reference.isConnection N.exists_term.choose_spec.2
    N.isRegular h N.orientation.field hC hv hA.1 hA.2
    ((congrArg (· J) (SliceDatum.operator_eq hA hC).symm).trans hJ)

end FurtherProofs.InstantonKnot
