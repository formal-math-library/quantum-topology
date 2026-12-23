/-
The terms along a trajectory of a Floer slice slide.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.OfficialSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.SlidingOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.TrajectoryOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.FieldStructure
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Framings

/-!
# Trajectories of a Floer slice

Over a Floer slice the product with the unit vector field is the complex structure of the official
signs.  For it the equations along a trajectory have terms which slide, and on paths of smooth pairs
they are the official operators.

## Main results

* `FloerSlice.exists_isSlidingTerm`: the terms slide.
* `FloerSlice.isPathOperator_switchedOperator`: the official operators.
* `FloerSlice.exists_isSlidingFamily`: the official operators on the weighted Sobolev spaces.
-/

open Set Manifold MeasureTheory Module UniformSpace InstantonWeb GaugeAnalysis
open FarTopology.InstantonClosed.Cylinder
open InstantonFloer.Admissible (UnitField)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

/-- The extensions of terms which slide. -/
private theorem IsSlidingTerm.apply_coe {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : End ℝ S} {hT : SpectralFlow.SolvableOperator T} {k : EReal → EReal → End ℝ S}
    {B : C(EReal × EReal, Completion S →L[ℝ] Completion S)} (h : IsSlidingTerm hT k B) (p q : EReal)
    (v : S) : B (p, q) v = (k p q v : S) := by
  simpa [diagonal_apply] using (h.isOrderZero p q).apply_coe 0 v

section UnitForm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : SliceDatum I} (v : N.UnitForm)

/-- The product with a one-form of length one has order zero and is skew, and the Hessian of the
reference connection commutes with it up to a term of order zero. -/
private theorem SliceDatum.UnitForm.isBoundedTerm_sections {b c}
    (hT : N.bundle.imaginaryPairs.readings.IsDirac (finBasis ℝ E) (-N.bundle.hessian
      N.bundle.isConnection_zero.1) b c) :
    IsBoundedTerm hT.solvableOperator (-v.sections) ∧
      (∀ u w, ⟪(-v.sections) u, w⟫ = -⟪u, (-v.sections) w⟫) ∧
      IsBoundedTerm hT.solvableOperator (-N.bundle.hessian N.bundle.isConnection_zero.1 -
        complexPart (-v.sections) (-N.bundle.hessian N.bundle.isConnection_zero.1)) := by
  have h1 := (isFunctionLinear_of_field (Y := fun y => pairProduct (v.toFun y))
    fun u _ => show v.sections u _ = _ from rfl).isBoundedTerm hT
  have h2 := ((QuaternionBundle.hasSymbol_hessian
    N.bundle.isConnection_zero.1).isFunctionLinear_commutator (Y := fun y => pairProduct (v.toFun y))
      (fun u _ => show v.sections u _ = _ from rfl) fun i x =>
        pairProduct_hessianSymbol (v.toFun x) i).isBoundedTerm hT
  refine ⟨h1.neg, fun u w => ?_, (congrArg (IsBoundedTerm hT.solvableOperator)
    (LinearMap.ext fun u => ?_)).mp ((h1.comp h2).smul (-1 / 2))⟩
  · rw [LinearMap.neg_apply, LinearMap.neg_apply, inner_neg_left, inner_neg_right, neg_inj,
      SmoothSection.inner_def, SmoothSection.inner_def, ← integral_neg]
    exact integral_congr_ae (.of_forall fun y => inner_pairProduct (v.toFun y) (u y) (w y))
  · have h3 (u) : v.sections (v.sections u) = -u :=
      DFunLike.ext _ _ fun y => pairProduct_pairProduct (v.norm_eq_one y) (u y)
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      complexPart_apply, map_sub, map_neg, h3]
    module

/-- The terms along a trajectory of a slice slide, for the product with a one-form. -/
private theorem SliceDatum.UnitForm.exists_isSlidingTerm
    {X Y : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : N.term.IsTrajectory X Y a) {b c}
    (hT : N.bundle.imaginaryPairs.readings.IsDirac (finBasis ℝ E) (-N.bundle.hessian
      N.bundle.isConnection_zero.1) b c) :
    ∃ K : C(EReal × EReal, N.ZeroTerm),
      IsSlidingTerm hT.solvableOperator (h.switchedHessian (-v.sections) switchTime) K ∧
        ∀ p q (w : SmoothSection N.bundle.imaginaryPairs),
          (K (p, q)).adjoint w = h.switchedHessian v.sections switchTime p q w :=
  have h1 := v.isBoundedTerm_sections hT
  h.exists_isSlidingTerm hT h1.1 h1.2.1 (neg_neg _).symm h1.2.2 isSwitch_switchTime

end UnitForm

namespace Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {g : BifoldMetric A} {P : BifoldBundle A} [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
  [T2Space M] (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) (ξ : UnitField g)
  {B : FrameOneForm A} (hB : P.IsConnection B) {b c : _}
  (hT : (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.readings.IsDirac
    (finBasis ℝ (EuclideanSpace ℝ (Fin 3))) (-(quaternionBundle (I := I) g ho hA hB).hessian
      (quaternionBundle (I := I) g ho hA hB).isConnection_zero.1) b c)
  [MeasurableSpace M] [BorelSpace M]
  {S : SliceTerm (quaternionBundle (I := I) g ho hA hB)} {X Y : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {a : ℝ → M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : S.IsTrajectory X Y a)
  {J : End ℝ (SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs)}

include hT in
/-- The official operators for a complex structure which is the official one. -/
private theorem isPathOperator_of_eq (hJ : J = fieldEnd ho hA ξ hB) {w : Set M}
    {π : InstantonWeb.Perturbation A Set.univ w} {L : SpinLift P (Set.univ \ (∅ ∪ w))}
    (hS : IsTermOf g ho hA π L hB S) {C : EReal → FrameOneForm A} (hC : ∀ q, P.IsConnection (C q))
    (he : ∀ q, toForm (I := I) g ho hA (C q - B) = withEnds X Y a q) (p q : EReal) :
    IsPathOperator (-(quaternionBundle (I := I) g ho hA hB).hessian
        (quaternionBundle (I := I) g ho hA hB).isConnection_zero.1)
      (fun t : ℝ => h.switchedHessian J switchTime (t + p) (t + q))
      (sectionPath g ho hA hB) (switchedOperator ξ π L C p q) := by
  subst hJ
  exact isPathOperator_switchedOperator ho hA ξ hB hT h hS hC he p q

end Official

namespace FloerSlice

variable {N : FloerSlice} {X Y : N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {a : ℝ → N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : N.datum.term.IsTrajectory X Y a)
  {b c : _} (hT : N.datum.bundle.imaginaryPairs.readings.IsDirac
    (finBasis ℝ (EuclideanSpace ℝ (Fin 3))) (-N.datum.bundle.hessian
      N.datum.bundle.isConnection_zero.1) b c)

/-- **The terms along a trajectory** slide. -/
theorem exists_isSlidingTerm :
    ∃ K : C(EReal × EReal, N.datum.ZeroTerm),
      IsSlidingTerm hT.solvableOperator (h.switchedHessian (-N.unitForm.sections) switchTime) K ∧
        ∀ p q (v : SmoothSection N.datum.bundle.imaginaryPairs),
          (K (p, q)).adjoint v = h.switchedHessian N.unitForm.sections switchTime p q v :=
  N.unitForm.exists_isSlidingTerm h hT

include hT in
/-- **The official operators along a trajectory** on paths of smooth pairs. -/
theorem isPathOperator_switchedOperator (p q : EReal) :
    IsPathOperator (-N.datum.bundle.hessian N.datum.bundle.isConnection_zero.1)
      (fun t : ℝ => h.switchedHessian (-N.unitForm.sections) switchTime (t + p) (t + q))
      (Official.sectionPath N.data.metric N.data.isOriented (fun i => (N.data.isPositive i).1)
        N.reference.isConnection)
      (Official.switchedOperator N.orientation.field N.data.perturbation N.reference.spin
        (fun q => N.connection (withEnds X Y a q)) p q) := by
  let := borel N.Space
  have : BorelSpace N.Space := ⟨rfl⟩
  have h' : SliceTerm.IsTrajectory (F := N.bundle) N.exists_term.choose X Y a := h
  exact Official.isPathOperator_of_eq N.data.isOriented (fun i => (N.data.isPositive i).1)
    N.orientation.field N.reference.isConnection hT h' (neg_eq_iff_eq_neg.2 N.sections_unitForm)
    N.exists_term.choose_spec.2 (fun q => Official.isConnection_add_ofForm N.data.metric
      N.data.isOriented (fun i => (N.data.isPositive i).1) N.reference.isConnection
        (h'.isConnection_withEnds q)) (fun q => Official.toForm_ofForm_add N.data.metric
      N.data.isOriented (fun i => (N.data.isPositive i).1) N.reference.isConnection
        (h'.isConnection_withEnds q)) p q

/-- **The official operators along a trajectory** on the weighted Sobolev spaces. -/
theorem exists_isSlidingFamily : ∃ K : C(EReal × EReal, N.datum.ZeroTerm),
    (∀ p q (v : SmoothSection N.datum.bundle.imaginaryPairs), K (p, q) v =
      (h.switchedHessian (-N.unitForm.sections) switchTime p q v :
        SmoothSection N.datum.bundle.imaginaryPairs)) ∧
      Official.IsSlidingFamily N.data.metric N.data.isOriented (fun i => (N.data.isPositive i).1)
        N.reference.isConnection K
        (Official.switchedOperator N.orientation.field N.data.perturbation N.reference.spin
          fun q => N.connection (withEnds X Y a q)) := by
  have hT := isDirac_neg (QuaternionBundle.exists_isDirac_hessian
    N.datum.bundle.isConnection_zero.1).choose_spec.choose_spec
  exact (exists_isSlidingTerm h hT).elim fun K hK => ⟨K, hK.1.apply_coe, hT.solvableOperator, _, _,
    hK.1, hK.2, isPathOperator_switchedOperator h hT⟩

end FloerSlice

end FurtherProofs.InstantonKnot
