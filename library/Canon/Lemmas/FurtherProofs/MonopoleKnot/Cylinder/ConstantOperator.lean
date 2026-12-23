/-
The linearised equations at monopoles on a cylinder which are constant in time.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.CarriedLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Equation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.LimitPairs
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PathTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Velocity

/-!
# The linearised equations at constant monopoles

On a four-manifold which is a cylinder we consider the equations of the slices, constant in time.
The linearised equation at a monopole which is constant in time is an operator over the cylinder
which does not depend on the time.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.IsConstant.fieldOperator_eq`
-/

open scoped ContDiff
open Set MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.IsConstant

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {ι : Type} {N : ι → SliceDatum}
  {W : S.Cobordism N N} {c : ∀ i, OpenPartialHomeomorph (ℝ × (N i).Slice) M} {h : W.IsCylinder c}
  {P : S.Family Unit} (hP : h.IsConstant P) {i : ι} (ht : (c i).target = univ)
  {B : (N i).Monopole} {u : M → PairSpace} (hu : u ∘ c i = (N i).pathEquiv (0, fun _ => B.1))
  {L : Unit × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Unit}

include hP hu in
/-- **The linearised equation at a constant monopole** does not depend on the time. -/
theorem fieldOperator_eq (hN : (N i).IsRegular) (hus : S.theory.IsField u)
    (hL : (P.problem fun _ _ => ()).IsLinearization ((), u) L) :
    (P.problem fun _ _ => ()).fieldOperator ((), u) =
      carriedOperator (isIdentification_pairs (h.isIdentification_plus i)) (h.source_eq i) ht
        (SliceDatum.Label.operator (.inl B)) := by
  have hB := hN.isNondegenerate B.2.toIsMonopole
  have hz := B.2.toIsMonopole.isFlowLine
  have h1 := isIdentification_pairs (h.isIdentification_plus i)
  have h2 := SliceDatum.operator_pathEquiv_eq hB hB hz
    (B := .const ℝ ((N i).limitTerm B.2.smooth)) fun t v => (N i).limitTerm_coe B.2.smooth v
  have h3 := SliceDatum.isAsymptotic_flowLine hz hB hB
  obtain ⟨L', hL', -, -⟩ := SliceDatum.hasDimension_family (l := ()) (C := fun _ _ => ())
    ((N i).spinc.theory.isCondition_of_contDiff contDiff_const) hB hB h3
  have h4 (J : (N i).spinc.pairs.jets) : (L' ((), J)).1 =
      SliceDatum.Label.operator (N := N i) (.inl B) J :=
    (SliceDatum.fst_linearization_apply hB hB h3 hL' J).trans (DFunLike.congr_fun h2 J)
  rw [hL.fieldOperator_eq hus]
  refine ContinuousLinearMap.ext fun J => MetricBundle.jets_induction (P := fun J =>
    (L ((), J)).1 = carriedOperator h1 (h.source_eq i) ht
      (SliceDatum.Label.operator (.inl B)) J) (isClosed_eq (by fun_prop) (by fun_prop))
        (fun J w _ hJ => ?_) J
  refine (h1.toIsIdentification.lpEquiv PairSpace (h.source_eq i) ht).injective (Lp.ext ?_)
  have h5 := hP.linearization_comp hus.1 hL (hu ▸ hL') hJ (h1.isJet_jetEquiv (h.source_eq i) ht hJ)
  filter_upwards [h1.toIsIdentification.coeFn_lpEquiv (h.source_eq i) ht (L ((), J)).1, h5]
    with p h6 h7
  refine h6.trans (h7.trans ?_)
  refine congrArg (fun f : Lp PairSpace 2 (N i).metric.cylinder.volume => f p) ((h4 _).trans ?_)
  exact ((h1.toIsIdentification.lpEquiv PairSpace (h.source_eq i) ht).apply_symm_apply _).symm

end FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.IsConstant
