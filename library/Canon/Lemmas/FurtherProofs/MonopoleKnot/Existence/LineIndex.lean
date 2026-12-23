/-
The index of the linearised equations along a trajectory of regular data.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.LineFredholm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Velocity

/-!
# The index along a trajectory

Let `z` be a trajectory of regular data which is the sum of a base path and a section of class
`L²_2`.  The derivative of the equations with gauge fixing there, on sections of class `L²_2`, is
the restriction of the linearised equations on sections of class `L²_1`.  So the dimension of its
kernel is the flow.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.finrank_ker_eq_flow`: the dimension.
-/

open scoped Manifold ContDiff
open Manifold MeasureTheory MonopoleFloer Module

noncomputable section

namespace FurtherProofs

/-- The dimension of the kernel of a restriction. -/
private theorem finrank_ker_eq {X X' Y Y' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] {i : X' →L[ℝ] X} {j : Y' →L[ℝ] Y} {L L' : X →L[ℝ] Y}
    {A : X' →L[ℝ] Y'} (h : InstantonKnot.IsRegularRestriction i j L A) (hL : L = L') {n : ℤ}
    (hn : (finrank ℝ L'.ker : ℤ) = n) : (finrank ℝ A.ker : ℤ) = n := by
  subst hL
  exact (congrArg Nat.cast h.kerEquiv.finrank_eq).trans hn

/-- Operators on the sections of class `L²_1` which agree on smooth sections of class `L²_2`. -/
private theorem ext_jets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    {n : ℕ} {T : InstantonKnot.MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : InstantonKnot.MetricBundle T V}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {L L' : F.jets →L[ℝ] Y}
    (h : ∀ (K : F.secondJets) w, F.IsSecondJet K.1 w → L (F.toJet K) = L' (F.toJet K)) :
    L = L' := by
  refine ContinuousLinearMap.ext (InstantonKnot.MetricBundle.jets_induction
    (isClosed_eq L.continuous L'.continuous) fun J w hw hJ => ?_)
  obtain ⟨K, hK⟩ := hJ.isSmooth.exists_isSecondJet hw
  obtain rfl : F.toJet K = J := Subtype.ext (hK.fst.eq hJ)
  exact h K w hK

namespace MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {b z : ℝ → MonopoleFloer.Field D.Slice}
  {C : Set (MonopoleFloer.Field D.Slice)} {x y : MonopoleFloer.Field D.Slice}
  {u v w : ℝ × D.Slice → PairSpace} {J K : D.spinc.pairs.secondJets}
  {F : D.spinc.pairs.secondJets → D.spinc.targets.jets}
  {B : D.spinc.pairs.secondJets →L[ℝ] D.spinc.targets.jets}

variable (D u w) in
/-- The linearised equations with gauge fixing at the pair `u`. -/
private def lineTerm (x : ℝ × D.Slice) : PairSpace :=
  D.spinc.linearisation u w x - SpincBundle.fixing D.metric.cylinder u w x +
    D.pathEquiv (0, fun t => fieldDerivative D.perturbation ![(D.pathEquiv.symm w).2 t]
      ((D.pathEquiv.symm u).2 t)) x + SpincBundle.fixing D.metric.cylinder u w x

/-- The derivative of the equations with gauge fixing on the cylinder. -/
private theorem hasDerivAt_sliceEquation (hu : D.spinc.pairs.IsSmooth u)
    (hw : D.spinc.pairs.IsSmooth w) (x : ℝ × D.Slice) :
    HasDerivAt (fun s : ℝ => ((D.family Unit).problem fun _ _ => ()).sliceEquation ((), u)
      (s • ((), w)) x) (D.lineTerm u w x) 0 := by
  have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (SpincBundle.fixing D.metric.cylinder u w x)
  rw [one_smul] at h1
  refine ((D.hasDerivAt_equation_add_smul D.isTame.isSmoothMap hu hw x).add
    h1).congr_of_eventuallyEq (.of_forall fun s => ?_)
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (D.spinc.theory_equation_eq (hu.add (hw.const_smul s))
    (.of_forall fun _ => rfl)) (congrFun (D.family_term _ _) x))
      ((SpincBundle.theory_fixing_eq (hw.const_smul s) (.of_forall fun _ => rfl)).trans
        (SpincBundle.fixing_smul hw s))

/-- The linearised equations on smooth sections of class `L²_1`. -/
private theorem operator_ae_eq (hx : D.IsNondegenerate x) (hy : D.IsNondegenerate y)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) {J : D.spinc.pairs.jets}
    (hJ : D.spinc.pairs.IsJet J.1 w) : D.operator (D.pathEquiv (0, z)) J
      =ᵐ[D.metric.cylinder.volume] D.lineTerm (D.pathEquiv (0, z)) w := by
  have hv := isAsymptotic_flowLine hz hx hy
  obtain ⟨L, hL, -, -⟩ := hasDimension_family (l := ()) (C := fun _ _ => ())
    (D.spinc.theory.isCondition_of_contDiff contDiff_const) hx hy hv
  rw [← fst_linearization_apply hx hy hv hL]
  filter_upwards [(hL () _ w hJ).1] with x h1
  exact h1.unique (hasDerivAt_sliceEquation hv.1 hJ.isSmooth x)

/-- The linearised equations on smooth sections of class `L²_2`. -/
private theorem jetValue_fderiv_add_ae_eq (hu : D.pathEquiv (0, b) + v = u)
    (hb : D.spinc.pairs.IsSmooth (D.pathEquiv (0, b))) (hF : DifferentiableAt ℝ F J)
    (hF' : D.IsEquationMap b D.perturbation F) (hB : D.IsFixingMap u B)
    (hJ : D.spinc.pairs.IsSecondJet J.1 v) (hK : D.spinc.pairs.IsSecondJet K.1 w) :
    D.spinc.targets.jetValue (fderiv ℝ F J K + B K) =ᵐ[D.metric.cylinder.volume]
      D.lineTerm u w := by
  subst hu
  have h1 := hF'.jetValue_fderiv D.isTame.isSmoothMap hb hF hJ hK
  have h2 := hB K w hK
  rw [map_add]
  exact (Lp.coeFn_add _ _).trans (h1.add h2)

section

variable (hx : D.IsNondegenerate x) (hy : D.IsNondegenerate y)
  (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z)

include hx hy hz

/-- The two linearised equations agree. -/
private theorem jetValue_fderiv_add_eq (hbz : D.pathEquiv (0, b) + v = D.pathEquiv (0, z))
    (hb : D.spinc.pairs.IsSmooth (D.pathEquiv (0, b))) (hF : DifferentiableAt ℝ F J)
    (hF' : D.IsEquationMap b D.perturbation F) (hB : D.IsFixingMap (D.pathEquiv (0, z)) B)
    (hJ : D.spinc.pairs.IsSecondJet J.1 v) (hK : D.spinc.pairs.IsSecondJet K.1 w) :
    D.spinc.targets.jetValue ((fderiv ℝ F J + B) K) =
      D.operator (D.pathEquiv (0, z)) (D.spinc.pairs.toJet K) :=
  Lp.ext ((jetValue_fderiv_add_ae_eq hbz hb hF hF' hB hJ hK).trans
    (operator_ae_eq hx hy hz hK.fst).symm)

/-- The linearised equations on sections of class `L²_2` are the restriction of those on sections of
class `L²_1` only. -/
private theorem eq_operator (hbz : D.pathEquiv (0, b) + v = D.pathEquiv (0, z))
    (hb : D.spinc.pairs.IsSmooth (D.pathEquiv (0, b))) (hF : DifferentiableAt ℝ F J)
    (hF' : D.IsEquationMap b D.perturbation F) (hB : D.IsFixingMap (D.pathEquiv (0, z)) B)
    (hJ : D.spinc.pairs.IsSecondJet J.1 v)
    {L : D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume}
    (hL : IsRegularRestriction D.spinc.pairs.toJet D.spinc.targets.jetValue L (fderiv ℝ F J + B)) :
    L = D.operator (D.pathEquiv (0, z)) := by
  refine ext_jets fun K w hK => ?_
  have h1 := hL.apply_eq K
  have h2 := jetValue_fderiv_add_eq hx hy hz hbz hb hF hF' hB hJ hK
  exact h1.symm.trans h2

end

/-- The dimension of the kernel on sections of class `L²_1`. -/
private theorem finrank_ker_operator (hx : D.IsGenerator x) (hy : D.IsGenerator y)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) (hD : D.IsRegular) :
    (finrank ℝ (D.operator (D.pathEquiv (0, z))).ker : ℤ) = D.flow x y := by
  have hx' := hD.isNondegenerate hx.toIsMonopole
  have hy' := hD.isNondegenerate hy.toIsMonopole
  exact (LinearMap.index_of_surjective (surjective_operator hz hx hy hD.hasRegularLines)).symm.trans
    (isFredholm_operator hx' hy' (isAsymptotic_flowLine hz hx' hy')).2

/-- **The dimension of the kernel** of the linearised equations along a trajectory is the flow. -/
theorem IsRegular.finrank_ker_eq_flow (hD : D.IsRegular) (hC : ∀ x ∈ C, D.IsGenerator x)
    (hb : IsBasePath C b) (hF : ContDiff ℝ ∞ F) (hF' : D.IsEquationMap b D.perturbation F)
    (hx : x ∈ C) (hy : y ∈ C) (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z)
    (hJ : D.spinc.pairs.IsSecondJet J.1 v) (hv : D.IsBoundedSection v)
    (hB : D.IsFixingMap (D.pathEquiv (0, b) + v) B)
    (hbz : D.pathEquiv (0, b) + v = D.pathEquiv (0, z)) :
    (finrank ℝ (fderiv ℝ F J + B).ker : ℤ) = D.flow x y := by
  have hC' (x) (hx : x ∈ C) := hD.isNondegenerate (hC x hx).toIsMonopole
  have h1 := exists_isRegularRestriction D.isTame hC' hb hJ hv hF hF' hB
  have h2 := hF.differentiable (by simp) J
  refine h1.elim fun L hL => ?_
  have h3 := eq_operator (hC' x hx) (hC' y hy) hz hbz
    (isBoundedSection_pathEquiv hb).isBounded.isSmooth h2 hF' (hbz ▸ hB) hJ hL.2
  exact finrank_ker_eq hL.2 h3 (finrank_ker_operator (hC x hx) (hC y hy) hz hD)

end MonopoleKnot.SliceDatum

end FurtherProofs
