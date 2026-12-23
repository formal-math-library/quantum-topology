/-
The linearised flow equation along a trajectory over a bifold on sections of class `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Spaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.TestSections
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PerturbationTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TrajectoryOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OntoAlong
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Regular

/-!
# The linearised flow equation on sections of class `L²_1`

The linearised flow equation along a trajectory between non-degenerate critical connections maps the
smooth sections over the cylinder with compact support to such sections.  On them it is a Fredholm
operator from the sections of class `L²_1` to those of class `L²`, which has the index of the
equation on the smooth sections which decay.

## Main result

* `FurtherProofs.Orbifold.Official.exists_isFredholm_of_isFlowLine`: the Fredholm operator.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Manifold MeasureTheory Module UniformSpace InstantonWeb GaugeAnalysis
open ContinuousLinearMap (IsFredholm)
open FarTopology.Excision (restrictToCharts)
open InstantonFloer.Admissible
open FurtherProofs.InstantonKnot (ImaginaryForm SolvesPath WeakSpaces hasSmoothCore_of_isDirac
  imaginary isDirac_neg pairsIn valuesIn)
open FurtherProofs.InstantonKnot.Official (testSections_subset_cylinderSections testSubmodule)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold.Official

/-- The right-hand side vanishes where the solution does. -/
private theorem eq_zero_of_solvesPath {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : End ℝ S} {K : ℝ → End ℝ S} {f p : ℝ → S} (h : SolvesPath T K f p) {t : ℝ}
    (h0 : ∀ᶠ s in 𝓝 t, p s = 0) : f t = 0 := by
  have h1 := (h t).unique ((hasDerivAt_const t (0 : Completion S)).congr_of_eventuallyEq
    (h0.mono fun s hs => congrArg (fun v : S => (v : Completion S)) hs))
  rw [h0.self_of_nhds, map_zero, map_zero, add_zero, sub_zero] at h1
  exact Completion.coe_injective S h1

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {K : Set M} {A : BifoldAtlas 3 I M K} (g : BifoldMetric A)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A}
  (hB : P.IsConnection B)

/-- The jet of a smooth decaying section has its values. -/
private theorem jetValue_eq {u : decayingSections P}
    {J : (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.jets}
    (hJ : (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.IsJet J.1
      fun q => toPair g hA (u.1 q.1) q.2) :
    (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.jetValue J =
      toPairs (metricFrame g ho hA) ((decayingSpaces g ho hA hB).value u) := by
  obtain ⟨a, b, hd⟩ := QuaternionBundle.exists_isDirac_hessian
    (F := quaternionBundle g ho hA hB) MetricBundle.isSmooth_zero
  have h := isPathSpace_decayingSections g ho hA hB (isDirac_neg hd)
  refine Eq.trans ((quaternionBundle g ho hA hB).imaginaryPairs.sliceEquiv.injective (Lp.ext
    ((hJ.isSmooth.coeFn_sliceEquiv hJ.fst_ae_eq).trans (EventuallyEq.trans (.of_forall fun t => ?_)
      ((h.isSquareSpace h.memLp).coeFn_sliceEquiv_value contDiff_const u).symm))))
        (WeakSpaces.apply_value_congr u).symm
  exact Eq.trans (congrArg _ (DFunLike.ext _ _ fun x => rfl))
    ((congrArg (· • _) Real.exp_zero).trans (one_smul _ _)).symm

/-- The jet of a smooth decaying section is this section. -/
private theorem incl_eq_value {u : decayingSections P}
    {J : (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.jets}
    (hJ : (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.IsJet J.1
      fun q => toPair g hA (u.1 q.1) q.2) :
    (decayingSpaces g ho hA hB).incl ((quaternionBundle g ho hA hB).toPairJets.symm J) =
      (decayingSpaces g ho hA hB).value u :=
  (toPairs (metricFrame g ho hA)).injective ((WeakSpaces.apply_incl_congr _).trans
    ((congrArg (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.jetValue
      ((quaternionBundle g ho hA hB).toPairJets.apply_symm_apply J)).trans
        (jetValue_eq g ho hA hB hJ)))

omit [MeasurableSpace M] [BorelSpace M] in
private theorem decayingPath_eq_zero_iff {u : decayingSections P} {t : ℝ} :
    decayingPath g ho hA hB u t = 0 ↔ u.1 t = 0 := by
  rw [← symm_decayingPath g ho hA hB u t, ZeroMemClass.coe_eq_zero, LinearEquiv.map_eq_zero_iff]

variable [IsManifold I ∞ M] [BoundarylessManifold I M] {U w : Set M}
  {π : InstantonWeb.Perturbation A U w} {L : SpinLift P (U \ (K ∪ w))} {α β : FrameOneForm A}
  {C : ℝ → FrameOneForm A}

/-- The linearised flow equation is realised by a Fredholm operator on the sections of class
`L²_1`, and keeps the sections with compact support. -/
private theorem exists_realises [Nonempty M] (hα : P.IsConnection α) (hβ : P.IsConnection β)
    (hnα : IsNondegenerate g π L α) (hnβ : IsNondegenerate g π L β)
    (h : InstantonWeb.IsFlowLine g π L α β C) :
    (∃ T : (quaternionBundle g ho hA hB).cylinder.imaginaryForms.jets →L[ℝ]
        Lp (ImaginaryForm 4) 2 (metricFrame g ho hA).cylinder.volume, IsFredholm T ∧
      (decayingSpaces g ho hA hB).Realises
        (fun u t => restrictToCharts (linearizedOperator g π L C u t)) T) ∧
      ∀ (u : decayingSections P) (R : ℝ), (∀ t, R < |t| → u.1 t = 0) → ∃ w : decayingSections P,
        (fun t => restrictToCharts (linearizedOperator g π L C u t)) = w ∧
          ∀ t, R < |t| → w.1 t = 0 := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology (Bifold A) := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : Nonempty (Bifold A) := ‹Nonempty M›
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨S, -, hS⟩ := exists_isSmoothTerm g ho hA (π := π) (L := L) hB
  have ht := isTrajectory_of_isFlowLine g ho hA hB hS hα hβ h
  have hp := ht.isFlowLine.isConnectionPath
  have h0 : (quaternionBundle g ho hA hB).IsConnection 0 :=
    ⟨MetricBundle.isSmooth_zero, fun _ _ => rfl⟩
  obtain ⟨a, b, hd'⟩ := QuaternionBundle.exists_isDirac_hessian
    (F := quaternionBundle g ho hA hB) MetricBundle.isSmooth_zero
  have hd := isDirac_neg hd'
  obtain ⟨Q, hQ⟩ := S.exists_isOrderZero_hessian h0 hp (ht.exists_orderSize_path_le hE) hd
  have hD := isPathOperator_linearizedOperator g ho hA hB hS hd hp h.1
  simp only [← sub_eq_add_neg] at hD
  have hn {γ : FrameOneForm A} (hγ : P.IsConnection γ) (hnγ : IsNondegenerate g π L γ)
      (u : SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs)
      (hu : S.hessian (isConnection_toForm g ho hA hB (isOneForm_sub hγ hB)) u = 0) : u = 0 :=
    (isNondegenerate_iff g ho hA hB hS hγ).1 hnγ u fun p =>
      congrArg Subtype.val (DFunLike.congr_fun hu p)
  obtain ⟨D, hD'⟩ := (metricFrame g ho hA).exists_isSobolevPiece_cylinder
  have hC := (quaternionBundle g ho hA hB).cylinder.imaginaryForms.isEmbedded hD'
  have ha := hp.isConnection_pathForm
  have hb := ht.exists_norm_le hE
  have hl := ht.tendstoUniformly_ends hE
  have hs := isPathSpace_decayingSections g ho hA hB hd
  refine ⟨⟨S.line.sliceDeriv ha hb hC 0, SliceTerm.isFredholm_sliceDeriv_path h0 hp hQ.apply_coe _ _
    hl.1 hl.2 (hn hα hnα) (hn hβ hnβ) ha (fun _ => rfl) (fun _ => rfl) hb hC,
    hs.realises_sliceDeriv (hasSmoothCore_of_isDirac hd)
      hp hQ hD _ _ hl.1 hl.2 (hn hα hnα) (hn hβ hnβ) ha (fun _ => rfl) (fun _ => rfl) hb hC⟩,
    fun u R hR => (hs.exists_solvesPath (hasSmoothCore_of_isDirac hd) hQ u).imp fun w hw =>
      ⟨hD u w hw, fun t ht => (decayingPath_eq_zero_iff g ho hA hB).1 (eq_zero_of_solvesPath hw
        (((continuous_abs.tendsto t).eventually_const_lt ht).mono fun s hs =>
          (decayingPath_eq_zero_iff g ho hA hB).2 (hR s hs)))⟩⟩

/-- **The linearised flow equation along a trajectory** between non-degenerate connections is a
Fredholm operator on the sections of class `L²_1`, and keeps the smooth sections with compact
support.  The index of the trajectory is that of this operator, which is onto exactly if the
trajectory is regular. -/
theorem exists_isFredholm_of_isFlowLine [Nonempty M] (hα : P.IsConnection α) (hβ : P.IsConnection β)
    (hnα : IsNondegenerate g π L α) (hnβ : IsNondegenerate g π L β)
    (h : InstantonWeb.IsFlowLine g π L α β C)
    {J : testSubmodule P → (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.jets}
    (hJ : ∀ u, (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.IsJet (J u).1
      fun q => toPair g hA (u.1 q.1) q.2) :
    ∃ T : (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.jets →L[ℝ]
        Lp (pairsIn imaginary (valuesIn 3 imaginary)) 2 (metricFrame g ho hA).cylinder.volume,
      IsFredholm T ∧ HasIndex g π L C T.toLinearMap.index ∧
        (IsRegular g π L C ↔ Function.Surjective T) ∧ ∀ u : testSubmodule P,
          ∃ v : testSubmodule P, AgreeOnCharts (linearizedOperator g π L C u) v ∧
            T (J u) = (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.jetValue (J v) := by
  have h2 := exists_realises g ho hA hB hα hβ hnα hnβ h
  refine h2.1.elim fun T h1 => ?_
  have h3 := FloerAnalysis.isFredholm_equiv_comp h1.1
    (quaternionBundle g ho hA hB).toPairJets.symm (toPairs (metricFrame g ho hA))
  refine ⟨_, h3.1, h3.2 ▸ hasIndex_of_realises h1.2 h1.1,
    (isRegular_iff_surjective h1.2 h1.1).trans ((EquivLike.comp_surjective _
      (toPairs (metricFrame g ho hA))).trans (EquivLike.surjective_comp
        (quaternionBundle g ho hA hB).toPairJets.symm _)).symm, fun u => ?_⟩
  have hu : u.1 ∈ decayingSections P := testSections_subset_cylinderSections u.2
  refine u.2.2.2.elim fun R hR => (h2.2 ⟨u.1, hu⟩ R hR).elim fun w hw => ⟨⟨w.1, w.2.1, fun i =>
    (w.2.2.1 i).1.prodMk (contDiffOn_pi.2 (w.2.2.1 i).2), R, hw.2⟩,
      (agreeOnCharts_iff (P := P) w.2.1).2 hw.1, ?_⟩
  exact (congrArg (toPairs (metricFrame g ho hA)) ((h1.2.eq_iff
    (incl_eq_value g ho hA hB (u := ⟨u.1, hu⟩) (hJ u)) w).1 hw.1)).trans
      (jetValue_eq g ho hA hB (u := w) (hJ _)).symm

end FurtherProofs.Orbifold.Official
