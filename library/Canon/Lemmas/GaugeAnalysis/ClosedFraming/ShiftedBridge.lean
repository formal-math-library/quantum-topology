/-
The flow of the shifted Hessians along a loop in the model of jets.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.LoopReduction
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.FullHessianJet

/-!
# The flow of a loop is twice the flow of a left multiplication

Along the segment from the trivial connection to its transform the eigenvalues of the extended
Hessians on smooth pairs are those in the model of jets less those of the real parts, which do not
move. So the flow of the shifted Hessians along any path from a connection to its transform is
twice the flow of the left multiplication by the gauge transformation.

## Main results

* `FarTopology.InstantonClosed.eigenCount_hessianJet`: the counts split.
* `FarTopology.InstantonClosed.isSpectralFlow_segment_leftFlow`: the segment at the trivial
  connection.
* `FarTopology.InstantonClosed.exists_isSpectralFlow_loop_eq_leftFlow`: every loop, perturbation
  and shift.
-/

open Set Filter MeasureTheory Manifold Module AffineMap InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace FarTopology.InstantonClosed

open SpectralFlow SpectralFlow.CompactResolvent

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The real eigenvectors have no imaginary part. -/
theorem disjoint_map_fieldsLp_realEigenspace (S : Submodule ℝ (PairFields e)) (W : Set ℝ) :
    Disjoint (S.map (fieldsLp e)) (⨆ μ ∈ W, realEigenspace e μ) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨v, -, rfl⟩ hw
  have h : (⨆ μ ∈ W, realEigenspace e μ) ≤ LinearMap.ker (imaginaryOp e).toLinearMap :=
    iSup₂_le fun μ _ => inf_le_right
  rw [← imaginaryOp_fieldsLp e v]
  exact h hw

/-- **The counts in the model of jets** are those on smooth pairs plus those of the real parts. -/
theorem eigenCount_hessianJet {A : Form M} (hA : IsConnection A) (W : Set ℝ)
    [FiniteDimensional ℝ (spectralSubspace
      (toPMap (jetIncl e) (perturbed (jetIncl e) (jetDirac e) (hessianTerm e hA))) W)] :
    eigenCount (toPMap (jetIncl e) (perturbed (jetIncl e) (jetDirac e) (hessianTerm e hA))) W =
      eigenCount ((extendedHessianEnd (e := e) hA).toPMap ⊤) W +
        finrank ℝ ↥(⨆ μ ∈ W, realEigenspace e μ) := by
  set F := toPMap (jetIncl e) (perturbed (jetIncl e) (jetDirac e) (hessianTerm e hA))
  set S := spectralSubspace ((extendedHessianEnd (e := e) hA).toPMap ⊤) W
  set R := ⨆ μ ∈ W, realEigenspace e μ
  have hF : spectralSubspace F W = S.map (fieldsLp e) ⊔ R := by
    simp only [F, S, R, spectralSubspace, Submodule.map_iSup, ← iSup_sup_eq,
      eigenspace_hessianJet e hA]
  have hle₁ : S.map (fieldsLp e) ≤ spectralSubspace F W := hF ▸ le_sup_left
  have hle₂ : R ≤ spectralSubspace F W := hF ▸ le_sup_right
  have := Submodule.finiteDimensional_of_le hle₁
  have := Submodule.finiteDimensional_of_le hle₂
  have h := Submodule.finrank_sup_add_finrank_inf_eq (S.map (fieldsLp e)) R
  rw [disjoint_iff.1 (disjoint_map_fieldsLp_realEigenspace S W), finrank_bot, add_zero] at h
  rw [eigenCount, eigenCount, hF, h,
    ← (Submodule.equivMapOfInjective _ (fieldsLp_injective e) S).finrank_eq]

/-- A level that is no eigenvalue in the model of jets is none on smooth pairs. -/
theorem eigenspace_extendedHessianEnd_eq_bot {A : Form M} (hA : IsConnection A) {μ : ℝ}
    (h : eigenspace (toPMap (jetIncl e)
      (perturbed (jetIncl e) (jetDirac e) (hessianTerm e hA))) μ = ⊥) :
    eigenspace ((extendedHessianEnd (e := e) hA).toPMap ⊤) μ = ⊥ := by
  rw [eigenspace_hessianJet e hA, sup_eq_bot_iff] at h
  exact (Submodule.map_injective_of_injective (fieldsLp_injective e)).eq_iff.1
    (h.1.trans (Submodule.map_bot _).symm)

variable (P : PerturbationFamily e)

omit [T2Space M] in
/-- Without perturbation and shift the operator is the extended Hessian. -/
theorem shiftedEnd_zero {A : Form M} (hA : IsConnection A) :
    shiftedEnd P (0 : P.Element) 0 hA = extendedHessianEnd hA := by
  refine LinearMap.ext fun v => toPair_injective ?_
  have h := gradientDeriv_element_smul P (0 : P.Element) 0 A (toPair v).2
  rw [zero_smul, zero_smul] at h
  rw [toPair_shiftedEnd, toPair_extendedHessianEnd, hessian, h, zero_smul, sub_zero]
  exact add_zero _

omit [T2Space M] in
/-- The bounded parts along a segment of connections. -/
theorem hessianTerm_segment {A A' : Form M} (hA : IsConnection A) (hA' : IsConnection A') (t : ℝ) :
    lineMap (hessianTerm e hA) (hessianTerm e hA') t =
      hessianTerm e ((hA.smul (1 - t)).add (hA'.smul t)) := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  rw [lineMap_apply_module, _root_.add_apply, _root_.smul_apply, _root_.smul_apply]
  filter_upwards [Lp.coeFn_add ((1 - t) • hessianTerm e hA f) (t • hessianTerm e hA' f),
    Lp.coeFn_smul (1 - t) (hessianTerm e hA f), Lp.coeFn_smul t (hessianTerm e hA' f),
    coeFn_hessianTerm e hA f, coeFn_hessianTerm e hA' f,
    coeFn_hessianTerm e ((hA.smul (1 - t)).add (hA'.smul t)) f] with x h1 h2 h3 h4 h5 h6
  rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, h5, h6]
  simp only [hessianField, ContinuousMap.coe_mk, orderZeroAt_segment, _root_.sub_apply,
    _root_.add_apply, _root_.smul_apply]
  module

/-- **The flow along the segment from the trivial connection to its transform.** -/
theorem isSpectralFlow_segment_leftFlow {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) :
    IsSpectralFlow (fun t => shiftedHessian P (0 : P.Element) 0
      ((1 - t) • (0 : Form M) + t • gaugeTransform e g 0)) 0 1
      (2 * leftFlow e (isFrameChange_one (I := 𝓡 3)) hg) := by
  have := completeSpace_frameSobolevJets (V := PairSpace) e.isFrame
  have h0 : IsConnection (0 : Form M) := isConnection_trivial
  have h1 : IsConnection (gaugeTransform e g (0 : Form M)) := isConnection_gaugeTransform e hg h0
  have hB := isPath_segment h0 h1
  have hT : CompactResolvent (jetIncl e) (jetDirac e) :=
    compactResolvent_diracL isCliffordSystem_hessianSymbol e.isFrame _
  have hflow := isSpectralFlow_segmentFlow (S := perturbed (jetIncl e) (jetDirac e))
    (C := symmOps (Lp PairSpace 2 (frameVolume e.toFun))) convex_symmOps
    (continuous_perturbed (jetIncl e) (jetDirac e)).continuousOn
    (fun p hp => compactResolvent_perturbed hT hp) (hessianTerm_mem_symmOps e h0)
    (hessianTerm_mem_symmOps e h1)
  rw [show segmentFlow (jetIncl e) (perturbed (jetIncl e) (jetDirac e)) (hessianTerm e h0)
      (hessianTerm e h1) = _ from boundedFlow_hessianTerm e hg] at hflow
  simp only [hessianTerm_segment h0 h1] at hflow
  obtain ⟨k, s, a, hs0, hsk, hgap, hsum⟩ := hflow
  have him : ∀ r, ∀ μ, eigenspace (shiftedHessian P (0 : P.Element) 0
      ((1 - r) • (0 : Form M) + r • gaugeTransform e g 0)) μ =
      (eigenspace ((extendedHessianEnd (e := e) (hB.2.2.1 r)).toPMap ⊤) μ).map toPair := fun r μ => by
    rw [eigenspace_shiftedHessian P (0 : P.Element) 0 (hB.2.2.1 r), shiftedEnd_zero]
  refine ⟨k, s, a, hs0, hsk, fun i hi => ⟨(hgap i hi).1, ?_⟩, ?_⟩
  · refine IsGapLevel.of_eigenspace_eq_map toPair toPair_injective (fun r _ μ _ => him r μ)
      (isGapLevel_of_regularOperator (hgap i hi).2.1
        (fun r _ => (solvableOperator_extendedHessianEnd (hB.2.2.1 r)).toRegularOperator)
        (fun r _ ε hε => ?_) fun r hr => ⟨eigenspace_extendedHessianEnd_eq_bot _
          ((hgap i hi).2.2 r hr).1, eigenspace_extendedHessianEnd_eq_bot _ ((hgap i hi).2.2 r hr).2.1⟩)
    simpa only [shiftedEnd_zero] using ((eventually_norm_shiftedEnd_sub_le P (0 : P.Element) 0
      hB.2.2.1 (continuous_of_isPath hB) r hε).filter_mono nhdsWithin_le_nhds)
  · rw [hsum]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hle, ha, hg2⟩ := hgap i (Finset.mem_range.1 hi)
    have hcount : ∀ r ∈ Set.Icc (s i) (s (i + 1)),
        eigenCount (toPMap (jetIncl e) (perturbed (jetIncl e) (jetDirac e)
          (hessianTerm e (hB.2.2.1 r)))) (Set.Icc 0 (a i)) =
        eigenCount (shiftedHessian P (0 : P.Element) 0
          ((1 - r) • (0 : Form M) + r • gaugeTransform e g 0)) (Set.Icc 0 (a i)) +
          finrank ℝ ↥(⨆ μ ∈ Set.Icc 0 (a i), realEigenspace e μ) := fun r hr => by
      have := (hg2 r hr).2.2.1
      have := Submodule.finiteDimensional_of_le (spectralSubspace_mono
        (toPMap (jetIncl e) (perturbed (jetIncl e) (jetDirac e) (hessianTerm e (hB.2.2.1 r))))
        (Set.Icc_subset_Icc (neg_nonpos.2 ha.le) le_rfl : Set.Icc 0 (a i) ⊆ Set.Icc (-a i) (a i)))
      rw [eigenCount_hessianJet, eigenCount_eq_of_forall_eigenspace toPair toPair_injective
        fun μ _ => him r μ]
    rw [hcount _ (right_mem_Icc.2 hle), hcount _ (left_mem_Icc.2 hle)]
    push_cast
    ring

/-- **The flow of every loop is twice the flow of the left multiplication.** -/
theorem exists_isSpectralFlow_loop_eq_leftFlow (π : P.Element) (δ : ℝ) {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) {A : Form M} {B : ℝ → Form M}
    (hB : IsPath A (gaugeTransform e g A) B) :
    ∃ n : ℤ, IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n ∧
      n = 2 * leftFlow e (isFrameChange_one (I := 𝓡 3)) hg := by
  have hS := isPath_segment (isConnection_trivial (M := M))
    (isConnection_gaugeTransform e hg isConnection_trivial)
  exact ⟨_, isSpectralFlow_loop P π δ hg hB hS
    (isSpectralFlow_loop_perturbation P π hg hS δ (isSpectralFlow_segment_leftFlow P hg)), rfl⟩

end FarTopology.InstantonClosed

end
