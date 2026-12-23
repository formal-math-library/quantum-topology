/-
The grading drops by one along a trajectory of index one.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.FlowLineRegular
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.IndexFlowEnds

/-!
# Trajectories of index one

The index of the linearised operator on decaying sections along a trajectory between irreducible
critical points is minus the spectral flow between its ends.  So index one makes the grading drop
by one.

## Main results

* `FarTopology.InstantonClosed.hasIndexOne_iff_isSpectralFlow`: index one is flow minus one.
* `FarTopology.InstantonClosed.isSpectralFlow_neg_one_of_hasIndexOne`: the flow.
* `FarTopology.InstantonClosed.grade_eq_add_one_of_hasIndexOne`: the gradings.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  (P : PerturbationFamily e) (π : P.Element) {α β : Form M}
  (hα : α ∈ criticalSet P π ∧ IsIrreducible e α) (hβ : β ∈ criticalSet P π ∧ IsIrreducible e β)
  {A : ℝ → Form M}

include hα hβ

/-- **A trajectory has index one when its flow is minus one**, along any path between its ends. -/
theorem hasIndexOne_iff_isSpectralFlow (h : IsFlowLine P π α β A) {δ : ℝ} (hδ : IsShift P π δ)
    {γ : ℝ → Form M} (hγ : IsPath α β γ) :
    HasIndexOne P π A ↔
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (γ t)) 0 1 (-1) := by
  obtain ⟨hdiff, -⟩ :=
    Cylinder.exists_hessianEnd_sub_le_of_isFlowLine hα.1.1 h hα.1.1 hβ.1.1
  obtain ⟨B, hB, hD⟩ := Cylinder.exists_isZeroOrderPath_linearized P π h.1 hdiff
  have hcoe : ∀ t (u : PairFields e), B t (u : Completion (PairFields e)) =
      ((extendedHessianEnd hα.1.1 u - hessianEnd P π (h.1 t) u : PairFields e) :
        Completion (PairFields e)) := hB.apply_coe
  have h0 : ∀ {c : Form M} (hc : IsConnection c), c ∈ criticalSet P π ∧ IsIrreducible e c →
      Function.Injective (hessianEnd P π hc) := fun hc h' => by
    simpa using injective_hessianEnd_sub P π hc hδ h' (c := 0) (left_mem_Icc.2 hδ.1.le)
  obtain ⟨Bm, hBm, -⟩ := Cylinder.exists_endBasis_hessian P π hα.1.1 hα.1.1 (h0 hα.1.1 hα)
  obtain ⟨Bp, hBp, -⟩ := Cylinder.exists_endBasis_hessian P π hα.1.1 hβ.1.1 (h0 hβ.1.1 hβ)
  obtain ⟨μm, -, hgm⟩ :=
    Cylinder.exists_isEndGap_hessian hα.1.1 hα.1.1 (h0 hα.1.1 hα) hBm
  obtain ⟨μp, -, hgp⟩ :=
    Cylinder.exists_isEndGap_hessian hα.1.1 hβ.1.1 (h0 hβ.1.1 hβ) hBp
  obtain ⟨Cm, κm, hκm, hCm0, hm⟩ :=
    exists_norm_terms_sub_le P π hα.1.1 hα.1.1 h.1 h.2.2.2.1 hcoe hBm
  obtain ⟨Cp, κp, hκp, hCp0, hp⟩ :=
    exists_norm_terms_sub_le P π hα.1.1 hβ.1.1 h.1 h.2.2.2.2 hcoe hBp
  have hflow := isSpectralFlow_neg_index P π hα.1.1 hα hβ h.1 h.2.2.2.1 h.2.2.2.2 hcoe hδ hγ
  refine (hB.hasIndexOne_iff_index hα.1.1 hD rfl
    (Cylinder.isLinearMap_linearizedOperator h.1 Cylinder.sectionsSubmodule_le_smoothPaths)
    (C := max Cm Cp) (lt_min hκm hκp) (fun t ht => ?_) (fun t ht => ?_) hgp hgm).trans
    ⟨fun h1 => by simpa [h1] using hflow, fun hn => by simpa using hflow.unique hn⟩
  · refine (hp t (mem_Ici.2 ht)).trans (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2 ?_)
      (Real.exp_pos _).le (hCp0.trans (le_max_right _ _)))
    rw [abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) ht
  · refine (hm t (mem_Iic.2 ht)).trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_)
      (Real.exp_pos _).le (hCp0.trans (le_max_right _ _)))
    rw [abs_of_nonpos ht, neg_mul_neg]
    exact mul_le_mul_of_nonpos_right (min_le_left _ _) ht

/-- **A trajectory of index one has flow minus one** along any path between its ends. -/
theorem isSpectralFlow_neg_one_of_hasIndexOne (h : IsFlowLine P π α β A)
    (hone : HasIndexOne P π A) {δ : ℝ} (hδ : IsShift P π δ) {γ : ℝ → Form M}
    (hγ : IsPath α β γ) :
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (γ t)) 0 1 (-1) :=
  (hasIndexOne_iff_isSpectralFlow P π hα hβ h hδ hγ).1 hone

/-- **Trajectories of index one join gradings that differ by one**, where a shift exists. -/
theorem grade_eq_add_one_of_hasIndexOne (h : IsFlowLine P π α β A) (hone : HasIndexOne P π A)
    {δ : ℝ} (hδ : IsShift P π δ) {i j : ZMod 8} (hi : IsGrade P π α i) (hj : IsGrade P π β j) :
    i = j + 1 := by
  have hL := isPath_segment hα.1.1 hβ.1.1
  have hn : ∀ᶠ c in 𝓝[>] (0 : ℝ), SpectralFlow.IsSpectralFlow
      (fun t => shiftedHessian P π c ((1 - t) • α + t • β)) 0 1 (-1) := by
    filter_upwards [Ioc_mem_nhdsGT hδ.1] with c hc
    exact isSpectralFlow_neg_one_of_hasIndexOne P π hα hβ h hone
      (isShift_of_le P π hδ hc.1 hc.2) hL
  rw [(existsUnique_isGrade P π hβ.1.1).unique hj (isGrade_add hi hL hn.frequently)]
  simp

end FarTopology.InstantonClosed
