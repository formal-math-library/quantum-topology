/-
The index along a path of connections between critical points is minus the flow of the shifted
Hessians.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.EndTerms
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ComplexEnd
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.RegularKernel
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.Grade
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.CompactFlowBridge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.IndexCompletion

/-!
# Index and flow

Let the connections `A t` approach the irreducible critical points `α` and `β` exponentially.  The
index on bounded paths in the completion of the operator `d/dt - L_{A t}` is minus the spectral
flow from `α` to `β` of the Hessians less a shift.

## Main results

* `FarTopology.InstantonClosed.isSpectralFlow_neg_index`: the flow.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  (P : PerturbationFamily e) (π : P.Element) {A₀ α β : Form M} (hA₀ : IsConnection A₀)
  (hα : α ∈ criticalSet P π ∧ IsIrreducible e α) (hβ : β ∈ criticalSet P π ∧ IsIrreducible e β)
  {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))

include hα hβ hA

/-- **The index is minus the flow** of the shifted Hessians along any path between the ends. -/
theorem isSpectralFlow_neg_index (hm : IsExpSmall e (Iic 0) fun t => (0, A t - α))
    (hp : IsExpSmall e (Ici 0) fun t => (0, A t - β))
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : ∀ t (u : PairFields e), B t (u : Completion (PairFields e)) =
      ((extendedHessianEnd hA₀ u - hessianEnd P π (hA t) u : PairFields e) :
        Completion (PairFields e)))
    {δ : ℝ} (hδ : IsShift P π δ) {γ : ℝ → Form M} (hγ : IsPath α β γ) :
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (γ t)) 0 1
      (-Cylinder.index Cylinder.toCompletion
        (-(Cylinder.toCompletion ∘ₗ extendedHessianEnd hA₀)) B) := by
  have hJ : ∀ {c : Form M} (hc : IsConnection c), ∃ L : Completion (PairFields e) →L[ℝ]
      Completion (PairFields e), ∀ u : PairFields e, L (u : Completion (PairFields e)) =
        ((extendedHessianEnd hA₀ u - hessianEnd P π hc u : PairFields e) :
          Completion (PairFields e)) := fun hc => by
    obtain ⟨C, hC⟩ := Cylinder.exists_norm_hessianEnd_sub_le P π hc hA₀
    refine ⟨(LinearMap.mkContinuousOfExistsBound (extendedHessianEnd hA₀ - hessianEnd P π hc)
      ⟨C, fun u => ?_⟩).completion, fun u => by simp⟩
    rw [LinearMap.sub_apply, norm_sub_rev]
    exact hC u
  obtain ⟨Bm, hBm⟩ := hJ hα.1.1
  obtain ⟨Bp, hBp⟩ := hJ hβ.1.1
  have h0 : ∀ {c : Form M} (hc : IsConnection c), c ∈ criticalSet P π ∧ IsIrreducible e c →
      Function.Injective (hessianEnd P π hc) := fun hc h => by
    simpa using injective_hessianEnd_sub P π hc hδ h (c := 0) (left_mem_Icc.2 hδ.1.le)
  obtain ⟨D, K, hDc, hDs, hDi, hDT, hKs, hK, hind⟩ :=
    Cylinder.exists_index_eq_neg_segmentFlow (solvableOperator_hessianEnd P π hα.1.1)
      (h0 hα.1.1 hα) (solvableOperator_hessianEnd P π hβ.1.1) (h0 hβ.1.1 hβ)
      (isSymmetric_extendedHessianEnd hA₀) (i := Cylinder.toCompletion) (fun _ => rfl) hBm hBp
      (tendsto_terms_of_isExpSmall P π hA₀ hα.1.1 hA (Iic_mem_atBot 0) tendsto_abs_atBot_atTop hm
        hB hBm)
      (tendsto_terms_of_isExpSmall P π hA₀ hβ.1.1 hA (Ici_mem_atTop 0) tendsto_abs_atTop_atTop hp
        hB hBp)
  rw [hind, neg_neg]
  exact isSpectralFlow_shiftedHessian_segmentFlow P π hα.1.1 hβ.1.1 hγ hδ.1.le
    (fun c hc => injective_hessianEnd_sub P π hα.1.1 hδ hα hc)
    (fun c hc => injective_hessianEnd_sub P π hβ.1.1 hδ hβ hc) hDc hDs hDi hDT hKs hK

end FarTopology.InstantonClosed
