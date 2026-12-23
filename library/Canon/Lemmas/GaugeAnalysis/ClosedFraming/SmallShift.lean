/-
The spectral flow of the Hessians less a small positive number.
-/
import Canon.Lemmas.Gauge.TwistedSignature.MetricChange.Flow
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PathFlow
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ShiftFlow

/-!
# The flow of the Hessians after a small shift

Along a path of connections the operators `L - δ` have the same flow for all small positive numbers
`δ`, also if `L` has a kernel at an end of the path: the flow of `L`, less the change of the kernel.

## Main results

* `FarTopology.InstantonClosed.eventually_isSpectralFlow_shiftedHessian`: the flow for small shifts
  from the flow of the Hessians themselves.
* `FarTopology.InstantonClosed.exists_eventually_isSpectralFlow`: all small shifts have one flow.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)
  (π : P.Element)

namespace FarTopology.InstantonClosed

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] in
/-- The segment between two connections is a path. -/
theorem isPath_segment {A A' : Form M} (hA : IsConnection A) (hA' : IsConnection A') :
    IsPath A A' fun t => (1 - t) • A + t • A' := by
  refine ⟨by simp, by simp, fun t => (hA.smul _).add (hA'.smul _), fun a => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply]
  exact ((contMDiff_const.sub contMDiff_fst).smul ((hA a).1.comp contMDiff_snd)).add
    (contMDiff_fst.smul ((hA' a).1.comp contMDiff_snd))

variable [CompactSpace M] [T2Space M]

/-- The flow of `L - δ` for small positive `δ` from the flow of `L`, which counts an eigenvalue
zero as non-negative. -/
theorem eventually_isSpectralFlow_shiftedHessian {A A' : Form M} {B : ℝ → Form M}
    (hB : IsPath A A' B) {m : ℤ}
    (hm : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π 0 (B t)) 0 1 m) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1
        (m - ((SpectralFlow.eigenCount (shiftedHessian P π 0 A') {0} : ℤ) -
          SpectralFlow.eigenCount (shiftedHessian P π 0 A) {0})) := by
  set T : ℝ → End ℝ (PairFields e) := fun t => shiftedEnd P π 0 (hB.2.2.1 t)
  have hreg : ∀ t ∈ Icc (0 : ℝ) 1, SpectralFlow.RegularOperator (T t) := fun t _ =>
    regularOperator_shiftedEnd P π 0 _
  have hcont : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] t,
      ∀ v, ‖T s v - T t v‖ ≤ ε * (‖v‖ + ‖T t v‖) := fun t _ ε hε =>
    (eventually_norm_shiftedEnd_sub_le P π 0 hB.2.2.1 (continuous_of_isPath hB) t hε).filter_mono
      nhdsWithin_le_nhds
  have hspace : ∀ t μ, SpectralFlow.eigenspace (shiftedHessian P π 0 (B t)) μ =
      (SpectralFlow.eigenspace ((T t).toPMap ⊤) μ).map toPair := fun t μ =>
    eigenspace_shiftedHessian P π 0 (hB.2.2.1 t) μ
  have hcount : ∀ t, SpectralFlow.eigenCount (shiftedHessian P π 0 (B t)) {0} =
      SpectralFlow.eigenCount ((T t).toPMap ⊤) {0} := fun t =>
    SpectralFlow.eigenCount_eq_of_forall_eigenspace toPair toPair_injective fun μ _ => hspace t μ
  obtain ⟨m', hm'⟩ := SpectralFlow.exists_isSpectralFlow_of_regularOperator zero_le_one
    (LinearMap.id (R := ℝ) (M := PairFields e)) Function.injective_id
    (D := fun t => (T t).toPMap ⊤) (fun t _ μ => (Submodule.map_id _).symm) hreg hcont
  obtain rfl : m' = m :=
    (hm'.of_eigenspace_eq_map_injective toPair toPair_injective hspace).unique hm
  have h0 := hcount 0
  have h1 := hcount 1
  rw [hB.1] at h0
  rw [hB.2.1] at h1
  rw [h0, h1]
  refine (eventually_isSpectralFlow_sub_smul zero_le_one hreg hcont hm').mono fun c hc => ?_
  refine hc.of_eigenspace_eq_map_injective toPair toPair_injective fun t μ => ?_
  refine (eigenspace_shiftedHessian P π c (hB.2.2.1 t) μ).trans ?_
  simp [T, shiftedEnd]

/-- Along every path the flow of `L - δ` is the same for all small positive `δ`. -/
theorem exists_eventually_isSpectralFlow {A A' : Form M} {B : ℝ → Form M} (hB : IsPath A A' B) :
    ∃ n : ℤ, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n := by
  obtain ⟨m, hm⟩ := exists_isSpectralFlow_shiftedHessian P π 0 hB
  exact ⟨_, eventually_isSpectralFlow_shiftedHessian P π hB hm⟩

end FarTopology.InstantonClosed

end
