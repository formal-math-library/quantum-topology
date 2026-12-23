/-
The flow of a loop is eight times the degree.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ShiftedBridge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.LeftFlowDegree

/-!
# The flow of a loop and the degree

The flow of the shifted Hessians along a path from a connection to its transform by a gauge
transformation is eight times the degree of the transformation: it is twice the flow of the left
multiplication, and that is four times the degree.

## Main results

* `FarTopology.InstantonClosed.exists_isSpectralFlow_eq_gaugeDegree`: the flow of a loop.
-/

open Set InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **The flow of a loop is eight times the degree.** -/
theorem exists_isSpectralFlow_eq_gaugeDegree (e : OrientedFrame o) (P : PerturbationFamily e)
    (π : P.Element) (δ : ℝ) {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {A : Form M} {B : ℝ → Form M}
    (hB : IsPath A (gaugeTransform e g A) B) :
    ∃ n : ℤ, SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n ∧
      (n : ℝ) = 8 * gaugeDegree e g := by
  obtain ⟨n, hn, rfl⟩ := exists_isSpectralFlow_loop_eq_leftFlow P π δ hg hB
  refine ⟨_, hn, ?_⟩
  push_cast
  rw [leftFlow_eq_mul_gaugeDegree e hg]
  ring

end FarTopology.InstantonClosed
