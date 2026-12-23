/-
The value of the spectral flow for one representative of each class on Seifert blocks.
-/
import Canon.Lemmas.Gauge.SeifertFlow.Configurations.FlatConfiguration
import Canon.Lemmas.Gauge.SeifertFlow.FlowValue
import Canon.Lemmas.Gauge.SeifertLeadingTerm.Classification
import Canon.Lemmas.Gauge.TwistedSignature.KernelVanishing

/-!
# The value of the flow for one representative of each class

If the segments of the chain cost what they should, every class on Seifert blocks has an
irreducible flat connection whose flow at one metric is congruent to the value of the class
modulo four.

## Main results

* `Manifold3.SeifertBlocks.IsPresentation.exists_flow_modEq_flowValue`: the values.
-/

open MeasureTheory Filter Topology Gauge Gauge.SeifertLeadingTerm Gauge.SeifertFlow
open scoped Manifold ContDiff Quaternion Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.SeifertBlocks.IsPresentation

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ} {B : SeifertBlocks o α β a b}
  {x₀ : M} {h : FundamentalGroup M x₀} {x : Fin 3 → FundamentalGroup M x₀}

/-- **The value of the flow for one representative of each class.** If no flat connection has
first cohomology and the segments of the chain of every flat irreducible connection of a class
cost what they should, each class has such a connection whose flow at one metric is congruent
modulo four to the value of the class. -/
theorem exists_flow_modEq_flowValue (P : B.IsPresentation x₀ h x) (hβ : ∀ i, 1 ≤ β i)
    (hH1 : ∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ), A.IsFlat →
      Subsingleton (A.twistedCohomology 1))
    (hseg : ∀ (d : ℕ × (Fin 3 → ℕ)), d ∈ classes (fun i => (β i).toNat) (fun i => -α i) →
      ∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ), A.IsFlat →
      A.IsIrreducible → B.HasFibreData A d →
      SegmentFlows B (𝓝[>] (0 : ℝ))
        (fun ε => pairRealisation (stretchMetric B hβ ε) o MatrixValues)
        (connectionMatrixForm A) (fun i => d.2 i / 2) d.1)
    {d : ℕ × (Fin 3 → ℕ)} (hd : d ∈ classes (fun i => (β i).toNat) (fun i => -α i)) :
    ∃ (g₀ : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x))
      (A₀ : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (j₀ : ZMod 8),
      A₀.IsFlat ∧ A₀.IsIrreducible ∧ B.HasFibreData A₀ d ∧ IsSpectralFlow g₀ o A₀ j₀ ∧
        (j₀.val : ℤ) ≡ flowValue (fun i => (β i).toNat) (fun i => -α i) d [ZMOD 4] := by
  obtain ⟨A, hA, hi, hdA⟩ := P.exists_connection (fun i => hβ i) hd
  obtain ⟨-, hv, -⟩ := Gauge.SeifertLeadingTerm.mem_classes.1 hd
  have hu : ∀ i, d.2 i = 2 * (d.2 i / 2) + d.1 := fun i => by
    have := (hv i).2.2
    omega
  obtain ⟨G, D, hG, hD, hread⟩ := exists_isFibreConstant_flat B hβ hA hu hdA
  obtain ⟨g₀, j₀, hj, hval⟩ := exists_metric_flow_modEq B hβ hd hu hG hD hread rfl
    (fun g => eigenCount_oddSignatureOperator_zero g o hA hi (hH1 A hA))
    (hseg d hd A hA hi hdA)
  exact ⟨g₀, A, j₀, hA, hi, hdA, hj, hval⟩

end Manifold3.SeifertBlocks.IsPresentation

end
