/-
The flows of the fibre classes for every metric.
-/
import Canon.Lemmas.Gauge.SeifertLeadingTerm.FlowTransfer
import Canon.Lemmas.Gauge.TwistedSignature.MetricIndependence

/-!
# The flows of the fibre classes for every metric

When no flat connection has first cohomology the spectral flow of a flat connection does not
depend on the metric, so the value of one connection in each class, for one metric, is the value
of all of them for every metric.

## Main results

* `Manifold3.SeifertBlocks.IsPresentation.flow_modEq_flowValue_of_subsingleton`: the values.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Gauge Gauge.SeifertLeadingTerm

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.SeifertBlocks.IsPresentation

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ} {B : SeifertBlocks o α β a b}
  {x₀ : M} {h : FundamentalGroup M x₀} {x : Fin 3 → FundamentalGroup M x₀}

/-- **The values of all fibre classes for every metric.** -/
theorem flow_modEq_flowValue_of_subsingleton (P : B.IsPresentation x₀ h x) (hβ : ∀ i, 0 < β i)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (hH1 : ∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ), A.IsFlat →
      Subsingleton (A.twistedCohomology 1))
    (hvalue : ∀ d ∈ classes (fun i => (β i).toNat) (fun i => -α i),
      ∃ (g₀ : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
          (fun x : M => TangentSpace (𝓡 3) x))
        (A₀ : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (j₀ : ZMod 8),
        A₀.IsFlat ∧ A₀.IsIrreducible ∧ B.HasFibreData A₀ d ∧ IsSpectralFlow g₀ o A₀ j₀ ∧
          (j₀.val : ℤ) ≡ flowValue (fun i => (β i).toNat) (fun i => -α i) d [ZMOD 4])
    {A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)} (hA : A.IsFlat)
    {d : ℕ × (Fin 3 → ℕ)} (hd : d ∈ classes (fun i => (β i).toNat) (fun i => -α i))
    (hAd : B.HasFibreData A d) {i : ZMod 8} (hi : IsSpectralFlow g o A i) :
    (i.val : ℤ) ≡ flowValue (fun i => (β i).toNat) (fun i => -α i) d [ZMOD 4] :=
  P.flow_modEq_flowValue hβ g
    (fun _g₀ A hA _ _j₀ _j hj₀ hj => congrArg _ <| (IsSpectralFlow.eq_of_metric hA (hH1 A hA)
      (hH1 _ (isFlat_zero_smul A)) hj₀ hj).symm)
    hvalue hA hd hAd hi

end Manifold3.SeifertBlocks.IsPresentation

end
