/-
Solutions of the evolution equation for moving perturbations that agree at one time.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldDistance
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.GaugeFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.FlowUnique
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.LinearUnique

/-!
# Solutions for moving perturbations that agree at one time

The flow lines of `eq_of_flow` may also be perturbed by one-forms and spinors that change in time.

## Main result

* `FurtherProofs.MonopoleKnot.IsFlowOn.eq_of_eq`: solutions that agree at one time are equal.
-/

open Filter Manifold MeasureTheory MonopoleFloer SeibergWitten Set
open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **Solutions of the evolution equation** for a perturbation that changes in time are equal if
they agree at one time. -/
theorem IsFlowOn.eq_of_eq {p z z' : ℝ → MonopoleFloer.Field Y}
    (hz : IsFlowOn he u (fun t _ => p t) univ z) (hz' : IsFlowOn he u (fun t _ => p t) univ z')
    {t₀ : ℝ} (h0 : z t₀ = z' t₀) : z = z' := by
  refine sub_eq_zero.1 (eq_zero_of_fieldNorm_timeDeriv_le (he := he) hu hu0 (w := z - z')
    ⟨hz.1.1.sub hz'.1.1, hz.1.2.sub hz'.1.2⟩ (fun t => ?_) (sub_eq_zero.2 h0))
  obtain ⟨C, hC⟩ := exists_fieldNorm_quadraticPart_sub_le (he := he) hu hu0 hz'.1 hz.1 t
  refine ⟨C, hC.mono fun s hs => ?_⟩
  have h1 : timeDeriv 1 (z - z') s = timeDeriv 1 z s - timeDeriv 1 z' s := by
    have h2 := hasDerivAt_timeDeriv hz.1 s
    have h3 := hasDerivAt_timeDeriv hz'.1 s
    rw [timeDeriv_one]
    exact Prod.ext (funext fun y => ((h2 y).1.sub (h3 y).1).deriv)
      (funext fun y => ((h2 y).2.sub (h3 y).2).deriv)
  have h2 := gradient_sub (he := he) (u := u) (isSmoothField_slice hz.1 s)
    (isSmoothField_slice hz'.1 s)
  have h3 : timeDeriv 1 (z - z') s + fieldDerivative (gradient he u fun _ => 0) ![(z - z') s] 0 =
      quadraticPart he u (z' s) - quadraticPart he u (z s) := by
    rw [Pi.sub_apply, h1, hz.2 s (mem_univ s), hz'.2 s (mem_univ s), gradient_eq_add he u _ (z s),
      gradient_eq_add he u _ (z' s), eq_sub_of_add_eq h2.symm]
    abel
  rwa [h3, Pi.sub_apply, fieldNorm_sub_comm he (isSmoothField_slice hz.1 s)
    (isSmoothField_slice hz'.1 s)]

end FurtherProofs.MonopoleKnot
