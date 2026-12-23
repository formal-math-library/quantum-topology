/-
Complete hyperbolic structures as complete metrics that are hyperbolic near each point.
-/
import Canon.Lemmas.Hyperbolic.LinkStructure.Complete

/-!
# Complete hyperbolic structures and metrics

A complete hyperbolic structure on a connected space is the same as a complete metric that is
hyperbolic near each point, and its volume is the volume of this metric.

* `Hyperbolic.CompleteStructure.exists_volume_eq_iff_metric`: the comparison.
-/

open Metric MeasureTheory
open scoped ENNReal MeasureTheory

universe u

namespace Hyperbolic

/-- **Complete hyperbolic 3-manifolds.**  A topological space has a complete hyperbolic structure of
volume `v` if and only if it is homeomorphic to a complete connected metric space of volume `v` in
which every point is the centre of a ball isometric to a ball of hyperbolic 3-space.  The volume of
the metric space is its three-dimensional Hausdorff measure. -/
theorem CompleteStructure.exists_volume_eq_iff_metric {X : Type u} [t : TopologicalSpace X]
    {v : ℝ≥0∞} :
    (∃ S : CompleteStructure X, S.volume = v) ↔
      ∃ (Y : Type u) (_ : MetricSpace Y) (_ : MeasurableSpace Y) (_ : BorelSpace Y),
        Nonempty (X ≃ₜ Y) ∧ CompleteSpace Y ∧ ConnectedSpace Y ∧ μHE[3] (Set.univ : Set Y) = v ∧
        ∀ y : Y, ∃ ε : ℝ, 0 < ε ∧ ∃ f : Y → UpperHalfSpace,
          (∀ a ∈ ball y ε, ∀ b ∈ ball y ε, dist (f a) (f b) = dist a b) ∧
            f '' ball y ε = ball (f y) ε := by
  constructor
  · rintro ⟨S, rfl⟩
    have : IsIsometricSMul S.Γ UpperHalfSpace := ⟨fun g => g.1.isometry⟩
    obtain ⟨m, rfl, -, hc, -, hloc⟩ := OrbitMetric.exists_metricSpace_of_homeomorph (G := S.Γ)
      (fun c r => ((S.properlyDiscontinuous c r).preimage Subtype.val_injective.injOn).subset
        fun g hg => ⟨g.2, hg⟩) (fun g p h => Subtype.ext (S.free g g.2 p h)) S.homeomorph
    borelize X
    refine ⟨X, m, inferInstance, inferInstance, ⟨.refl X⟩, hc, S.connectedSpace, ?_, fun y => ?_⟩
    · rw [← hausdorffVolume_eq 3 X]
      exact S.hausdorffVolume_eq_volume (Equiv.refl X) hloc
    · obtain ⟨p, rfl⟩ := S.proj_surj y
      obtain ⟨r, hr, h1, h2⟩ := hloc p
      exact ConeModel.HasSmoothChart.of_image_ball _ p hr h1 h2
  · rintro ⟨Y, _, _, _, ⟨e⟩, _, _, rfl, hY⟩
    obtain ⟨S, hS⟩ := KillingHopf.exists_completeStructure_of_hasSmoothChart Y hY
    refine ⟨S.transport e, ?_⟩
    rw [← hausdorffVolume_eq 3 Y]
    exact (S.hausdorffVolume_eq_volume (Equiv.refl Y) hS).symm

end Hyperbolic
