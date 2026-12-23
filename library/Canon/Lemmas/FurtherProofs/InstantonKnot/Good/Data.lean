/-
Auxiliary data of instanton homology exist.
-/
import Canon.Lemmas.TopologicalTheories.Excision.ParallelFrame
import Canon.Lemmas.GaugeAnalysis.Irreducible.Parity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.FloerData
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.Nondegenerate
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.Orientations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Official.GoodPerturbations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.MarkedExistence

/-!
# Auxiliary data exist

A closed connected three-manifold with an oriented frame and a closed curve, which crosses a surface
an odd number of times, has auxiliary data for its instanton homology: charts, a metric and a
perturbation for which critical connections and gradient lines are regular.

## Main result

* `FurtherProofs.InstantonKnot.Marked.exists_orientationData`: the data.
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis
open FarTopology.Excision.ParallelFrame (curvature_eq_zero)
open InstantonFloer.Admissible (FloerData OrientationData)

noncomputable section

namespace FurtherProofs.InstantonKnot.Marked

variable (A : Marked)

/-- Flat connections have no parallel sections. -/
theorem hasNoParallel {B : BifoldAtlas 3 (𝓡 3) A.Y (∅ : Set A.Y)} (hB : B.IsOriented)
    (g : BifoldMetric B) (c : MarkedConnection B univ A.curve)
    (hc : c.form ∈ criticalForms g [] c.spin) : HasNoParallel c.bundle c.form := by
  intro γ hγ h
  exact FlatSection.eq_zero_of_odd (σ := ⟨γ, hγ, h, fun _ _ hx => curvature_eq_zero g _ hc hx⟩) hB
    A.contMDiff_surface A.norm_surface A.regular_surface A.isTransverseCurve A.odd_ncard

/-- **Auxiliary data exist** if the manifold has an oriented frame. -/
theorem exists_orientationData (hA : Nonempty (InstantonFloer.Closed.OrientedFrame A.orientation)) :
    ∃ a : FloerData A.orientation A.curve, Nonempty (OrientationData a) := by
  obtain ⟨e⟩ := hA
  obtain ⟨B, g, hp, ho⟩ := exists_geometry e
  obtain ⟨π, hπ⟩ := exists_forall_isNondegenerate e g hp ho A.isTransverseCurve
    fun c => A.hasNoParallel ho g c
  obtain ⟨c⟩ := Official.nonempty_markedConnection A.orientation A.isTransverseCurve
    fun i => (hp i).1
  obtain ⟨π', -, -, h⟩ := Official.exists_isGoodUpTo_append (K := ∅) e ho (fun i => (hp i).1)
    A.isTransverseCurve (by rw [union_empty]; exact A.isTransverseCurve)
    (List.forall_iff_forall_mem.2 fun _ _ _ _ _ _ => notMem_empty _) c
    (fun α hα => hπ ⟨c.bundle, α, hα.1, c.spin, c.isMarking⟩ hα) 5
  exact ⟨A.floerData hp ho g h, nonempty_orientationData e _⟩

end FurtherProofs.InstantonKnot.Marked
