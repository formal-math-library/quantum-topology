/-
A set with interior points marks no connection.
-/
import Canon.InstantonFloer.Admissible.Orientation
import Canon.Lemmas.GaugeAnalysis.Marking.Sections
import Canon.Lemmas.GaugeAnalysis.MarkedExamples.Compatible
import Canon.Lemmas.GaugeAnalysis.MarkedExamples.Monodromy

/-!
# Sets with interior points mark no connection

A marking by a set has monodromy `-1` around it, so it does not extend across the points of the
set.  Over a small piece of a chart every bundle has a lift, and so a set with interior points marks
no connection.  In particular a manifold with points that is marked by all of itself has no
generators, whatever the metric and the perturbation.

## Main results

* `InstantonFloer.Admissible.isEmpty_markedConnection_of_isOpen`: sets with interior points.
* `InstantonFloer.Admissible.FloerData.isEmpty_criticalClass_univ`: no generators.
-/

open scoped Manifold ContDiff Topology
open Set InstantonWeb GaugeAnalysis.Marking GaugeAnalysis.MarkedExamples

namespace InstantonFloer.Admissible

section General

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- **A set with interior points marks no connection.** -/
theorem isEmpty_markedConnection_of_isOpen (A : BifoldAtlas n I M (∅ : Set M)) {O w : Set M}
    (hO : IsOpen O) (hne : O.Nonempty) (hw : O ⊆ w) : IsEmpty (MarkedConnection A univ w) := by
  refine ⟨fun c => ?_⟩
  obtain ⟨m, hm⟩ := hne
  obtain ⟨i, x, hx, rfl⟩ := A.exists_chart m
  obtain ⟨-, -, -, -, W, hW, hinj, -⟩ := exists_injOn_chartSection i hx
  obtain ⟨W', hW', hW'o, hxW'⟩ := mem_nhds_iff.1 hW
  have hD : IsOpen (W' ∩ (A.domain i ∩ A.chart i ⁻¹' O)) :=
    hW'o.inter ((A.continuousOn_chart i).isOpen_inter_preimage (A.isOpen_domain i) hO)
  refine not_isMarking_of_interior (A.isOpen_image i _ hD fun y hy => hy.2.1)
    (mem_image_of_mem _ ⟨hxW', hx, hm⟩) ?_
    (pieceLift c.bundle i hD (fun y hy => isRegularPoint_of_mem_domain hy.2.1)
      (hinj.mono fun y hy => hW' hy.1)) c.isMarking
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨⟨hw hy.2.2, trivial⟩, notMem_empty _⟩

end General

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}

/-- Marked by all of itself a manifold with points has no generators. -/
theorem FloerData.isEmpty_criticalClass_univ [Nonempty M] (a : FloerData o (univ : Set M)) :
    IsEmpty a.CriticalClass := by
  have := isEmpty_markedConnection_of_isOpen a.atlas isOpen_univ univ_nonempty Subset.rfl
  exact ⟨fun x => this.elim x.out.1⟩

end InstantonFloer.Admissible
