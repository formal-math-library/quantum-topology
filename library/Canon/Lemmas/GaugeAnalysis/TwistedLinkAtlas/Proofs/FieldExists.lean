/-
Orbifold fields of twisted links.
-/
import Canon.Lemmas.InstantonFloer.Closed.Proofs.FrameExists
import Canon.Lemmas.GaugeAnalysis.TwistedLinkAtlas.Field

/-!
# Every twisted link has an orbifold field

A closed oriented three-manifold has a frame, so the bifold of a twisted link has a metric with a
field of length one.

## Main results

* `GaugeAnalysis.TwistedLinkAtlas.exists_positiveAtlas_field`: the atlas, a metric and a field.
-/

open scoped Manifold ContDiff
open InstantonWeb
open FarTopology.Excision

namespace GaugeAnalysis.TwistedLinkAtlas

/-- Every twisted link has a positive orbifold structure with convex chart domains, a metric and,
for every metric, a field of length one. -/
theorem exists_positiveAtlas_field (X : TwistedLink) :
    ∃ P : PositiveAtlas X.orientation X.link,
      (∀ i, Convex (E := EuclideanSpace ℝ (Fin 3)) ℝ (P.atlas.domain i)) ∧
        Nonempty (BifoldMetric P.atlas) ∧
          ∀ g : BifoldMetric P.atlas, Nonempty (OrbifoldField g) := by
  obtain ⟨e⟩ := InstantonFloer.Closed.nonempty_orientedFrame_of_compactSpace X.orientation
  obtain ⟨A, hA, hA', hconv, hm, hfield⟩ :=
    exists_bifold_field X.orientation X.isSmoothLink e.isFrame
  exact ⟨⟨A, hA, hA'⟩, hconv, hm, hfield⟩

end GaugeAnalysis.TwistedLinkAtlas
