/-
Segments of metric spaces and geodesic paths.
-/
import Canon.Lemmas.Geometry.Metric.HypConvex.Basic
import Canon.Published2.Metric.Geodesic

/-!
# Segments and geodesic paths

The proofs give a segment of a metric space as a map of the real line of which only the values on
`[0, 1]` matter.  These values are those of an official geodesic path.

## Main results

* `Published2.Links.Metric.isSegment_iff`: segments are geodesic paths.
-/

namespace Published2.Links.Metric

/-- **Segments are geodesic paths**, in every metric space: a map `c` of the real line is a segment
from `p` to `q` in the sense of `HypConvex.IsSegment` exactly when its values on `[0, 1]` are those
of an official geodesic path from `p` to `q`. -/
theorem isSegment_iff {X : Type*} [MetricSpace X] {c : ℝ → X} {p q : X} :
    HypConvex.IsSegment c p q ↔
      ∃ γ : Path p q, (∀ t : unitInterval, γ t = c t) ∧ Published2.Metric.IsGeodesicPath γ := by
  constructor
  · intro h
    exact ⟨⟨⟨fun t => c t, h.continuousOn.comp_continuous continuous_subtype_val Subtype.property⟩,
      h.zero, h.one⟩, fun _ => rfl, fun s t => h.dist_eq s s.2 t t.2⟩
  · rintro ⟨γ, hγ, h⟩
    exact ⟨(hγ 0).symm.trans γ.source, (hγ 1).symm.trans γ.target, fun s hs t ht =>
      (congrArg₂ dist (hγ ⟨s, hs⟩) (hγ ⟨t, ht⟩)).symm.trans (h _ _)⟩

end Published2.Links.Metric
