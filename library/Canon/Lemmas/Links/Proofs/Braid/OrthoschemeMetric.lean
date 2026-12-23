import Canon.Lemmas.Braid.OrthoschemeComplex.LocalToGlobal

/-!
# The orthoscheme complex of the braid group as a metric space

The orthoscheme metric of the complex `Braid.OrthoschemeComplex n` is defined with values in
`[0, ∞]`, as the structure `Braid.OrthoschemeComplex.instPseudoEMetricSpace`. Its values are finite
and different points have positive distance, so it comes from a metric space, which is
`Braid.OrthoschemeComplex.metricSpace n`.

## Main results

* `Published.Links.OrthoschemeMetric.eq_metricSpace_iff`: the metric space is the only one with the
  orthoscheme metric as its extended metric.
-/

namespace Published.Links.OrthoschemeMetric

open Braid OrthoschemeComplex

variable {n : ℕ}

/-- **The orthoscheme metric as a metric space.** The extended metric of the metric space
`Braid.OrthoschemeComplex.metricSpace n` is the orthoscheme metric
`Braid.OrthoschemeComplex.instPseudoEMetricSpace`, and no other metric space on the points of the
complex has this extended metric. -/
theorem eq_metricSpace_iff {m : MetricSpace (OrthoschemeComplex n)} :
    m = metricSpace n ↔
      m.toPseudoMetricSpace.toPseudoEMetricSpace = instPseudoEMetricSpace := by
  refine ⟨fun h => h ▸ rfl, fun h => MetricSpace.ext (Dist.ext (funext₂ fun p q => ?_))⟩
  have key (d : MetricSpace (OrthoschemeComplex n)) :
      d.dist p q = (d.toPseudoMetricSpace.toPseudoEMetricSpace.edist p q).toReal :=
    dist_edist p q
  exact ((key m).trans (by rw [h])).trans (key (metricSpace n)).symm

end Published.Links.OrthoschemeMetric
