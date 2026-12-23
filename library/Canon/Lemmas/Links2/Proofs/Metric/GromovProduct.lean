import Canon.Lemmas.Geometry.Metric.HypConvex.Projection
import Canon.Published3.Geometry.GromovProduct

/-!
# The Gromov product

The Gromov product in the proofs about hyperbolic convexity is the official one, in all metric
spaces.

## Main statements

* `Published2.Links.Metric.hypConvexProduct_eq_gromovProduct`
-/

namespace Published2.Links.Metric

/-- The two Gromov products agree for all points of a metric space. -/
theorem hypConvexProduct_eq_gromovProduct {X : Type*} [MetricSpace X] (w x y : X) :
    HypConvex.product w x y = Published3.gromovProduct w x y :=
  rfl

end Published2.Links.Metric
