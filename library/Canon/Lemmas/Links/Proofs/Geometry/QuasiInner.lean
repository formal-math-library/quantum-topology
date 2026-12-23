import Canon.Lemmas.Geometry.CATZero.Radial
import Canon.Published.Geometry.Quasilinearization

/-!
# The product at an origin and the quasilinearization

In a space with scalings from an origin `o` the product `Metric.RadialStructure.inner` of two points
`x` and `y` is the scalar product `Published.Geometry.quasiInner` of the vector from `o` to `x` and
the vector from `o` to `y`.
-/

namespace Published.Links.QuasiInner

/-- The product `Metric.RadialStructure.inner` of two points is the scalar product
`Published.Geometry.quasiInner` of the vectors to them from the origin. -/
theorem inner_eq {X : Type*} [PseudoMetricSpace X] (R : Metric.RadialStructure X) (x y : X) :
    R.inner x y = Geometry.quasiInner R.origin x R.origin y := by
  rw [Metric.RadialStructure.inner, Geometry.quasiInner, dist_self, dist_comm x R.origin]
  ring

end Published.Links.QuasiInner
