import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.Morse
import Canon.Published3.Geometry.GromovProduct

/-!
# Gromov products

The Gromov product with which the stability of quasi-geodesics is proved is the Gromov product
`Published3.gromovProduct`.

## Main result

* `Published3.Links.GromovProduct.product_eq`.
-/

namespace Published3.Links.GromovProduct

/-- **Gromov products.** The two Gromov products of two points at a base point agree in every metric
space. -/
theorem product_eq {X : Type*} [PseudoMetricSpace X] (p x y : X) :
    Metric.FourPoint.product p x y = gromovProduct p x y :=
  rfl

end Published3.Links.GromovProduct
