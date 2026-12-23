import Canon.Lemmas.Links2.Proofs.TemperleyLieb.Category
import Canon.Published2.TemperleyLieb.HomBasis

/-!
# The morphism of a diagram

The proofs take a planar matching as a morphism of the Temperley–Lieb category, with coefficient
one. Officially these morphisms are a basis of the morphisms between two numbers of points.

## Main results

* `homEquiv_diagram_eq_homBasis`: the morphism of a matching is the official basis vector of its
  diagram.
-/

namespace Published2.Links.TemperleyLieb

open Canon

universe u

/-- The morphism of a planar matching is the official morphism of its diagram, for all numbers of
points, all rings and all loop values. -/
theorem homEquiv_diagram_eq_homBasis {R : Type u} [CommRing R] {δ : R} {n m : ℕ}
    (D : PlanarMatching n m) :
    homEquiv δ n m (TL.diagram δ D) =
      Published2.TemperleyLieb.homBasis R δ n m (matchingEquiv n m D) :=
  (homEquiv_diagram D).trans (congrFun Finsupp.coe_basisSingleOne _).symm

end Published2.Links.TemperleyLieb
