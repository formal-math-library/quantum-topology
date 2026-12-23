import Canon.Lemmas.Links2.Proofs.FactorizationHomology.PointFamily
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.Subfamily

/-!
# Selecting framed points on the surface of a gluing pattern

The proofs select points of a family of framed points on the surface of a gluing pattern.  In the
official configurations of framed points of the surface this keeps the selected points.

## Main result

* `Published2.Links.FactorizationHomology.pointFamilyHomeomorph_subfamily`
-/

open scoped Manifold

namespace Published2.Links.FactorizationHomology

attribute [local instance] surfaceCharts isManifold_surface

variable {n : ℕ} (P : Canon.GluingPattern n) {r r' : ℕ} {σ : Fin r' → Fin r}
  (hσ : Function.Injective σ)

/-- **Selecting framed points.** When families of framed points on the surface of a gluing pattern
are read as official configurations of framed points, the selection for an injective map `σ` is the
configuration whose `j`-th framed point is the one with the number `σ j`. -/
theorem pointFamilyHomeomorph_subfamily (c : P.PointFamily r) (j : Fin r') :
    (pointFamilyHomeomorph P r' (P.subfamily σ hσ c)).1 j = (pointFamilyHomeomorph P r c).1 (σ j) :=
  rfl

end Published2.Links.FactorizationHomology
