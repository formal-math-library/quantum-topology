import Canon.Bridge.Proofs.GilmerMasbaum.PetalReflect
import Canon.Lemmas.Links2.Proofs.TemperleyLieb.Category
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.JonesWenzl
import Canon.Published2.TemperleyLieb.Reflection

/-!
# The reflection of Temperley–Lieb diagrams

The proofs reflect combinations of planar matchings in a horizontal line by two maps: one on the
Temperley–Lieb algebra, and one on the combinations of matchings from no points. Both are the
official reflection of diagrams, under the isomorphism of the two Temperley–Lieb categories.

## Main results

* `Published2.Links.TemperleyLieb.algEquiv_reflectLin`: the reflection of the algebra.
* `Published2.Links.TemperleyLieb.homEquiv_reflectHom`: the reflection of matchings from no points.
-/

noncomputable section

open CategoryTheory Canon

namespace Published2.Links.TemperleyLieb

variable {R : Type*} [CommRing R] {δ : R} {n m : ℕ}

/-- The official reflection of the diagram of a planar matching is the diagram of the reflected
matching. -/
theorem reflect_homEquiv_diagram (D : PlanarMatching n m) :
    Published2.TemperleyLieb.reflect δ n m (homEquiv δ n m (TL.diagram δ D)) =
      homEquiv δ m n (TL.diagram δ D.reflect) := by
  rw [homEquiv_diagram, homEquiv_diagram, matchingEquiv_reflect]
  exact Finsupp.mapDomain_single

/-- For every loop value and every number of strands, the reflection of the Temperley–Lieb algebra
of the proofs is the official reflection. -/
theorem algEquiv_reflectLin (x : TemperleyLieb δ n) : algEquiv δ n (TL.reflectLin δ n x) =
    Published2.TemperleyLieb.reflect δ n n (algEquiv δ n x) := by
  refine LinearMap.congr_fun (f := (algEquiv δ n).toLinearMap.comp (TL.reflectLin δ n))
    (g := (Published2.TemperleyLieb.reflect δ n n).comp (algEquiv δ n).toLinearMap)
    (TL.linearMap_ext_diagram fun D => ?_) x
  exact (congrArg (algEquiv δ n) (TL.reflectLin_diagram D)).trans (reflect_homEquiv_diagram D).symm

/-- For every loop value and every number of points, the reflection of the combinations of matchings
from no points is the official reflection. -/
theorem homEquiv_reflectHom (x : TLCat.of δ 0 ⟶ TLCat.of δ n) :
    homEquiv δ n 0 (TL.reflectHom δ n x) =
      Published2.TemperleyLieb.reflect δ 0 n (homEquiv δ 0 n x) := by
  refine LinearMap.congr_fun (f := (homEquiv δ n 0).toLinearMap.comp (TL.reflectHom δ n))
    (g := (Published2.TemperleyLieb.reflect δ 0 n).comp (homEquiv δ 0 n).toLinearMap)
    ((TL.basis δ 0 n).ext fun D => ?_) x
  rw [TL.basis_apply]
  exact (congrArg (homEquiv δ n 0) (TL.reflectHom_diagram δ D)).trans
    (reflect_homEquiv_diagram D).symm

end Published2.Links.TemperleyLieb
