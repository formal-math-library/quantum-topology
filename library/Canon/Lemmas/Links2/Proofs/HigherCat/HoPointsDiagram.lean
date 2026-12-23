import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.UnitEnds
import Canon.HigherCat.HoMonoidal
import Canon.Lemmas.Links2.Proofs.HigherCat.HoPointMap

/-!
# The homotopy categories of a diagram of Segal spaces

A diagram `K` over `Γ` of Segal spaces has a diagram of homotopy categories. The proofs form it on
the points of the values (`BraidedDualizability.hoPointsOf`), and the official one,
`HigherCat.hoDiagram`, has categories given by generators and relations. The two diagrams are
isomorphic.

## Main definitions

* `Published2.Links.HigherCat.hoDiagramHom`: the map from the official diagram.

## Main results

* `Published2.Links.HigherCat.hoDiagramHom_isEquivalence`: it consists of isomorphisms of
  categories.
-/

universe u

open CategoryTheory BraidedDualizability
open _root_.HigherCat _root_.HigherCat.NUpleSimplicialSpace

noncomputable section

namespace Published2.Links.HigherCat

variable (K : SegalGamma ⥤ SimplicialObject SSet.{u}) (h : ∀ p, IsSegalSpace (K.obj p))

/-- The map from the official diagram of homotopy categories of a diagram of Segal spaces to the one
of the proofs: it keeps the points, and it sends the class of an arrow to its path component. -/
def hoDiagramHom : hoDiagram (K ⋙ ofSimplicial) ⟶ hoPointsOf K h where
  app p := (toHoPoint (h p)).toCatHom
  naturality _ _ f := Cat.Hom.ext (hoCatMap_comp_toHoPoint (h _) (h _) (K.map f))

/-- **The diagrams of homotopy categories agree**: for every diagram of Segal spaces the map
`hoDiagramHom` is, at each object of `Γ`, a bijection on objects, full and faithful. -/
theorem hoDiagramHom_isEquivalence (p : SegalGamma) :
    ((hoDiagramHom K h).app p).toFunctor.IsEquivalence ∧
      Function.Bijective ((hoDiagramHom K h).app p).toFunctor.obj :=
  toHoPoint_isEquivalence (h p)

end Published2.Links.HigherCat

end
