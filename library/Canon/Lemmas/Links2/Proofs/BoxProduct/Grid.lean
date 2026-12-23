import Canon.Published2.BoxProduct
import Canon.TangleGeneral.Local.Proofs.Basic

/-!
# Box products of simplicial sets

The proofs have the external product of `N` simplicial sets as a diagram of simplicial sets whose
levels are constant, and the union of its sides along subcomplexes as a subdiagram. The official box
product is a diagram of sets. The first diagram consists of the constant simplicial sets on the
levels of the second, with the same sides.

## Main results

* `Published2.Links.BoxProduct.gridProduct_eq`: the external product is the box product, read as a
  diagram of discrete simplicial sets.
* `Published2.Links.BoxProduct.gridSides_toDiagram_eq`: the sides are the same.
-/

open CategoryTheory
open TangleGeneral.Local (gridProduct gridSides)
open Published2.BoxProduct (boxProduct sides)

namespace Published2.Links.BoxProduct

variable {N : ℕ}

/-- **The box product.** The external product of simplicial sets of the proofs consists of the
constant simplicial sets on the levels of the official box product. -/
theorem gridProduct_eq (S : Fin N → SSet.{0}) :
    gridProduct S = boxProduct S ⋙ Functor.const SimplexCategoryᵒᵖ :=
  rfl

variable {S : Fin N → SSet.{0}} (A : ∀ i, (S i).Subcomplex)

/-- **The sides of a box product.** A simplex of the external product of the proofs belongs to the
union of the sides exactly if it belongs to the sides of the official box product. -/
theorem mem_gridSides_iff {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : ((gridProduct S).obj K).obj l) : (gridSides A).Mem z ↔ z ∈ (sides A).obj K :=
  Iff.rfl

/-- The diagram of the sides of the proofs consists of the constant simplicial sets on the levels of
the sides of the official box product. -/
theorem gridSides_toDiagram_eq :
    (gridSides A).toDiagram = (sides A).toFunctor ⋙ Functor.const SimplexCategoryᵒᵖ :=
  rfl

/-- The inclusions of the sides are the same. -/
theorem gridSides_ι_eq :
    (gridSides A).ι = Functor.whiskerRight (sides A).ι (Functor.const SimplexCategoryᵒᵖ) :=
  rfl

end Published2.Links.BoxProduct
