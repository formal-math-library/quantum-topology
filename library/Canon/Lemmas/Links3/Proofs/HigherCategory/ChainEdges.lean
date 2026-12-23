import Canon.Lemmas.Links3.Proofs.HigherCategory.ChainSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointComposite.Horizontal

/-!
# The edges of a chain of two morphisms

A chain of two morphisms `x ⟶ y ⟶ z` of a multi-simplicial space has a first edge, a second edge
and a long edge.  They are its official restrictions `Published3.SegalSpace.chainSpace.restrict`
along the faces `d_2`, `d_0` and `d_1`.

## Main results

* `Published3.Links.ChainSpace.firstEdge_agreement`
* `Published3.Links.ChainSpace.secondEdge_agreement`
* `Published3.Links.ChainSpace.longEdge_agreement`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open Canon.MultiSimplicialSpace (firstEdge secondEdge longEdge)

namespace Published3.Links.ChainSpace

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)} (x y z : X.Obj)

/-- **The first edge** of a chain of two morphisms is its restriction along the face `d_2`. -/
theorem firstEdge_agreement :
    firstEdge x y z ≫ (MappingSpace.homIso x y).hom =
      (chainSpaceIso ![x, y, z]).hom ≫
        SegalSpace.chainSpace.restrict (SimplexCategory.δ (2 : Fin 3)) (y := ![x, y])
          (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) :=
  chainArrow_agreement (SimplexCategory.δ (2 : Fin 3)) ![x, y, z]

/-- **The second edge** of a chain of two morphisms is its restriction along the face `d_0`. -/
theorem secondEdge_agreement :
    secondEdge x y z ≫ (MappingSpace.homIso y z).hom =
      (chainSpaceIso ![x, y, z]).hom ≫
        SegalSpace.chainSpace.restrict (SimplexCategory.δ (0 : Fin 3)) (y := ![y, z])
          (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) :=
  chainArrow_agreement (SimplexCategory.δ (0 : Fin 3)) ![x, y, z]

/-- **The long edge** of a chain of two morphisms is its restriction along the face `d_1`. -/
theorem longEdge_agreement :
    longEdge x y z ≫ (MappingSpace.homIso x z).hom =
      (chainSpaceIso ![x, y, z]).hom ≫
        SegalSpace.chainSpace.restrict (SimplexCategory.δ (1 : Fin 3)) (y := ![x, z])
          (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) :=
  chainArrow_agreement (SimplexCategory.δ (1 : Fin 3)) ![x, y, z]

end Published3.Links.ChainSpace
