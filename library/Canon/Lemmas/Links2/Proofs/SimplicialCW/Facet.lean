/-
The facets of simplicial cells are the faces of the semi-simplicial set of the triangulation.
-/
import Canon.AlgebraicTopology.SimplicialSpace.SemiSegal
import Canon.Lemmas.Links2.Proofs.SimplicialCW.SimplicialCells
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SimplicialFundamentalCycle

/-!
# The facets of simplicial cells

In a CW complex whose cells are simplices, the proofs call the cell on the facet of a cell `a`
opposite to its vertex in the position `i` the facet `hs.facet a i`.  The cells are the simplices of
a Δ-complex, and its semi-simplicial set has the face maps
`CategoryTheory.SemiSimplicialObject.δ`.  They are the facets of the proofs.

## Main result

* `Published2.Links.SimplicialCW.facet_eq_δ`
-/

open Set Topology RelCWComplex CategoryTheory

namespace Published2.Links.SimplicialCW

variable {V X : Type} [Fintype V] [LinearOrder V] [TopologicalSpace X] [CWSpace X] {h : X → V → ℝ}
  {face : ∀ n, Canon.Cell X n → Finset V} (hs : Canon.IsSimplicialCells h face) {n : ℕ}

/-- A cell is determined by its singular simplex. -/
theorem simplexOf_injective : Function.Injective (hs.simplexOf (n := n)) := fun a b hab => by
  have hcell : openCell n a = openCell n b := by
    rw [← image_simplexOf hs, hab, image_simplexOf hs]
  have := eq_of_not_disjoint_openCell (C := (univ : Set X)) (j := a) (i := b)
    (by rw [hcell, disjoint_self]; exact (openCell_nonempty (C := (univ : Set X)) n b).ne_empty)
  exact eq_of_heq (Sigma.mk.inj_iff.1 this).2

/-- **Facets.**  In every CW complex with coordinates in which its cells are simplices, the facet of
a cell opposite to the vertex in the position `i` is its `i`-th face in the semi-simplicial set of
the triangulation by the cells. -/
theorem facet_eq_δ (a : Canon.Cell X (n + 1)) (i : Fin (n + 2)) :
    hs.facet a i = SemiSimplicialObject.δ (deltaComplexStructure hs).toSemiSSet i a := by
  refine simplexOf_injective hs ((hs.face_simplexOf a i).symm.trans ?_)
  refine DFunLike.ext _ _ fun t => ?_
  dsimp only [SemiSimplicialObject.δ, DeltaComplexStructure.toSemiSSet]
  exact (Exists.choose_spec (p := fun β : (deltaComplexStructure hs).simplex n => ∀ t,
    (deltaComplexStructure hs).charMap (n + 1) a (stdSimplex.map (Fin.succAbove i) t) =
      (deltaComplexStructure hs).charMap n β t) _) t

end Published2.Links.SimplicialCW
