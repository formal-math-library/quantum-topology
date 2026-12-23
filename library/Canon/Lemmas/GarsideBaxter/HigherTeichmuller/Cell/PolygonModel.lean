/-
The polygon of a Fuchsian model of a closed surface.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.Hom
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Endpoints

/-!
# The polygon of a model of the surface

What the coordinates of the cell need of a hyperbolic structure: the vertices of the surface cut
open along a closed geodesic, the other ends of the two lifts of that geodesic, the pairings of
the sides and the positions of these points on the circle.

## Main definitions

* `GarsideBaxter.HigherTeichmuller.PolygonModel`: the points and their properties.
-/

open FockGoncharov
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace GarsideBaxter.HigherTeichmuller

/-- A discrete faithful representation of the group of the surface of genus `r + 2` with the
vertices of its polygon, `endStart` and `endHalf` the other ends of the axes at the vertex `0` and
at the opposite one. -/
structure PolygonModel (r : ℕ) where
  /-- The holonomy. -/
  hol : CellGroup r →* PSL(2, ℝ)
  /-- The holonomy is discrete and faithful. -/
  isDiscreteFaithful : IsDiscreteFaithful hol
  /-- The vertices. -/
  vertex : Fin (4 * r + 6) → ℙ ℝ (Fin 2 → ℝ)
  /-- The other end of the axis at the vertex `0`. -/
  endStart : ℙ ℝ (Fin 2 → ℝ)
  /-- The other end of the axis at the vertex opposite to `0`. -/
  endHalf : ℙ ℝ (Fin 2 → ℝ)
  /-- The vertices are endpoints of closed geodesics. -/
  vertex_mem : ∀ j, vertex j ∈ geodesicEndpoints hol
  /-- The vertex `0` and `endStart` are the ends of the axis of the first loop. -/
  attracting_start :
    IsAttracting hol (List.ofFn fun i : Fin (2 * r + 3) => PresentedGroup.of i.succ).prod
      (vertex 0) ∧
    IsAttracting hol (List.ofFn fun i : Fin (2 * r + 3) => PresentedGroup.of i.succ).prod⁻¹
      endStart
  /-- The opposite vertex and `endHalf` are the ends of the axis of the second loop. -/
  attracting_half :
    IsAttracting hol (List.ofFn fun i : Fin (2 * r + 3) => (PresentedGroup.of i.succ)⁻¹).prod
      (vertex (halfTurn r)) ∧
    IsAttracting hol (List.ofFn fun i : Fin (2 * r + 3) => (PresentedGroup.of i.succ)⁻¹).prod⁻¹
      endHalf
  /-- A side pairing carries a side to the opposite one, reversed. -/
  pairing : ∀ j, hol (sidePairing j) • vertex j = vertex (j + halfTurn r + 1) ∧
    hol (sidePairing j) • vertex (j + 1) = vertex (j + halfTurn r)
  /-- The inverse of a side pairing carries every vertex off the opposite side into the side. -/
  pairing_order : ∀ j k w, k ≠ j + halfTurn r → k ≠ j + halfTurn r + 1 → w ≠ j → w ≠ j + 1 →
    IsInPositiveOrder ![vertex j, (hol (sidePairing j))⁻¹ • vertex k, vertex (j + 1), vertex w]
  /-- The first letter carries the axis at the vertex `0` to that at the opposite one, turned. -/
  twist : hol (PresentedGroup.of 0) • vertex 0 = endHalf ∧
    hol (PresentedGroup.of 0) • endStart = vertex (halfTurn r) ∧
    IsInPositiveOrder ![endHalf, hol (PresentedGroup.of 0) • vertex 1, vertex (halfTurn r)]
  /-- `endStart` and the vertices are positively ordered. -/
  order_start : IsInPositiveOrder (Fin.cons endStart vertex : Fin (4 * r + 7) → _)
  /-- `endHalf` and the vertices from the opposite one on are positively ordered. -/
  order_half : IsInPositiveOrder
    (Fin.cons endHalf fun j => vertex (j + halfTurn r) : Fin (4 * r + 7) → _)

end GarsideBaxter.HigherTeichmuller
