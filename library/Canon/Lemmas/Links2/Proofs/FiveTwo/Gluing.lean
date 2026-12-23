/-
The three ideal tetrahedra of the knot 5₂ in the proofs and the official triangulation.
-/
import Canon.FurtherTheory.KnotTriangulations
import Canon.Lemmas.FurtherTheory.FiveTwoCollapse.Table
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FiveTwo.Gluing

/-!
# The face pairings of the three ideal tetrahedra of the knot `5₂`

The proofs glue three ideal tetrahedra by the data `Canon.FiveTwo.gluing q`.  The official ordered
triangulation `FurtherTheory.fiveTwoTriangulation` of the complement of `5₂` is the same up to the
names of the vertices.

## Main definitions

* `Published2.Links.FiveTwo.official`: the gluing of the official ordered triangulation.
* `Published2.Links.FiveTwo.pattern`: the face pairing and the vertex maps of the data.
* `Published2.Links.FiveTwo.relabel`: the official names of the vertices.

## Main results

* `Published2.Links.FiveTwo.isIso_pattern`: the two gluings are isomorphic.
-/

namespace Published2.Links.FiveTwo

open Canon.FiveTwo FurtherTheory

/-- The gluing of the official ordered triangulation: the sides are paired as there, by the maps
that keep the order of the vertices. -/
def official : TetrahedralGluing (Fin 3) :=
  tetrahedralGluing (fun t a => fiveTwoTriangulation.partner (t, a))
    (by unfold fiveTwoTriangulation; decide) (by unfold fiveTwoTriangulation; decide)

/-- The gluing of three tetrahedra that the data of the proofs describe: the tetrahedron across each
face and the vertex maps are those of the data. -/
def pattern (q : ℂ) : TetrahedralGluing (Fin 3) where
  partner f := ((gluing q).neighbour f.1 f.2, (gluing q).perm f.1 f.2 f.2)
  vertexMap f := (gluing q).perm f.1 f.2
  partner_partner := by
    show ∀ f : Fin 3 × Fin 4, (tileNeighbour (tileNeighbour f.1 f.2) (permTable f.1 f.2 f.2),
      permTable (tileNeighbour f.1 f.2) (permTable f.1 f.2 f.2) (permTable f.1 f.2 f.2)) = f
    decide
  partner_ne := by
    show ∀ f : Fin 3 × Fin 4, (tileNeighbour f.1 f.2, permTable f.1 f.2 f.2) ≠ f
    decide
  vertexMap_self _ := rfl
  vertexMap_partner := by
    show ∀ f : Fin 3 × Fin 4, tilePerm (tileNeighbour f.1 f.2) (permTable f.1 f.2 f.2) =
      (tilePerm f.1 f.2)⁻¹
    decide

/-- The official names of the vertices of the three tetrahedra. -/
def relabel : Fin 3 → Equiv.Perm (Fin 4) :=
  ![⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩,
    ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩,
    ⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩]

/-- **The gluings agree**: the gluing of the proofs is isomorphic to the official triangulation of
the complement of `5₂`, by renaming the vertices of the three tetrahedra. -/
theorem isIso_pattern (q : ℂ) : (pattern q).IsIso official := by
  refine ⟨Equiv.refl _, relabel, fun f => ⟨?_, ?_⟩⟩
  · revert f
    show ∀ f : Fin 3 × Fin 4, fiveTwoTriangulation.partner (f.1, relabel f.1 f.2) =
      (tileNeighbour f.1 f.2, relabel (tileNeighbour f.1 f.2) (permTable f.1 f.2 f.2))
    unfold fiveTwoTriangulation
    decide
  · revert f
    show ∀ f : Fin 3 × Fin 4, official.vertexMap (f.1, relabel f.1 f.2) =
      relabel (tileNeighbour f.1 f.2) * tilePerm f.1 f.2 * (relabel f.1)⁻¹
    decide

end Published2.Links.FiveTwo
