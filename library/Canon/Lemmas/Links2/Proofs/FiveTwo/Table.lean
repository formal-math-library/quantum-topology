/-
The table of the three ideal tetrahedra of the knot 5₂ and the official triangulation.
-/
import Canon.Lemmas.Links2.Proofs.FiveTwo.Gluing
import Canon.Lemmas.Links2.Proofs.GluedTriangulation.Table
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FiveTwo.Certificate.TableData

/-!
# The table of the three ideal tetrahedra of the knot `5₂`

The table `Canon.FiveTwo.Certificate.idealTable` of the proofs lists a gluing of three tetrahedra,
which is the official triangulation of the complement of `5₂` up to the names of the vertices.

## Main results

* `Published2.Links.FiveTwo.exists_lists_idealTable`: the gluing that the table lists.
-/

namespace Published2.Links.FiveTwo

open Canon.FiveTwo Canon.FiveTwo.Certificate Canon.GluedTetrahedra

/-- **The table lists the official triangulation** of the complement of `5₂`: the gluing that it
lists is isomorphic to the one of `FurtherTheory.fiveTwoTriangulation`, and all vertices are
ideal. -/
theorem exists_lists_idealTable :
    ∃ (g : TetrahedralGluing (Fin 3)) (e : Fin idealTable.length ≃ Fin 3),
      GluedTable.Lists idealTable g e ∧ g.IsIso official ∧
        ∀ (t : Fin 3) (a : Fin 4), isIdeal idealTable t a := by
  refine ⟨pattern 0, Equiv.refl (Fin 3), ⟨?_, ?_⟩, isIso_pattern 0, by decide⟩
  · show ∀ (t : Fin 3) (a : Fin 4), target idealTable t a = tileNeighbour t a
    decide +kernel
  · show ∀ (t : Fin 3) (a : Fin 4), across idealTable t a = permTable t a
    decide +kernel

end Published2.Links.FiveTwo
