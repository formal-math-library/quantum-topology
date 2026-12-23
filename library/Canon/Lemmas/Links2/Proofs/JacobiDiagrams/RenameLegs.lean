/-
The renaming of the legs of diagrams and antisymmetric diagrams in the two forms.
-/
import Canon.Bridge.Proofs.Jacobi.Legged
import Canon.Published2.JacobiDiagram.RenameLegs

/-!
# Renaming of legs and antisymmetric diagrams

Graphs with named legs modulo AS and IHX form the spaces `Jacobi.Space R L` and
`Canon.FiniteType.LeggedSpace R L`, which are isomorphic by the map that keeps every graph.  The
bijections of the names of the legs act in the same way on the two spaces, and the antisymmetric
elements are the same ones.

## Main statements

* `Published2.Links.JacobiDiagrams.legged_renameLegs`: the renaming of the legs.
* `Published2.Links.JacobiDiagrams.isAntisymmetric_legged_iff`: the antisymmetric elements.
-/

namespace Published2.Links.JacobiDiagrams

open Canon.FiniteType (LeggedGraph)
open Jacobi (Space)
open Published2.JacobiDiagram (renameLegs IsAntisymmetric)

variable {R : Type*} [CommRing R] {L M : Type} [DecidableEq L] [Fintype L] [DecidableEq M]
  [Fintype M]

/-- The isomorphism of the spaces of graphs with named legs carries the renaming of the legs along a
bijection to the renaming along the same bijection. -/
theorem legged_renameLegs (e : L ≃ M) (x : Space R L) :
    Space.legged R M (renameLegs R e x) = LeggedGraph.mapLegsCls R e (Space.legged R L x) :=
  Space.legged_relabelLegs e x

/-- The isomorphism of the spaces of graphs with named legs carries exactly the antisymmetric
elements to antisymmetric elements. -/
theorem isAntisymmetric_legged_iff (x : Space R L) :
    LeggedGraph.IsAntisymmetric (Space.legged R L x) ↔ IsAntisymmetric x := by
  refine forall_congr' fun σ => ?_
  rw [← legged_renameLegs, ← map_smul, (Space.legged R L).injective.eq_iff, Int.cast_smul_eq_zsmul,
    Units.smul_def]

end Published2.Links.JacobiDiagrams
