/-
The tetrahedron across a face of a Kuhn tetrahedron.
-/
import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.Star
import Canon.Published2.Triangulation.KuhnComplex

/-!
# The tetrahedron across a face

The proofs on exteriors of lattice links give the tetrahedron of the grid across a face of a Kuhn
tetrahedron by its cell and its order of the axes.  This is the official pivoting rule of the Kuhn
triangulation in dimension three.

## Main results

* `Published2.Links.Kuhn.pivot_eq`: the cell and the order of the axes.
* `Published2.Links.Kuhn.acrossShift_eq`: the move of the cell.
-/

open Canon.GridPoint Published2.Kuhn

namespace Published2.Links.Kuhn

/-- **The move of the cell across a face is that of the pivoting rule.** -/
theorem acrossShift_eq (σ : Equiv.Perm (Fin 3)) (k : Fin 4) :
    acrossShift σ k = (pivot 0 σ k).1 := by
  fin_cases k
  · exact (zero_add _).symm
  · rfl
  · rfl
  · exact (Pi.single_neg _ _).trans (zero_sub _).symm

/-- **The tetrahedron across a face is given by the pivoting rule.** -/
theorem pivot_eq (c : Canon.GridPoint) (σ : Equiv.Perm (Fin 3)) (k : Fin 4) :
    pivot (coord c) σ k = (coord (acrossCell c σ k), acrossPerm σ k) := by
  rw [acrossCell, coord_ofCoord, acrossShift_eq]
  fin_cases k
  · exact Prod.ext (congrArg (coord c + ·) (zero_add _).symm) rfl
  · exact Prod.ext (add_zero _).symm rfl
  · exact Prod.ext (add_zero _).symm rfl
  · exact Prod.ext ((sub_eq_add_neg _ _).trans (congrArg (coord c + ·) (zero_sub _).symm)) rfl

end Published2.Links.Kuhn
