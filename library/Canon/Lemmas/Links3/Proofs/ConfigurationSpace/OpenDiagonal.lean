import Canon.Lemmas.Jacobi.Strands.Plane.Classify
import Canon.Published3.ConfigurationSpace.OpenDiagonal

/-!
# The open diagonals of the configurations on strands

## Main results

* `Published3.Links.OpenDiagonals.isBlock_iff`: the points of a configuration that coincide are
  those of one set exactly when the family of points lies on the open diagonal of that set.
-/

namespace Published3.Links.OpenDiagonals

open Jacobi.Strands

/-- **The collapsed sets agree**: exactly the vertices in `S` coincide when the family of the points
of all vertices is on the open diagonal of `S`. -/
theorem isBlock_iff {t s n : ℕ} (p v w : Feet n) (col : Fin s → Fin n) (S : Finset (Fin t ⊕ Fin s))
    (x : PlaneCoord t s) : IsBlock p v w col S x ↔
      IsOnOpenDiagonal (S : Set (Fin t ⊕ Fin s)) fun a i => planePoint p v w col a i x := by
  simp only [IsBlock, IsOnOpenDiagonal, funext_iff, Finset.mem_coe]

end Published3.Links.OpenDiagonals
