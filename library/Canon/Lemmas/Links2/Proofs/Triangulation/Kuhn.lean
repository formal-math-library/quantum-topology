/-
The vertices of a simplex of the Kuhn triangulation in the two parts of the library.
-/
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CubeOrientation
import Canon.Published3.Topology.KuhnTriangulation

/-!
# The simplex of increasing coordinates

The points of the unit cube `[0, 1]^N` with increasing coordinates form a simplex of the Kuhn
triangulation: the one in which the coordinates are raised from the last to the first.
`Canon.staircaseVertices N` are its vertices.

## Main results

* `Published2.Links.Kuhn.coe_kuhnVertex_revPerm`
-/

namespace Published2.Links.Kuhn

/-- The vertices of the simplex of the Kuhn triangulation in which the last coordinate is raised
first are those of the simplex of increasing coordinates. -/
theorem coe_kuhnVertex_revPerm (N : ℕ) (k : Fin (N + 1)) (i : Fin N) :
    (Published3.kuhnVertex Fin.revPerm k i : ℝ) = Canon.staircaseVertices N k i := by
  have h : (Fin.revPerm.symm i).castSucc < k ↔ N ≤ i + k := by
    rw [Fin.lt_def, Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_castSucc, Fin.val_rev]
    omega
  simp only [Published3.kuhnVertex, Canon.staircaseVertices, h]
  split <;> simp

end Published2.Links.Kuhn
