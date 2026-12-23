/-
The columns of the gluing equations of an ideal triangulation.
-/
import Canon.Lemmas.SpineCalculus.Flattening.ManyCusps
import Canon.Published2.GluingMatrix

/-!
# The columns of the gluing equations

The proofs about flattenings of ideal triangulations collect the coefficients with which the
parameter `j` of the tetrahedron `t` enters the conditions at the edges and at the curves on the
cusps: `SpineCalculus.flatteningColumn`. This is a column of the official matrix of the gluing
equations.

## Main results

* `Published2.Links.GluingMatrix.flatteningColumn_eq`
-/

open SpineCalculus TuraevViro

namespace Published2.Links.GluingMatrix

/-- **The coefficients in the proofs are the columns of the official matrix of the gluing
equations**, for every triangulation by glued tetrahedra and every family of curves on its cusps. -/
theorem flatteningColumn_eq {M ι : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)
    (L : ι → T.CuspLoop) (t : T.Tet) (j : Fin 3) :
    flatteningColumn T L t j = (Published2.GluingMatrix.gluingMatrix T L).col (t, j) := by
  ext r
  cases r <;> rfl

end Published2.Links.GluingMatrix
