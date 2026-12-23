import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Simplicial
import Canon.Published2.TriangulatedSpace.Simplex

/-!
# The simplices of a triangulated space as maps

In the proof that the one-loop torsion is invariant, a closed simplex of a triangulated space is
parametrised by its coordinates, and a list of vertices spans a straight singular simplex in it.
The first is the characteristic map of the simplex.  The second is the linear singular simplex when
the vertices belong to the simplex; a vertex outside is replaced by the least one inside.

## Main results

* `Published2.Links.TriangulatedSpace.faceMap_eq`: the characteristic maps.
* `Published2.Links.TriangulatedSpace.cornerSimplex_eq`: the linear singular simplices.
-/

open SpineCalculus.Singular

namespace Published2.Links.TriangulatedSpace

open Published2.TriangulatedSpace

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X) (S : T.faces)

/-- **Characteristic maps.**  For every closed simplex of every triangulated space, the
parametrisation `SpineCalculus.Singular.faceMap` of the proofs is the characteristic map. -/
theorem faceMap_eq : faceMap T S = characteristicMap T S.2 :=
  rfl

/-- **Linear singular simplices.**  For every list of vertices of a simplex of a triangulated space,
the straight simplex `SpineCalculus.Singular.cornerSimplex` of the proofs is the linear singular
simplex on these vertices. -/
theorem cornerSimplex_eq {k : ℕ} {w : Fin (k + 1) → Fin T.numVertices}
    (hw : ∀ i, w i ∈ (S : Finset (Fin T.numVertices))) :
    cornerSimplex T S w = linearSimplex T S.2 w hw := by
  refine ContinuousMap.ext fun p => coords_injective T ?_
  rw [coords_cornerSimplex T hw]
  refine Eq.symm ((coords_toHomeomorph T _).trans (funext fun l => ?_))
  classical
  change stdSimplex.map w p l = _
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by simp [Pi.single_apply, eq_comm]

end Published2.Links.TriangulatedSpace
