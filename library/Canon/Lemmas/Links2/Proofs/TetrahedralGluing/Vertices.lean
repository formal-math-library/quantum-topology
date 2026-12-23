import Canon.Lemmas.Topology.TetrahedralGluing.OffRoots
import Canon.Topology.ThreeManifold.IdealTriangulation

/-!
# The vertices of a gluing of tetrahedra

The proofs describe a vertex of a gluing of tetrahedra by the class `TetrahedralGluing.cornerClass`
of the corners that are glued to it.  Officially a vertex is the point `TetrahedralGluing.vertex` of
the glued space that the corner becomes, and `TetrahedralGluing.idealVertices` is the set of these
points.

## Main results

* `Published2.Links.GluingCells.cornerClass_eq_iff`: two corners are of one class exactly when
  they become one point.
* `Published2.Links.GluingCells.verticesEquiv`: the bijection of the classes of corners and
  the points, which takes the class of a corner to its point
  (`Published2.Links.GluingCells.verticesEquiv_cornerClass`).
-/

noncomputable section

namespace Published2.Links.GluingCells

open TetrahedralGluing

variable {τ : Type} (K : TetrahedralGluing τ)

/-- Two corners of tetrahedra have one class exactly when they are the same vertex of the glued
space, for every gluing. -/
theorem cornerClass_eq_iff (c d : τ × Fin 4) :
    K.cornerClass c = K.cornerClass d ↔ K.vertex c.1 c.2 = K.vertex d.1 d.2 :=
  (K.vertex_eq_vertex_iff c d).symm

/-- The class of a corner, as a vertex in the sense of the proofs. -/
def cornerVertex (c : τ × Fin 4) : K.Vertices :=
  ⟨K.cornerClass c, rfl⟩

/-- Every vertex in the sense of the proofs is the class of a corner. -/
theorem cornerVertex_surjective : Function.Surjective (cornerVertex K) := by
  rintro ⟨v, hv⟩
  obtain ⟨x, rfl⟩ := K.exists_endPair v
  exact ⟨(x.1, x.2.1), Subtype.ext hv⟩

/-- The vertices of a gluing in the sense of the proofs, the classes of corners, are the official
vertices, the points of the glued space that are images of corners, for every gluing. -/
def verticesEquiv : K.Vertices ≃ K.idealVertices :=
  Equiv.ofBijective
    (fun v => ⟨K.vertex (Function.surjInv (cornerVertex_surjective K) v).1
      (Function.surjInv (cornerVertex_surjective K) v).2, _, rfl⟩) <| by
    constructor
    · intro v w h
      have := (cornerClass_eq_iff K _ _).2 (congrArg Subtype.val h)
      rw [← Function.surjInv_eq (cornerVertex_surjective K) v,
        ← Function.surjInv_eq (cornerVertex_surjective K) w]
      exact Subtype.ext this
    · rintro ⟨_, c, rfl⟩
      refine ⟨cornerVertex K c, Subtype.ext ((cornerClass_eq_iff K _ _).1 ?_)⟩
      exact congrArg Subtype.val (Function.surjInv_eq (cornerVertex_surjective K) _)

/-- The bijection takes the class of a corner to the vertex of the glued space at that corner. -/
theorem verticesEquiv_cornerClass (c : τ × Fin 4) :
    (verticesEquiv K ⟨K.cornerClass c, rfl⟩ : K.space) = K.vertex c.1 c.2 :=
  (cornerClass_eq_iff K _ _).1
    (congrArg Subtype.val (Function.surjInv_eq (cornerVertex_surjective K) (cornerVertex K c)))

end Published2.Links.GluingCells
