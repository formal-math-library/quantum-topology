/-
The surface at an ideal vertex of a gluing of tetrahedra: that of the proofs and the official
boundary component at a cusp.
-/
import Canon.Bridge.Proofs.TuraevViro.CuspSurface
import Canon.Bridge.Proofs.TuraevViro.Gluing
import Canon.KnotResurgence.ShapeHolonomy

/-!
# The surface at a cusp

For a triangulation by glued tetrahedra the proofs take the surface at a vertex of the gluing in the
glued space, as the points with coordinate `2 / 3` at a corner of that vertex. The official cusp
torus is the image in the triangulated space of the truncation triangles at a cusp. The cusps are
the vertices of the gluing, and at every ideal vertex the two surfaces are the same.

## Main definitions

* `Published2.Links.GluedTriangulation.cuspEquiv`: the cusps are the vertices of the gluing.

## Main results

* `Published2.Links.GluedTriangulation.image_cuspSurface`: at ideal vertices the surfaces agree.
* `Published2.Links.GluedTriangulation.cuspTorus_eq_empty`: elsewhere the official one is empty.
-/

noncomputable section

open Set

namespace Published2.Links.GluedTriangulation

variable {M : Type*} [TopologicalSpace M] (T : TuraevViro.GluedTetrahedra M)

/-- The official cusps are the vertices of the gluing of the proofs: both are the corners of the
tetrahedra up to the gluings. -/
def cuspEquiv : T.Cusp ≃ T.toOtherGluing.Vertex where
  toFun := Quot.map id fun _ _ => T.vertexRel_of_vertexStep
  invFun := Quot.lift (Quot.mk _) fun _ _ h => (T.vertexStep_of_vertexRel h).elim
    (fun h => Quot.sound h) fun h => (Quot.sound h).symm
  left_inv x := by induction x using Quot.ind with | mk p => rfl
  right_inv x := by induction x using Quot.ind with | mk p => rfl

/-- The cusp at a corner is the vertex at that corner. -/
theorem cuspEquiv_cuspAt (t : T.Tet) (a : Fin 4) :
    cuspEquiv T (T.cuspAt t a) = T.toOtherGluing.vertex t a :=
  rfl

/-- **The official cusp torus is the surface `Canon.TetrahedralGluing.cuspSurface`** at every ideal
vertex `c`: the homeomorphism of the glued space of the proofs onto the triangulated space takes one
to the other. -/
theorem image_cuspSurface {h : T.Cusp} (hh : (cuspEquiv T h).IsIdeal) :
    (T.otherSpaceHomeomorph.symm.trans T.homeo) ''
      T.toOtherGluing.cuspSurface (cuspEquiv T h) = T.cuspTorus h := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    induction y using Quot.ind with
    | mk p =>
      obtain ⟨a, ha, hp⟩ := hy
      refine ⟨p.1.1, (T.otherPieces.symm p).2, a, ?_, (cuspEquiv T).injective ha, hp, rfl⟩
      exact (T.toOtherGluing.isIdeal_vertex_iff p.1.1 a).1 (ha ▸ hh)
  · rintro ⟨t, p, a, -, rfl, hp, rfl⟩
    exact ⟨Quot.mk _ (T.otherPieces ⟨t, p⟩), ⟨a, rfl, hp⟩, rfl⟩

/-- At a vertex that is not ideal there are no truncation triangles, so the official cusp torus is
empty there. -/
theorem cuspTorus_eq_empty {h : T.Cusp} (hh : ¬(cuspEquiv T h).IsIdeal) : T.cuspTorus h = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨t, p, a, ha, rfl, -, -⟩
  exact hh ⟨t, a, rfl, ha⟩

end Published2.Links.GluedTriangulation

end
