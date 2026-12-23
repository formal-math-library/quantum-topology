import Canon.Lemmas.Links2.Proofs.TriangleGluing.Basic
import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.CornerCoordinates
import Canon.Published2.Triangulation.Vertex

/-!
# The vertices of a triangle gluing

The proofs name a corner of a triangle by the side before it, the official library by the side that
begins there; so the corner `h` of the proofs is the official corner `nextSide h`. In a gluing of
finitely many triangles without boundary, turning a corner about its vertex is the inverse of the
official turn, and the vertices are the same.

## Main results

* `Published2.Links.TriangleGluing.nextSide_vertexPerm`
* `Published2.Links.TriangleGluing.vertexEquiv`
* `Published2.Links.TriangleGluing.vertexEquiv_vertex`
-/

noncomputable section

namespace Published2.Links.TriangleGluing

open Canon.TriangleGluing

variable {E F : Type} [Fintype E] [DecidableEq E] [Fintype F] {G : Canon.TriangleGluing E F}

variable (G) in
/-- The official triangulation with the same edges, faces and sides. -/
abbrev toTriangulation : CombinatorialTriangulation :=
  equivCombinatorialTriangulation ⟨E, F, ‹_›, ‹_›, ‹_›, G⟩

variable (hint : ∀ e, G.IsInteriorEdge e)

/-- The other side on the same edge is the official partner of a side. -/
theorem dualPairing_eq_flipSide (h : F × Fin 3) :
    (toTriangulation G).dualPairing h = flipSide hint h :=
  Triangulation.dualPairing_eq (toTriangulation G) (glued_flipSide hint h).1.symm
    (side_flipSide hint h)

/-- Turning a corner about its vertex in the sense of the proofs is the inverse of the official
turn: the proofs turn counterclockwise. -/
theorem nextSide_vertexPerm (h : F × Fin 3) :
    nextSide (vertexPerm hint h) = (Triangulation.turn (toTriangulation G)).symm (nextSide h) := by
  refine ((Equiv.symm_apply_eq _).2 (congrArg nextSide ?_)).symm
  exact ((congrArg _ (nextSide_prevSide _)).trans (dualPairing_eq_flipSide hint _)).trans
    (flipSide_flipSide hint h) |>.symm

/-- Turning about a vertex in the sense of the proofs stays at the official vertex. -/
theorem vertex_nextSide_vertexPerm (h : F × Fin 3) :
    Triangulation.vertex (toTriangulation G) (nextSide (vertexPerm hint h)) =
      Triangulation.vertex (toTriangulation G) (nextSide h) :=
  Quot.sound ⟨_, _, _, _, (glued_flipSide hint h).1.symm, side_flipSide hint h,
    nextSide_prevSide _, rfl⟩

/-- **The vertices are the same**: the vertices of a gluing of finitely many triangles without
boundary in the sense of the proofs are the official ones. -/
def vertexEquiv : Vertex hint ≃ Triangulation.Vertex (toTriangulation G) where
  toFun := Quotient.lift (fun h => Triangulation.vertex (toTriangulation G) (nextSide h)) (by
    intro h k hk
    obtain ⟨n, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hk
    clear hk
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, vertex_nextSide_vertexPerm hint]
      exact ih)
  invFun := Quot.lift (fun h => vertex hint (prevSide h)) (by
    rintro _ _ ⟨f, g, i, j, hne, hs, rfl, rfl⟩
    have h : flipSide hint (g, j) = (f, i) :=
      (dualPairing_eq_flipSide hint _).symm.trans (Triangulation.dualPairing_eq _ hne hs)
    rw [← h]
    exact (vertex_vertexPerm hint (g, j)).trans
      (congrArg (vertex hint) (prevSide_nextSide (g, j)).symm))
  left_inv := by
    rintro ⟨h⟩
    exact congrArg (vertex hint) (prevSide_nextSide h)
  right_inv := by
    rintro ⟨h⟩
    exact congrArg (Triangulation.vertex (toTriangulation G)) (nextSide_prevSide h)

/-- The vertex of the corner that follows a side is the official vertex at which the next side
begins. -/
@[simp] theorem vertexEquiv_vertex (h : F × Fin 3) :
    vertexEquiv hint (vertex hint h) = Triangulation.vertex (toTriangulation G) (nextSide h) :=
  rfl

end Published2.Links.TriangleGluing
