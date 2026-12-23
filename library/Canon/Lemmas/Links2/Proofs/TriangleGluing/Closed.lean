import Canon.Lemmas.Links2.TriangleGluing.EdgeBoundary
import Canon.Lemmas.Topology.TriangleGluing.Inner
import Canon.Published2.TriangleGluing.Sphere

/-!
# Closed gluings of triangles

The proofs use the gluings `ClosedTriangleGluing` of triangles along all their sides.  They are the
official `Published2.TriangleGluing`, with the same corners, vertices, degrees, edges, loops,
adjacent triangles and boundaries of chains.  Gluings of finitely many triangles are spheres in one
sense exactly when they are in the other; gluings of infinitely many triangles are never official
spheres.

## Main definitions

* `Published2.Links.ClosedTriangleGluing.equiv`: the gluings agree.

## Main results

* `Published2.Links.ClosedTriangleGluing.isSphere_iff`: the official spheres are the spheres of the
  proofs with finitely many triangles.
-/

namespace Published2.Links.ClosedTriangleGluing

/-- **The gluings agree**: they hold the same data. -/
def equiv (α : Type) : ClosedTriangleGluing α ≃ TriangleGluing α where
  toFun L := ⟨L.partner, L.map, L.partner_partner, L.partner_ne, L.map_self, L.map_partner⟩
  invFun g := ⟨g.partner, g.vertexMap, g.partner_partner, g.partner_ne, g.vertexMap_self,
    g.vertexMap_partner⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {α : Type} (L : ClosedTriangleGluing α)

/-- The same corners are identified across a side. -/
theorem cornerGlued_iff {c d : α × Fin 3} : L.CornerGlued c d ↔ (equiv α L).CornerGlued c d :=
  exists_congr fun _ => and_congr_right fun _ => eq_comm

/-- The vertices agree. -/
def vertexEquiv : L.Vertex ≃ (equiv α L).Vertex :=
  Quot.congrRight fun _ _ => cornerGlued_iff L

/-- The vertices at the corners agree. -/
theorem vertexEquiv_vertexAt (c : α × Fin 3) :
    vertexEquiv L (L.vertexAt c) = (equiv α L).vertexAt c := rfl

/-- The degrees agree. -/
theorem degree_vertexEquiv (v : L.Vertex) : (equiv α L).degree (vertexEquiv L v) = L.degree v :=
  Nat.card_congr <| Equiv.subtypeEquivRight fun c =>
    (vertexEquiv L).apply_eq_iff_eq (x := L.vertexAt c)

/-- The same triangles are adjacent. -/
theorem adjacent_iff {t t' : α} : L.Adjacent t t' ↔ (equiv α L).Adjacent t t' := Iff.rfl

/-- The edges are the same classes of sides. -/
theorem edgeSetoid_eq : L.edgeSetoid = (equiv α L).edgeSetoid := rfl

/-- The edges agree. -/
def edgeEquiv : L.Edge ≃ (equiv α L).Edge := Equiv.refl _

/-- The edges of the sides agree. -/
theorem edgeEquiv_edgeOf (s : α × Fin 3) : edgeEquiv L (L.edgeOf s) = (equiv α L).edgeAt s := rfl

/-- The same sides are loops. -/
theorem isLoop_iff {s : α × Fin 3} : L.IsLoop s ↔ (equiv α L).IsLoop s := by
  have k : ∀ a : Fin 3, a ≠ a + 1 ∧ a ≠ a + 2 ∧ a + 1 ≠ a + 2 := by decide
  obtain ⟨h1, h2, h3⟩ := k s.2
  exact (_root_.ClosedTriangleGluing.isLoop_iff h1 h2 h3).trans (vertexEquiv L).apply_eq_iff_eq.symm

/-- The boundaries of chains of triangles agree. -/
theorem boundary_apply (z : α → ZMod 2) (e : L.Edge) :
    (equiv α L).boundary z (edgeEquiv L e) = L.boundaryTwo z e := rfl

/-- The boundaries of chains of edges agree. -/
theorem edgeBoundary_vertexEquiv [Finite α] [Fintype L.Edge] [DecidableEq L.Vertex]
    (c : L.Edge → ZMod 2) (v : L.Vertex) :
    (equiv α L).edgeBoundary (c ∘ (edgeEquiv L).symm) (vertexEquiv L v) = L.boundaryOne c v := by
  classical
  have := Fintype.ofEquiv _ (edgeEquiv L)
  rw [TriangleGluing.edgeBoundary_apply, _root_.ClosedTriangleGluing.boundaryOne,
    Fintype.linearCombination_apply, Finset.sum_apply, ← Equiv.sum_comp (edgeEquiv L)]
  refine Finset.sum_congr rfl fun e _ => congrArg (c e * ·) ?_
  obtain ⟨s, rfl⟩ := Quotient.exists_rep e
  refine (TriangleGluing.endCount_edgeAt _ _ s).trans ?_
  simp only [← vertexEquiv_vertexAt, (vertexEquiv L).apply_eq_iff_eq]
  change _ = L.sideEnds s v
  simp only [_root_.ClosedTriangleGluing.sideEnds, Pi.add_apply, Pi.single_apply, eq_comm (a := v)]

/-- **The spheres agree** for finitely many triangles, and an official sphere has finitely many. -/
theorem isSphere_iff : (equiv α L).IsSphere ↔ Finite α ∧ L.IsSphere := by
  have hV : Nat.card (equiv α L).Vertex = Nat.card L.Vertex := (Nat.card_congr (vertexEquiv L)).symm
  have hE : Nat.card L.Edge * 2 = Nat.card α * 3 := by simpa using Nat.card_congr L.sideEquiv
  rw [Nat.card_congr (edgeEquiv L)] at hE
  refine ⟨fun ⟨hf, _, hc, he⟩ => ⟨hf, hc, by omega⟩, fun ⟨hf, hc, he⟩ => ⟨hf, ?_, hc, by omega⟩⟩
  by_contra hn
  have : IsEmpty α := not_nonempty_iff.1 hn
  have : IsEmpty L.Vertex := ⟨fun v => (L.exists_vertexAt v).elim fun c _ => isEmptyElim c.1⟩
  simp at he

end Published2.Links.ClosedTriangleGluing
