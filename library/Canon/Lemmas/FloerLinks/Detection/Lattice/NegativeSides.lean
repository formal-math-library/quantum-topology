/-
Lemmas only: the negative faces of the sectors at a vertex.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Acute
import Canon.Lemmas.Grid.CubicalTiles.RegionExactness

/-!
# Negative faces at a vertex

A negative face at a vertex is a sheet seen from an octant on its negative side.  Two of them are
joined round an edge when their octants are joined round it across no sheet, and the vertex is
negatively connected when the negative faces of each of its sectors are chained so.  The other end
of an edge has the other parity, so one of the two is odd.

## Main definitions

* `FloerLinks.Lattice.IsNegConnectedAt`
-/

open Grid.Cubical

namespace FloerLinks.Lattice

/-- The other end of the edge at the vertex along the axis normal to the plane, on the side of the
octant. -/
def edgeEnd (v : Vertex) (o : Octant) : Plane → Vertex
  | .xy => ⟨v.x, v.y, v.z + if o.2.2 then 1 else -1⟩
  | .xz => ⟨v.x, v.y + if o.2.1 then 1 else -1, v.z⟩
  | .yz => ⟨v.x + if o.1 then 1 else -1, v.y, v.z⟩

/-- The end of an edge has the other parity. -/
theorem level_edgeEnd (v : Vertex) (o : Octant) (r : Plane) :
    (edgeEnd v o r).level % 2 ≠ v.level % 2 := by
  cases r <;> simp only [edgeEnd, Vertex.level] <;> split_ifs <;> omega

/-- Steps round an edge keep its end. -/
theorem edgeEnd_flip (v : Vertex) (o : Octant) {q r : Plane} (h : q ≠ r) :
    edgeEnd v (o.flip q) r = edgeEnd v o r := by
  cases q <;> cases r <;> first | exact absurd rfl h | rfl

/-- The faces of an octant have the vertex as a corner. -/
theorem vertex_octantFace (v : Vertex) (o : Octant) (p : Plane) :
    v = (octantFace v o p).base ∨ v = (octantFace v o p).top ∨
      v = (octantFace v o p).middle₁ ∨ v = (octantFace v o p).middle₂ := by
  obtain ⟨a, b, c⟩ := o
  obtain ⟨x, y, z⟩ := v
  cases p <;> cases a <;> cases b <;> cases c <;>
    simp [octantFace, Square.top, Square.middle₁, Square.middle₂]

/-- The faces round an edge have its end as a corner. -/
theorem edgeEnd_octantFace (v : Vertex) (o : Octant) {p r : Plane} (h : p ≠ r) :
    edgeEnd v o r = (octantFace v o p).base ∨ edgeEnd v o r = (octantFace v o p).top ∨
      edgeEnd v o r = (octantFace v o p).middle₁ ∨ edgeEnd v o r = (octantFace v o p).middle₂ := by
  obtain ⟨a, b, c⟩ := o
  obtain ⟨x, y, z⟩ := v
  cases p <;> cases r <;> first
    | exact absurd rfl h
    | (cases a <;> cases b <;> cases c <;>
        simp [octantFace, edgeEnd, Square.top, Square.middle₁, Square.middle₂, sub_eq_add_neg])

/-- The cube across a face of an octant. -/
theorem cubeOn_octantFace_not (v : Vertex) (o : Octant) (p : Plane) :
    (octantFace v o p).cubeOn (!o.side p) = octantCube v (o.flip p) := by
  rw [← cubeOn_octantFace v (o.flip p) p, octantFace_flip, Octant.side_flip_self]

/-- Faces at an inner vertex are inner squares. -/
theorem isInner_octantFace {lo hi v : Vertex} (hbox : ∀ o, IsBoxCube lo hi (octantCube v o))
    (o : Octant) (p : Plane) : (octantFace v o p).IsInner lo hi := fun up => by
  rcases Bool.eq_or_eq_not up (o.side p) with rfl | rfl
  · exact cubeOn_octantFace v o p ▸ hbox o
  · exact cubeOn_octantFace_not v o p ▸ hbox _

variable (sheets : Set Square) (neg : Square → Bool)

/-- A sheet seen from the octant on its negative side. -/
def IsNegFace (v : Vertex) (o : Octant) (p : Plane) : Prop :=
  IsExposed sheets v o p ∧ neg (octantFace v o p) = o.side p

/-- A step round the edge normal to the plane `r`, across no sheet. -/
def IsEdgeStep (v : Vertex) (r : Plane) (o o' : Octant) : Prop :=
  ∃ q, q ≠ r ∧ ¬IsExposed sheets v o q ∧ o' = o.flip q

/-- Two negative faces with a common edge, joined round it across no sheet. -/
def EdgeJoinedAt (v : Vertex) (a b : Octant × Plane) : Prop :=
  IsNegFace sheets neg v b.1 b.2 ∧ ∃ r, a.2 ≠ r ∧ b.2 ≠ r ∧
    Relation.ReflTransGen (IsEdgeStep sheets v r) a.1 b.1

/-- The negative faces of each sector at the vertex are chained by common edges. -/
def IsNegConnectedAt (v : Vertex) : Prop :=
  ∀ o o' p p', SameSector sheets v o o' → IsNegFace sheets neg v o p →
    IsNegFace sheets neg v o' p' →
      Relation.ReflTransGen (EdgeJoinedAt sheets neg v) (o, p) (o', p')

end FloerLinks.Lattice
