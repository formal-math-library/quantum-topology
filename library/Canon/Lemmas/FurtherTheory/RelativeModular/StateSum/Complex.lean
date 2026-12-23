/-
Finite complexes of tetrahedra with distinct vertices, for the state sum of modified 6j-symbols.
-/
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

/-!
# Coherently oriented complexes of tetrahedra

The moves on triangulations with a link are done on bare combinatorial data: finitely many
tetrahedra, each with four distinct vertices listed positively, glued in pairs along their sides by
odd permutations, with the edges and the vertices given as data and a set of edges as link. A
colouring gives each edge a degree at each of its ends.

## Main definitions

* `SpineCalculus.TetComplex`: a complex of tetrahedra with a link.
* `SpineCalculus.TetComplex.Colouring`: a cocycle on the oriented edges.
* `SpineCalculus.TetComplex.Colouring.IsAdmissible`: all its values avoid a given set.
* `SpineCalculus.TetComplex.Colouring.shift`: the change of a colouring by a potential.
-/

namespace SpineCalculus

/-- A complex of tetrahedra with distinct vertices, listed positively, glued along their sides by
orientation reversing maps, with a set of edges as link. Several edges may have the same ends. -/
structure TetComplex where
  /-- The tetrahedra. -/
  Tet : Type
  /-- The faces. -/
  Face : Type
  /-- The edges. -/
  Edge : Type
  /-- The vertices. -/
  Vertex : Type
  [fintypeTet : Fintype Tet]
  [fintypeFace : Fintype Face]
  [fintypeEdge : Fintype Edge]
  [fintypeVertex : Fintype Vertex]
  /-- The two sides of each face. -/
  side : Face × Bool ≃ Tet × Fin 4
  /-- The gluing of the first side of a face onto the second, on the vertices. -/
  perm : Face → Equiv.Perm (Fin 4)
  /-- The gluing carries the opposite vertex of the first side to that of the second. -/
  perm_apex : ∀ f, perm f (side (f, false)).2 = (side (f, true)).2
  /-- With positive listings every gluing is odd. -/
  sign_perm : ∀ f, Equiv.Perm.sign (perm f) = -1
  /-- The vertices of a tetrahedron, in a positive order. -/
  vertex : Tet → Fin 4 → Vertex
  /-- They are distinct. -/
  vertex_injective : ∀ t, Function.Injective (vertex t)
  /-- Glued vertices are equal. -/
  vertex_perm : ∀ f b, b ≠ (side (f, false)).2 →
    vertex (side (f, true)).1 (perm f b) = vertex (side (f, false)).1 b
  /-- The edge of a tetrahedron between two of its vertices. -/
  edge : Tet → Fin 4 → Fin 4 → Edge
  /-- It does not depend on the order of the two vertices. -/
  edge_symm : ∀ t a b, edge t b a = edge t a b
  /-- Glued edges are equal. -/
  edge_perm : ∀ f a b, a ≠ b → a ≠ (side (f, false)).2 → b ≠ (side (f, false)).2 →
    edge (side (f, true)).1 (perm f a) (perm f b) = edge (side (f, false)).1 a b
  /-- The two ends of an edge. -/
  ends : Edge → Sym2 Vertex
  /-- They are the vertices of the edge in every tetrahedron at it. -/
  ends_edge : ∀ t a b, a ≠ b → ends (edge t a b) = s(vertex t a, vertex t b)
  /-- Every edge is an edge of some tetrahedron. -/
  exists_edge_eq : ∀ e, ∃ t a b, a ≠ b ∧ edge t a b = e
  /-- The edges of the link. -/
  link : Set Edge

namespace TetComplex

/-- The tetrahedra of a complex are finite. -/
instance (K : TetComplex) : Fintype K.Tet := K.fintypeTet

/-- The triangles of a complex are finite. -/
instance (K : TetComplex) : Fintype K.Face := K.fintypeFace

/-- The edges of a complex are finite. -/
instance (K : TetComplex) : Fintype K.Edge := K.fintypeEdge

/-- The vertices of a complex are finite. -/
instance (K : TetComplex) : Fintype K.Vertex := K.fintypeVertex

variable (K : TetComplex) (G : Type*) [AddCommGroup G]

/-- A cocycle on the oriented edges: `value e v` is the degree of the edge `e` seen from its end
`v`. -/
structure Colouring where
  /-- The degree of an edge seen from an end. -/
  value : K.Edge → K.Vertex → G
  /-- The two ends see opposite degrees. -/
  value_neg : ∀ e u v, K.ends e = s(u, v) → value e v = -value e u
  /-- The degrees add up along the triangles. -/
  value_add : ∀ t a b c, a ≠ b → b ≠ c → a ≠ c →
    value (K.edge t a c) (K.vertex t a) =
      value (K.edge t a b) (K.vertex t a) + value (K.edge t b c) (K.vertex t b)

variable {K G}

/-- All degrees of the edges, seen from their ends, avoid the set `X`. -/
def Colouring.IsAdmissible (Φ : K.Colouring G) (X : Set G) : Prop :=
  ∀ e v, v ∈ K.ends e → Φ.value e v ∉ X

/-- The other end of an edge. -/
noncomputable def otherEnd (e : K.Edge) (v : K.Vertex) : K.Vertex :=
  open Classical in if h : v ∈ K.ends e then Sym2.Mem.other h else v

/-- The other end of an edge with given ends. -/
theorem otherEnd_eq {e : K.Edge} {u v : K.Vertex} (h : K.ends e = s(u, v)) (huv : u ≠ v) :
    K.otherEnd e u = v := by
  have hu : u ∈ K.ends e := by rw [h]; exact Sym2.mem_mk_left u v
  have h' := Sym2.other_spec hu
  rw [otherEnd, dif_pos hu]
  rcases Sym2.eq_iff.1 (h'.trans h) with ⟨-, h'⟩ | ⟨h', -⟩
  · exact h'
  · exact absurd h' huv

/-- The two ends of an edge are distinct. -/
theorem ends_ne {e : K.Edge} {u v : K.Vertex} (h : K.ends e = s(u, v)) : u ≠ v := by
  obtain ⟨t, a, b, hab, rfl⟩ := K.exists_edge_eq e
  rw [K.ends_edge t a b hab, Sym2.eq_iff] at h
  rintro rfl
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> exact hab (K.vertex_injective t (h₁.trans h₂.symm))

/-- The change of a colouring by a potential `g` on the vertices. -/
noncomputable def Colouring.shift (Φ : K.Colouring G) (g : K.Vertex → G) : K.Colouring G where
  value e v := Φ.value e v + g (K.otherEnd e v) - g v
  value_neg e u v h := by
    rw [otherEnd_eq h (ends_ne h),
      otherEnd_eq (h.trans (Sym2.eq_swap)) (ends_ne h).symm, Φ.value_neg e u v h]
    abel
  value_add t a b c hab hbc hac := by
    have h : ∀ a b, a ≠ b → K.otherEnd (K.edge t a b) (K.vertex t a) = K.vertex t b :=
      fun a b hab => otherEnd_eq (K.ends_edge t a b hab) ((K.vertex_injective t).ne hab)
    rw [h a c hac, h a b hab, h b c hbc, Φ.value_add t a b c hab hbc hac]
    abel

end TetComplex

end SpineCalculus
