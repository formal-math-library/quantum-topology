/-
Complexes of tetrahedra from tetrahedra with named sides.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.RankedSum
import Mathlib.Data.Set.Finite.Range

/-!
# Complexes from named sides

Tetrahedra with listed vertices and named edges, each side lying in a named cell, make a complex
when every cell that occurs has exactly two sides and these match by an odd relisting.

## Main definitions and results

* `SpineCalculus.TetComplex.CellData`: the data.
* `SpineCalculus.TetComplex.CellData.complex`: the complex; its faces are the cells that occur.
* `SpineCalculus.TetComplex.CellData.faceOf_val`: the face of a side is its cell.
-/

open scoped Classical

noncomputable section

namespace SpineCalculus

namespace TetComplex

/-- Tetrahedra with listed vertices, edges and sides named by cells, two matching sides in each
cell that occurs. -/
structure CellData where
  /-- The tetrahedra. -/
  Tet : Type
  /-- The vertices. -/
  Vertex : Type
  /-- The edges. -/
  Edge : Type
  /-- The names of the faces. -/
  Cell : Type
  /-- There are finitely many tetrahedra. -/
  [fintypeTet : Fintype Tet]
  /-- There are finitely many vertices. -/
  [fintypeVertex : Fintype Vertex]
  /-- There are finitely many edges. -/
  [fintypeEdge : Fintype Edge]
  /-- The vertices of a tetrahedron, in a positive order. -/
  vertex : Tet → Fin 4 → Vertex
  /-- They are distinct. -/
  vertex_injective : ∀ t, Function.Injective (vertex t)
  /-- The edge between two vertices of a tetrahedron. -/
  edge : Tet → Fin 4 → Fin 4 → Edge
  /-- It does not depend on the order of the two vertices. -/
  edge_symm : ∀ t a b, edge t b a = edge t a b
  /-- The two ends of an edge. -/
  ends : Edge → Sym2 Vertex
  /-- They are its vertices in every tetrahedron at it. -/
  ends_edge : ∀ t a b, a ≠ b → ends (edge t a b) = s(vertex t a, vertex t b)
  /-- Every edge is an edge of some tetrahedron. -/
  exists_edge_eq : ∀ e, ∃ t a b, a ≠ b ∧ edge t a b = e
  /-- The edges of the link. -/
  link : Set Edge
  /-- The cell of a side, named by the opposite vertex. -/
  cell : Tet × Fin 4 → Cell
  /-- A cell has a second side. -/
  exists_ne : ∀ x, ∃ y, y ≠ x ∧ cell y = cell x
  /-- A cell has no third side. -/
  eq_or_eq : ∀ x y z, cell y = cell x → cell z = cell x → x = y ∨ x = z ∨ y = z
  /-- The two sides of a cell match by an odd relisting. -/
  glue : ∀ x y, x ≠ y → cell x = cell y → ∃ ρ : Equiv.Perm (Fin 4),
    Equiv.Perm.sign ρ = -1 ∧ ρ x.2 = y.2 ∧ ∀ b, b ≠ x.2 → vertex y.1 (ρ b) = vertex x.1 b ∧
      ∀ a, a ≠ x.2 → a ≠ b → edge y.1 (ρ a) (ρ b) = edge x.1 a b

namespace CellData

attribute [local instance] fintypeTet fintypeVertex fintypeEdge

variable (D : CellData)

/-- The first side of a cell that occurs. -/
def first (f : Set.range D.cell) : D.Tet × Fin 4 := f.2.choose

/-- The other side of a cell that occurs. -/
def second (f : Set.range D.cell) : D.Tet × Fin 4 := (D.exists_ne (D.first f)).choose

/-- The first side lies in the cell. -/
theorem cell_first (f : Set.range D.cell) : D.cell (D.first f) = f.1 := f.2.choose_spec

/-- The second side is a different one in the same cell. -/
theorem second_spec (f : Set.range D.cell) :
    D.second f ≠ D.first f ∧ D.cell (D.second f) = f.1 :=
  ⟨(D.exists_ne (D.first f)).choose_spec.1,
    (D.exists_ne (D.first f)).choose_spec.2.trans (D.cell_first f)⟩

/-- The two sides of the cells that occur are all the sides. -/
def sideEquiv : Set.range D.cell × Bool ≃ D.Tet × Fin 4 :=
  Equiv.ofBijective (fun p => if p.2 then D.second p.1 else D.first p.1) <| by
    have hcell : ∀ p : Set.range D.cell × Bool,
        D.cell (if p.2 then D.second p.1 else D.first p.1) = p.1.1 := fun p => by
      obtain ⟨f, _ | _⟩ := p
      · exact D.cell_first f
      · exact (D.second_spec f).2
    refine ⟨fun p q h => ?_, fun x => ?_⟩
    · have hf : p.1 = q.1 := Subtype.ext (((hcell p).symm.trans (congrArg D.cell h)).trans
        (hcell q))
      obtain ⟨f, i⟩ := p
      obtain ⟨g, j⟩ := q
      obtain rfl : f = g := hf
      cases i <;> cases j <;> simp only [Bool.false_eq_true, if_false, if_true] at h
      · rfl
      · exact absurd h.symm (D.second_spec f).1
      · exact absurd h (D.second_spec f).1
      · rfl
    · let f : Set.range D.cell := ⟨D.cell x, x, rfl⟩
      rcases D.eq_or_eq x (D.first f) (D.second f) (D.cell_first f) (D.second_spec f).2 with
        h | h | h
      · exact ⟨(f, false), h.symm⟩
      · exact ⟨(f, true), h.symm⟩
      · exact absurd h.symm (D.second_spec f).1

/-- Each side lies in the cell of its face. -/
theorem cell_sideEquiv (p : Set.range D.cell × Bool) : D.cell (D.sideEquiv p) = p.1.1 := by
  obtain ⟨f, _ | _⟩ := p
  · exact D.cell_first f
  · exact (D.second_spec f).2

/-- The matching of the two sides of a cell that occurs. -/
theorem exists_perm (f : Set.range D.cell) : ∃ ρ : Equiv.Perm (Fin 4),
    Equiv.Perm.sign ρ = -1 ∧ ρ (D.sideEquiv (f, false)).2 = (D.sideEquiv (f, true)).2 ∧
      ∀ b, b ≠ (D.sideEquiv (f, false)).2 →
        D.vertex (D.sideEquiv (f, true)).1 (ρ b) = D.vertex (D.sideEquiv (f, false)).1 b ∧
          ∀ a, a ≠ (D.sideEquiv (f, false)).2 → a ≠ b →
            D.edge (D.sideEquiv (f, true)).1 (ρ a) (ρ b) =
              D.edge (D.sideEquiv (f, false)).1 a b :=
  D.glue _ _ (fun h => by simpa using D.sideEquiv.injective h)
    ((D.cell_sideEquiv (f, false)).trans (D.cell_sideEquiv (f, true)).symm)

/-- The complex of the data. -/
@[reducible] def complex : TetComplex where
  Tet := D.Tet
  Face := Set.range D.cell
  Edge := D.Edge
  Vertex := D.Vertex
  fintypeTet := D.fintypeTet
  fintypeFace := (Set.finite_range D.cell).fintype
  fintypeEdge := D.fintypeEdge
  fintypeVertex := D.fintypeVertex
  side := D.sideEquiv
  perm f := (D.exists_perm f).choose
  perm_apex f := (D.exists_perm f).choose_spec.2.1
  sign_perm f := (D.exists_perm f).choose_spec.1
  vertex := D.vertex
  vertex_injective := D.vertex_injective
  vertex_perm f b hb := ((D.exists_perm f).choose_spec.2.2 b hb).1
  edge := D.edge
  edge_symm := D.edge_symm
  edge_perm f a b hab ha hb := ((D.exists_perm f).choose_spec.2.2 b hb).2 a ha hab
  ends := D.ends
  ends_edge := D.ends_edge
  exists_edge_eq := D.exists_edge_eq
  link := D.link

/-- The face of a side is its cell. -/
theorem faceOf_val (t : D.Tet) (a : Fin 4) : (D.complex.faceOf t a).1 = D.cell (t, a) := by
  conv_rhs => rw [← D.complex.side.apply_symm_apply (t, a)]
  exact (D.cell_sideEquiv _).symm

end CellData

end TetComplex

end SpineCalculus

end
