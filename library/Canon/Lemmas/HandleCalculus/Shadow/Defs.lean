/-
Auxiliary notions for the existence of shadows.
-/
import Canon.Topology.PiecewiseLinear.LocallyFlat
import Canon.Topology.PiecewiseLinear.PointKind

/-!
# Auxiliary notions for the existence of shadows

Decompositions of a neighbourhood of a polyhedron of dimension two in a four-dimensional
polyhedron into cells dual to its simplices, and local models of a polyhedron in it.

## Main definitions

* `HandleCalculus.Shadow.IsLocalModel`: a chart in which a polyhedron is a model in a hyperplane.
* `HandleCalculus.Shadow.BlockDecomposition`: the dual cells.
-/

noncomputable section

namespace HandleCalculus.Shadow

open Set Topology Geometry SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Near `x` the set `X` is the model `m` in a hyperplane of `W`: a PL cube in `W` centred at
`x`, a neighbourhood of `x` in `W`, in which `X` consists of the points with last coordinate zero
whose first three coordinates lie in `m`. -/
def IsLocalModel (X W : Set E) (m : Set (Fin 3 → ℝ)) (x : E) : Prop :=
  ∃ g : (Fin 4 → ℝ) → E, IsPLEmbeddingOn (Icc (-1) 1) g ∧ g 0 = x ∧
    g '' Icc (-1) 1 ⊆ W ∧ g '' Icc (-1) 1 ∈ 𝓝[W] x ∧
      ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, g p ∈ X ↔ p 3 = 0 ∧ Fin.init p ∈ m

/-- A decomposition of `N ⊆ W` into four-cells dual to the vertices of an abstract complex of
dimension at most two, meeting as the simplices do: the cells of two simplices meet in the cell
of their union, if this is a simplex, and nowhere otherwise, the cell of a simplex with `k`
vertices is a PL cube of dimension `5 - k`, and near its interior points `W` consists of the
four-cells at its vertices. -/
structure BlockDecomposition (W N : Set E) where
  /-- The simplices. -/
  simplices : Finset (Finset E)
  /-- The cell of a simplex. -/
  cell : Finset E → Set E
  /-- A simplex has a vertex. -/
  nonempty_of_mem : ∀ s ∈ simplices, s.Nonempty
  /-- There are no simplices of dimension above two. -/
  card_le : ∀ s ∈ simplices, s.card ≤ 3
  /-- A face of a simplex is a simplex. -/
  down_closed : ∀ s ∈ simplices, ∀ t ⊆ s, t.Nonempty → t ∈ simplices
  /-- There is a simplex. -/
  simplices_nonempty : simplices.Nonempty
  /-- `N` is the union of the cells. -/
  iUnion_cell : ⋃ s ∈ simplices, cell s = N
  /-- `N` lies in `W`. -/
  subset : N ⊆ W
  /-- Cells of simplices that span a simplex meet in its cell. -/
  cell_inter : open scoped Classical in
    ∀ s ∈ simplices, ∀ t ∈ simplices, s ∪ t ∈ simplices → cell s ∩ cell t = cell (s ∪ t)
  /-- Cells of simplices that span no simplex are disjoint. -/
  disjoint_cell : open scoped Classical in
    ∀ s ∈ simplices, ∀ t ∈ simplices, s ∪ t ∉ simplices → Disjoint (cell s) (cell t)
  /-- The chart of a cell: the cells of larger simplices lie on its boundary, and near the image
  of an interior point `W` is covered by the cells of the vertices. -/
  exists_chart : ∀ s ∈ simplices, ∀ n : ℕ, n + s.card = 5 → ∃ φ : (Fin n → ℝ) → E,
    IsPLEmbeddingOn (Icc (-1) 1) φ ∧ φ '' Icc (-1) 1 = cell s ∧
      (∀ t ∈ simplices, s ⊂ t → cell t ⊆ φ '' {p ∈ Icc (-1) 1 | ∃ i, |p i| = 1}) ∧
      ∀ p ∈ Icc (-1 : Fin n → ℝ) 1, (∀ i, |p i| < 1) →
        (⋃ v ∈ s, cell {v}) ∈ 𝓝[W] (φ p)
  /-- The chart of a four-cell may be taken with all other cells inside its top facet. -/
  exists_vertexChart : ∀ v : E, {v} ∈ simplices → ∃ φ : (Fin 4 → ℝ) → E,
    IsPLEmbeddingOn (Icc (-1) 1) φ ∧ φ '' Icc (-1) 1 = cell {v} ∧
      (∀ t ∈ simplices, ({v} : Finset E) ⊂ t →
        cell t ⊆ φ '' {p ∈ Icc (-1) 1 | p 3 = 1 ∧ ∀ i, i ≠ 3 → |p i| < 1}) ∧
      ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, (∀ i, |p i| < 1) → cell {v} ∈ 𝓝[W] (φ p)

end HandleCalculus.Shadow
