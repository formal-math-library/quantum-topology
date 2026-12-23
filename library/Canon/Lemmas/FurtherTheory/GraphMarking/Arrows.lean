/-
Markings by triangles, some edges of which are distinguished.
-/
import Canon.Surface.GraphMarking
import Canon.Surface.Marking

/-!
# Triangles with distinguished edges

The seams of a pants decomposition are the edges of a marking, and any of them may be
distinguished.

## Main definitions

* `FurtherTheory.anyArrows`: triangles in the pair of pants with any distinguished edges.
* `FurtherTheory.withArrows M D hD`: the pants decomposition `M` with the distinguished edges `D`.
-/

open scoped Manifold ContDiff
open Set Surface Surface.Planar

noncomputable section

namespace FurtherTheory

/-- The triangles in the standard pair of pants, any edges of which may be distinguished. -/
def anyArrows : GraphFamily := fun R a G D => R = 2 ∧ a = pantsHoles ∧ IsPantsSeams G ∧ D ⊆ G

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S}

/-- A pants decomposition with triangles, of which the edges in `D` are distinguished. -/
def withArrows (M : Surface.Marking X) (D : Set (Set S)) (hD : D ⊆ M.seams) :
    Marking X anyArrows where
  curves := M.curves
  points := M.points
  edges := M.seams
  distinguished := D
  finite_curves := M.finite_curves
  isSimpleClosedCurve := M.isSimpleClosedCurve
  pairwise_disjoint := M.pairwise_disjoint
  disjoint_boundary := M.disjoint_boundary
  points_subset := M.points_subset
  existsUnique_point := M.existsUnique_point
  distinguished_subset := hD
  edge_meets := M.seam_meets
  exists_chart x hx := by
    obtain ⟨φ, T, hφ, hxφ, hT, hs⟩ := M.exists_pants x hx
    refine .inl ⟨2, pantsHoles, T, {s ∈ T | φ '' s ∈ D}, φ, ⟨rfl, rfl, hT, sep_subset _ _⟩, hφ,
      hxφ, hs, ?_⟩
    ext A
    constructor
    · rintro ⟨hA, hAφ⟩
      obtain ⟨s, hsT, rfl⟩ := hs.subset ⟨hD hA, hAφ⟩
      exact ⟨s, ⟨hsT, hA⟩, rfl⟩
    · rintro ⟨s, ⟨hsT, hA⟩, rfl⟩
      exact ⟨hA, (hs.superset ⟨s, hsT, rfl⟩).2⟩

end FurtherTheory
