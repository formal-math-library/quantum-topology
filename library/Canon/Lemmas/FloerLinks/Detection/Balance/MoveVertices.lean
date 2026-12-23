/-
The vertices of the squares under a move of cubes.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.CubeMove
import Canon.Lemmas.FloerLinks.Detection.Tongue.Sampled

/-!
# What moved cubes change

Cubes that move across a level change the vertices of the squares only among their own corners
(`FloerLinks.Detection.mem_vertices_cubeMove`).

## Main definitions

* `FloerLinks.Detection.cubeVertices`: the corners of some cubes.
-/

open Grid.Cubical

namespace FloerLinks.Detection

variable {X : Finset Square} {lev : Square → ℕ} {m : ℕ} {K : Finset Vertex}

/-- The corners of the cubes of a set. -/
def cubeVertices (K : Finset Vertex) : Finset Vertex :=
  K.biUnion fun c => Finset.univ.image (cubeCorner c)

/-- The vertices of the outer faces are corners of the cubes. -/
theorem squareVertices_subset_cubeVertices {s : Square} (h : s ∈ outerFaces K) :
    squareVertices s ⊆ cubeVertices K := by
  simp only [outerFaces, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
    true_and] at h
  obtain ⟨⟨c, hc, f, rfl⟩, -⟩ := h
  intro v hv
  refine Finset.mem_biUnion.2 ⟨c, hc, ?_⟩
  obtain ⟨x, y, z⟩ := c
  simp only [squareVertices, Finset.mem_insert, Finset.mem_singleton] at hv
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists, Bool.exists_bool]
  fin_cases f <;> rcases hv with rfl | rfl | rfl | rfl <;>
    simp [cubeFace, cubeCorner, Square.top, Square.middle₁, Square.middle₂]

/-- Squares off the outer faces are not touched by a move. -/
theorem mem_cubeMove_of_notMem {s : Square} (h : s ∉ outerFaces K) :
    s ∈ cubeMove X lev m K ↔ s ∈ X := by
  simp [cubeMove, h]

/-- Off the corners of the cubes the move keeps the vertices of the squares. -/
theorem mem_vertices_cubeMove {v : Vertex} (hv : v ∉ cubeVertices K) :
    v ∈ (cubeMove X lev m K).biUnion squareVertices ↔ v ∈ X.biUnion squareVertices := by
  simp only [Finset.mem_biUnion]
  constructor <;> rintro ⟨s, hs, hvs⟩ <;>
    have hf : s ∉ outerFaces K := fun hf => hv (squareVertices_subset_cubeVertices hf hvs)
  exacts [⟨s, (mem_cubeMove_of_notMem hf).1 hs, hvs⟩, ⟨s, (mem_cubeMove_of_notMem hf).2 hs, hvs⟩]

end FloerLinks.Detection
