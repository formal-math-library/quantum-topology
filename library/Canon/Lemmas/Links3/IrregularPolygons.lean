/-
Two closed polygons in Euclidean 3-space without a regular projection, and their shadows.
-/
import Canon.Lemmas.Diagram.PolygonExamples

/-!
# Polygons without a regular projection

* `vertexOver_coincidence`: the pentagon `vertexOver` has exactly two places with the same shadow, a
  vertex and the middle of an edge.
* `tripleHexagon`: a closed hexagon, three edges of which cross over one point; by
  `tripleHexagon_coincidence` no other places have the same shadow.
-/

namespace Published3.PolygonLink

open Diagram Diagram.PolygonWitness Diagram.PolygonExamples

/-- Two different places of the pentagon `vertexOver` with the same shadow are the vertex `3` and
the middle of the edge `0`. -/
theorem vertexOver_coincidence {i i' : Fin 5} {s s' : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (hs' : s' ∈ Set.Ico (0 : ℝ) 1)
    (h : polygonShadow (polygonPoint (single vertexOver) (⟨0, i⟩, s)) =
      polygonShadow (polygonPoint (single vertexOver) (⟨0, i'⟩, s'))) :
    (i = i' ∧ s = s') ∨ (i = 3 ∧ s = 0 ∧ i' = 0 ∧ s' = 1 / 2) ∨
      (i = 0 ∧ s = 1 / 2 ∧ i' = 3 ∧ s' = 0) := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hs0', hs1'⟩ := hs'
  have h0 : polygonPoint (single vertexOver) (⟨0, i⟩, s) 0 =
      polygonPoint (single vertexOver) (⟨0, i'⟩, s') 0 := congrArg Prod.fst h
  have h1 : polygonPoint (single vertexOver) (⟨0, i⟩, s) 1 =
      polygonPoint (single vertexOver) (⟨0, i'⟩, s') 1 := congrArg Prod.snd h
  rw [polygonPoint_apply, polygonPoint_apply] at h0 h1
  fin_cases i <;> fin_cases i' <;> simp [vertexOver] at h0 h1 <;>
    first
    | exact Or.inl ⟨rfl, by linarith⟩
    | exact Or.inr (Or.inl ⟨rfl, by linarith, rfl, by linarith⟩)
    | exact Or.inr (Or.inr ⟨rfl, by linarith, rfl, by linarith⟩)
    | (exfalso; linarith)

/-- The closed hexagon with vertices `(2,0,0)`, `(-2,0,0)`, `(-1,2,1)`, `(1,-2,1)`, `(-1,-2,2)`,
`(1,2,2)`: the shadows of its edges `0`, `2` and `4` cross at the origin. -/
def tripleHexagon : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[2, 0, 0], !₂[-2, 0, 0], !₂[-1, 2, 1], !₂[1, -2, 1], !₂[-1, -2, 2], !₂[1, 2, 2]]

/-- The middles of the edges `0`, `2` and `4` of the hexagon lie over the origin. -/
theorem tripleHexagon_shadow {i : Fin 6} (hi : i = 0 ∨ i = 2 ∨ i = 4) :
    polygonShadow (polygonPoint (single tripleHexagon) (⟨0, i⟩, 1 / 2)) = (0, 0) := by
  rcases hi with rfl | rfl | rfl
  all_goals
    refine Prod.ext ?_ ?_
    all_goals
      simp [polygonShadow, polygonPoint_apply, tripleHexagon]
      try norm_num

/-- Two different places of the hexagon with the same shadow lie over the origin. -/
theorem tripleHexagon_coincidence {i i' : Fin 6} {s s' : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (hs' : s' ∈ Set.Ico (0 : ℝ) 1)
    (h : polygonShadow (polygonPoint (single tripleHexagon) (⟨0, i⟩, s)) =
      polygonShadow (polygonPoint (single tripleHexagon) (⟨0, i'⟩, s'))) :
    (i = i' ∧ s = s') ∨
      polygonShadow (polygonPoint (single tripleHexagon) (⟨0, i⟩, s)) = (0, 0) := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hs0', hs1'⟩ := hs'
  have h0 : polygonPoint (single tripleHexagon) (⟨0, i⟩, s) 0 =
      polygonPoint (single tripleHexagon) (⟨0, i'⟩, s') 0 := congrArg Prod.fst h
  have h1 : polygonPoint (single tripleHexagon) (⟨0, i⟩, s) 1 =
      polygonPoint (single tripleHexagon) (⟨0, i'⟩, s') 1 := congrArg Prod.snd h
  rw [polygonPoint_apply, polygonPoint_apply] at h0 h1
  fin_cases i <;> fin_cases i' <;> simp [tripleHexagon] at h0 h1 <;>
    first
    | exact Or.inl ⟨rfl, by linarith⟩
    | (exfalso; linarith)
    | (obtain rfl : s = 1 / 2 := by linarith
       exact Or.inr (tripleHexagon_shadow (by simp)))

end Published3.PolygonLink
