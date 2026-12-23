/-
A drawn diagram with two crossings that share a corner.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ExampleDiagrams

/-!
# Crossings with a common corner

A knot diagram of eleven segments with two crossings in rectangles that touch at one corner, through
which the first over segment runs straight into the second.

* `FoamCat.sharedCorner`: this diagram.
-/

open GlFoam GlFoam.Witness

namespace FoamCat

/-- The points at which the segments of the diagram start. -/
def sharedTail : Fin 11 → ℤ × ℤ :=
  ![(0, 0), (2, 2), (6, 4), (7, 3), (6, 2), (2, 4), (-3, 4), (-3, -2), (2, 0), (0, 2), (-1, 1)]

/-- The points at which the segments of the diagram end. -/
def sharedHead : Fin 11 → ℤ × ℤ :=
  ![(2, 2), (6, 4), (7, 3), (6, 2), (2, 4), (-3, 4), (-3, -2), (2, 0), (0, 2), (-1, 1), (0, 0)]

/-- The corners of the two rectangles. -/
def sharedCorners : Fin 2 → List (ℤ × ℤ) :=
  ![[(0, 0), (2, 2), (2, 0), (0, 2)], [(2, 2), (6, 4), (6, 2), (2, 4)]]

/-- Segments that do not cross pass the criterion for segments. -/
theorem shared_apart : ∀ e e' : Fin 11, e ≠ e' →
    (e = 0 ∧ e' = 8 ∨ e = 8 ∧ e' = 0 ∨ e = 1 ∧ e' = 4 ∨ e = 4 ∧ e' = 1) ∨
      Apart (sharedTail e) (sharedHead e) (sharedTail e') (sharedHead e') ∨
      Apart (sharedTail e') (sharedHead e') (sharedTail e) (sharedHead e) := by
  decide +kernel

/-- A segment away from a crossing passes the criterion for the rectangle of that crossing. -/
theorem shared_outside : ∀ (c : Fin 2) (e : Fin 11), e ≠ ![0, 1] c → e ≠ ![8, 4] c →
    ∃ t ∈ [((1 : ℤ), (0 : ℤ), (2 : ℤ)), (-1, 0, 0), (0, 1, 2), (0, -1, 0), (1, 1, 4),
        (1, 0, 6), (0, 1, 4), (-1, 0, -2), (0, -1, -2), (-1, -1, -4)],
      OutsideBox (sharedCorners c) (sharedTail e) (sharedHead e) t.1 t.2.1 t.2.2 := by
  decide +kernel

/-- A knot diagram, coloured one, with two crossings in rectangles that have the corner `(2, 2)` in
common. -/
noncomputable def sharedCorner : DrawnDiagram where
  numEdges := 11
  tail e := intPoint (sharedTail e)
  head e := intPoint (sharedHead e)
  colour _ := 1
  colour_pos _ := one_pos
  tail_ne_head e := intPoint_injective.ne (by fin_cases e <;> decide)
  existsUnique_next e := by
    simp only [intPoint_injective.eq_iff, ExistsUnique]
    fin_cases e <;> decide
  existsUnique_prev e := by
    simp only [intPoint_injective.eq_iff, ExistsUnique]
    fin_cases e <;> decide
  colour_next _ _ _ := rfl
  numCrossings := 2
  overEdge := ![0, 1]
  underEdge := ![8, 4]
  crossing_injective := by decide
  crosses c := by
    fin_cases c
    · refine ⟨by simp [det2, intPoint, sharedTail, sharedHead], (1, 1), ?_, ?_⟩ <;>
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩ <;>
          simp [intPoint, sharedTail, sharedHead]
    · refine ⟨by simp [det2, intPoint, sharedTail, sharedHead]; norm_num, (4, 3), ?_, ?_⟩ <;>
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩ <;>
          simp [intPoint, sharedTail, sharedHead] <;> norm_num
  meet e e' h hc := by
    rcases shared_apart e e' h with h' | h' | h'
    · exfalso
      have h0 := hc 0
      have h1 := hc 1
      rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at h0 h1
    · exact segment_meet_of_apart h'
    · rw [Set.inter_comm (segment ℝ _ _), Set.inter_comm ({intPoint _, intPoint _} : Set (ℝ × ℝ))]
      exact segment_meet_of_apart h'
  quad_edge c e h1 h2 := by
    obtain ⟨t, -, ht⟩ := shared_outside c e h1 h2
    have hset : intPoint '' {z | z ∈ sharedCorners c} =
        ({intPoint (sharedTail (![0, 1] c)), intPoint (sharedHead (![0, 1] c)),
          intPoint (sharedTail (![8, 4] c)), intPoint (sharedHead (![8, 4] c))} :
          Set (ℝ × ℝ)) := by
      have hl : ∀ c, sharedCorners c = [sharedTail (![0, 1] c), sharedHead (![0, 1] c),
          sharedTail (![8, 4] c), sharedHead (![8, 4] c)] := by
        decide
      rw [hl]
      ext x
      simp [eq_comm]
    have := hull_inter_segment_of_outside ht
    rw [hset] at this
    exact this
  quad_quad c c' h := by
    let Q : Fin 2 → Set (ℝ × ℝ) := fun c =>
      {intPoint (sharedTail (![0, 1] c)), intPoint (sharedHead (![0, 1] c)),
        intPoint (sharedTail (![8, 4] c)), intPoint (sharedHead (![8, 4] c))}
    have low : convexHull ℝ (Q 0) ⊆ Set.Iic 2 ×ˢ Set.Iic 2 :=
      convexHull_min (by rintro w (rfl | rfl | rfl | rfl) <;>
        simp [intPoint, sharedTail, sharedHead]) ((convex_Iic _).prod (convex_Iic _))
    have high : convexHull ℝ (Q 1) ⊆ Set.Ici 2 ×ˢ Set.Ici 2 :=
      convexHull_min (by rintro w (rfl | rfl | rfl | rfl) <;>
        simp [intPoint, sharedTail, sharedHead] <;> norm_num)
        ((convex_Ici _).prod (convex_Ici _))
    have hmem : ∀ c, ((2, 2) : ℝ × ℝ) ∈ Q c := fun c => by
      fin_cases c <;> simp [Q, intPoint, sharedTail, sharedHead]
    show convexHull ℝ (Q c) ∩ convexHull ℝ (Q c') ⊆ Q c ∩ Q c'
    rintro z ⟨hz, hz'⟩
    obtain rfl : z = (2, 2) := by
      fin_cases c <;> fin_cases c'
      · exact absurd rfl h
      · exact Prod.ext (le_antisymm (low hz).1 (high hz').1) (le_antisymm (low hz).2 (high hz').2)
      · exact Prod.ext (le_antisymm (low hz').1 (high hz).1) (le_antisymm (low hz').2 (high hz).2)
      · exact absurd rfl h
    exact ⟨hmem c, hmem c'⟩

end FoamCat
