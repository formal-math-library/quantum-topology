/-
A drawn diagram of three separate curls.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ExampleDiagrams

/-!
# Three curls side by side

An example of an uncoloured diagram with three crossings and three components, numbered from the
right, so that the crossing of the last number is the one at the left.

* `FoamCat.threeCurls`: the diagram.
-/

open GlFoam GlFoam.Witness

namespace FoamCat

/-- The starts of the segments of three curls, six segments each. -/
def threeCurlsTail : Fin 18 → ℤ × ℤ :=
  ![(0, 0), (2, 2), (3, 1), (2, 0), (0, 2), (-1, 1),
    (6, 0), (8, 2), (9, 1), (8, 0), (6, 2), (5, 1),
    (12, 0), (14, 2), (15, 1), (14, 0), (12, 2), (11, 1)]

/-- The ends of the segments of three curls. -/
def threeCurlsHead : Fin 18 → ℤ × ℤ :=
  ![(2, 2), (3, 1), (2, 0), (0, 2), (-1, 1), (0, 0),
    (8, 2), (9, 1), (8, 0), (6, 2), (5, 1), (6, 0),
    (14, 2), (15, 1), (14, 0), (12, 2), (11, 1), (12, 0)]

/-- The corners of the three crossings. -/
def threeCurlsCorners : Fin 3 → List (ℤ × ℤ) :=
  ![[(12, 0), (14, 2), (14, 0), (12, 2)], [(6, 0), (8, 2), (8, 0), (6, 2)],
    [(0, 0), (2, 2), (2, 0), (0, 2)]]

/-- Two segments of the curls cross at a crossing or pass the criterion for segments. -/
theorem threeCurls_apart : ∀ e e' : Fin 18, e ≠ e' →
    (∃ c : Fin 3, (![12, 6, 0] : Fin 3 → Fin 18) c = e ∧ (![15, 9, 3] : Fin 3 → Fin 18) c = e' ∨
      (![12, 6, 0] : Fin 3 → Fin 18) c = e' ∧ (![15, 9, 3] : Fin 3 → Fin 18) c = e) ∨
      Apart (threeCurlsTail e) (threeCurlsHead e) (threeCurlsTail e') (threeCurlsHead e') ∨
      Apart (threeCurlsTail e') (threeCurlsHead e') (threeCurlsTail e) (threeCurlsHead e) := by
  decide +kernel

/-- A segment away from a crossing passes the criterion for the square of that crossing. -/
theorem threeCurls_outside : ∀ (c : Fin 3) (e : Fin 18),
    e ≠ (![12, 6, 0] : Fin 3 → Fin 18) c → e ≠ (![15, 9, 3] : Fin 3 → Fin 18) c →
      ∃ t ∈ [((1 : ℤ), (0 : ℤ), (2 : ℤ)), (1, 0, 8), (1, 0, 14), (-1, 0, 0), (-1, 0, -6),
          (-1, 0, -12)],
        OutsideBox (threeCurlsCorners c) (threeCurlsTail e) (threeCurlsHead e)
          t.1 t.2.1 t.2.2 := by
  decide +kernel

/-- Three positive curls of colour one side by side, numbered from the right. -/
noncomputable abbrev threeCurls : DrawnDiagram where
  numEdges := 18
  tail e := intPoint (threeCurlsTail e)
  head e := intPoint (threeCurlsHead e)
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
  numCrossings := 3
  overEdge := ![12, 6, 0]
  underEdge := ![15, 9, 3]
  crossing_injective := by decide
  crosses c := by
    have half : ∀ {P Q : ℝ × ℝ}, (1 / 2 : ℝ) • P + (1 / 2 : ℝ) • Q ∈ openSegment ℝ P Q :=
      fun {P Q} => ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    fin_cases c <;>
      (refine ⟨by simp [det2, intPoint, threeCurlsTail, threeCurlsHead] <;> norm_num, _, half, ?_⟩
       convert half using 1
       simp [intPoint, threeCurlsTail, threeCurlsHead] <;> ring)
  meet e e' h hc := by
    rcases threeCurls_apart e e' h with ⟨c, h'⟩ | h' | h'
    · rcases h' with h' | h'
      · exact absurd h' (hc c).1
      · exact absurd h' (hc c).2
    · exact segment_meet_of_apart h'
    · rw [Set.inter_comm (segment ℝ _ _), Set.inter_comm ({intPoint _, intPoint _} : Set (ℝ × ℝ))]
      exact segment_meet_of_apart h'
  quad_edge c e h1 h2 := by
    obtain ⟨t, -, ht⟩ := threeCurls_outside c e h1 h2
    have hl : ∀ c : Fin 3, threeCurlsCorners c =
        [threeCurlsTail (![12, 6, 0] c), threeCurlsHead (![12, 6, 0] c),
          threeCurlsTail (![15, 9, 3] c), threeCurlsHead (![15, 9, 3] c)] := by
      decide
    have := hull_inter_segment_of_outside ht
    rw [hl c] at this
    convert this using 3 <;> ext x <;> simp [eq_comm]
  quad_quad c c' h := by
    have band : ∀ c : Fin 3, ∀ z ∈ convexHull ℝ
        ({intPoint (threeCurlsTail (![12, 6, 0] c)), intPoint (threeCurlsHead (![12, 6, 0] c)),
          intPoint (threeCurlsTail (![15, 9, 3] c)), intPoint (threeCurlsHead (![15, 9, 3] c))} :
          Set (ℝ × ℝ)),
        ((![12, 6, 0] : Fin 3 → ℝ) c) ≤ z.1 ∧ z.1 ≤ (![12, 6, 0] : Fin 3 → ℝ) c + 2 := by
      intro c z hz
      refine convexHull_min (t := {z : ℝ × ℝ | (![12, 6, 0] : Fin 3 → ℝ) c ≤ z.1 ∧
        z.1 ≤ (![12, 6, 0] : Fin 3 → ℝ) c + 2}) ?_ ?_ hz
      · rintro w (rfl | rfl | rfl | rfl) <;> fin_cases c <;>
          simp [intPoint, threeCurlsTail, threeCurlsHead] <;> norm_num
      · rintro u ⟨hu, hu'⟩ v ⟨hv, hv'⟩ a b ha hb hab
        obtain rfl : a = 1 - b := by linarith
        constructor <;> simp <;> nlinarith
    have apart : ∀ c c' : Fin 3, c ≠ c' →
        (![12, 6, 0] : Fin 3 → ℝ) c + 2 < (![12, 6, 0] : Fin 3 → ℝ) c' ∨
          (![12, 6, 0] : Fin 3 → ℝ) c' + 2 < (![12, 6, 0] : Fin 3 → ℝ) c := by
      intro c c' h
      fin_cases c <;> fin_cases c' <;> first | exact absurd rfl h | norm_num
    rintro z ⟨hz, hz'⟩
    obtain ⟨h1, h2⟩ := band c z hz
    obtain ⟨h3, h4⟩ := band c' z hz'
    rcases apart c c' h with h' | h' <;> exfalso <;> linarith

end FoamCat
