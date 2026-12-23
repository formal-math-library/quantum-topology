/-
Marks with which the tangle of a diagram reads as its word with curls at the extrema.
-/
import Canon.Kontsevich.Combinatorial.Diagram
import Canon.Lemmas.Diagram.SlicedOrientable
import Canon.Lemmas.Kontsevich.Combinatorial.WordMarks

/-!
# The word of a parenthesised diagram

A closed tangle drawn by a decomposed parenthesised diagram reads, with suitable marks, as the
word of slabs of the diagram with curls at its extrema.

## Main definitions

* `Kontsevich.ParenthesizedDiagram.window`: the slabs of one level.
* `Kontsevich.ParenthesizedDiagram.slabWord`: the slabs of the diagram, read upwards.
* `Kontsevich.ParenthesizedDiagram.capsAbove`: the number of maxima above a level.

## Main statements

* `Kontsevich.ParenthesizedDiagram.Draws.exists_marks`.
-/

open Autonomous.WordCat TangleB Diagram.Sliced
open Diagram (Elementary)

namespace Kontsevich

/-- The ends of an oriented row that begins with strands and a maximum. -/
theorem le_length_of_orientedRow_max {r : List Elementary} : ∀ {i : ℕ} {t b : List Bool},
    orientedRow (List.replicate i .id ++ .max :: r) t b = true →
      i ≤ t.length ∧ i + 2 ≤ b.length
  | 0, t, b, h => by
    match b, h with
    | [], h => simp [orientedRow] at h
    | [_], h => simp [orientedRow] at h
    | _ :: _ :: b, _ => simp
  | i + 1, t, b, h => by
    match t, b, h with
    | [], _, h => simp [List.replicate_succ, orientedRow] at h
    | _ :: _, [], h => simp [List.replicate_succ, orientedRow] at h
    | x :: t, y :: b, h =>
      simp only [List.replicate_succ, List.cons_append, orientedRow, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := le_length_of_orientedRow_max h.2
      simp only [List.length_cons]
      omega

/-- Every row of an orientation is oriented. -/
theorem orientedRow_of_isOrientation : ∀ {w : List (List Elementary)} {o : List (List Bool)},
    IsOrientation w o → ∀ {j : ℕ} (hj : j < w.length),
      orientedRow w[j] (o.getD j []) (o.getD (j + 1) []) = true
  | [], _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _ :: _, [], h, _, _ => absurd h (by simp [IsOrientation])
  | _ :: _, [_], h, _, _ => absurd h (by simp [IsOrientation])
  | _ :: _, _ :: _ :: _, h, 0, _ => by simpa [List.getD] using h.1
  | _ :: _, _ :: _ :: _, h, j + 1, hj => by
    simpa [List.getD] using orientedRow_of_isOrientation h.2 (j := j) (by simpa using hj)

namespace ParenthesizedDiagram

variable {k : ℕ} (D : ParenthesizedDiagram k)

/-- The slabs of the level `j`: none for a move of brackets and below the last level. -/
def window (j : ℕ) : List (Slab RibbonCat.sig) :=
  (D.levels[j]?.bind (D.slab j)).toList

/-- The slabs of the diagram, read upwards. -/
def slabWord : List (Slab RibbonCat.sig) :=
  ((List.range D.levels.length).map D.window).reverse.flatten

/-- The number of maxima above the level `j`. -/
def capsAbove (j : ℕ) : ℕ :=
  ((List.range j).map fun i => Plat.numCaps (D.window i)).sum

variable {D} {T : TangleB 0 k}

/-- **The marks of a drawn diagram.** If `comp` gives the components of the maxima, numbered
from the top, then the tangle of the diagram reads with marks as the word of the diagram with
`N j` curls below the maximum `j` and the corrections at the extrema; on each component the sum
of the multiplicities is the sum of the numbers of its maxima up to one for each slab. -/
theorem Draws.exists_marks (hT : D.Draws T) (comp : ℕ → Fin k)
    (hcomp : ∀ (j : ℕ) (hj : j < D.levels.length) (t : FreeMagma Unit) (i : ℕ)
      {hi : i < t.length}, D.levels[j] = .cap t i (hi := hi) → (j + 1,
          i) ∈ D.walk (comp (D.capsAbove j)))
    (N : ℕ → ℤ) :
    ∃ M : List (Mark 0 k), M.Nodup ∧
      T.IsWordIn 0 T.width 0 T.height M (Plat.twistedSlabs N D.slabWord) ∧
      ∀ κ, |markSum M (Sum.inr κ) -
          ∑ j ∈ Finset.range (Plat.numCaps D.slabWord), if comp j = κ then N j else 0| ≤
        (D.slabWord.length : ℤ) := by
  obtain ⟨z, hz, hout, hlev⟩ := hT
  have hwin : ∀ j < D.levels.length,
      T.IsWordIn 0 T.width (z (j + 1)) (z j) [] (D.window j) := fun j hj => by
    simpa [window, List.getElem?_eq_getElem hj] using (hlev ⟨j, hj⟩).2.1
  refine Plat.exists_marks_twistedSlabs z D.window comp N hz hout hwin fun j hj => ?_
  cases hl : D.levels[j] with
  | @crossing p t i hp =>
    exact Or.inl (by simp [window, List.getElem?_eq_getElem hj, hl, slab, Plat.numCaps])
  | @cup t i hp =>
    exact Or.inl (by simp [window, List.getElem?_eq_getElem hj, hl, slab, Plat.numCaps])
  | @move r t i A B C hp =>
    exact Or.inl (by simp [window, List.getElem?_eq_getElem hj, hl, slab, Plat.numCaps])
  | @cap t i hp =>
    have hmem := hcomp j hj t i hl
    -- the left word of the maximum has `i` letters, and the cut below it is above a level
    have hrow := orientedRow_of_isOrientation D.isOrientation (j := j) (by simpa using hj)
    rw [List.getElem_map, hl, Level.Shape.row, List.append_assoc, List.singleton_append] at hrow
    have hlen := (le_length_of_orientedRow_max hrow).1
    have hj' : j + 1 < D.levels.length := by
      have := D.covers.mem_iff.1 (List.mem_flatten.2 ⟨_, (List.mem_ofFn' _ _).2 ⟨_, rfl⟩, hmem⟩)
      simp only [Level.cutPoints, List.mem_flatMap, List.mem_range, List.mem_map] at this
      obtain ⟨a, ha, b, -, hab⟩ := this
      obtain rfl : a = j + 1 := congrArg Prod.fst hab
      exact ha
    refine Or.inr ⟨(D.signs j).take i, D.isUp (j + 1, i), (D.signs j).drop i,
      by simp [window, List.getElem?_eq_getElem hj, hl, slab], ?_⟩
    have := (hlev ⟨j + 1, hj'⟩).2.2 _ _ hmem
    rwa [List.length_take, signs, List.length_map, Nat.min_eq_left hlen]

end ParenthesizedDiagram

end Kontsevich
