/-
The cuts of a diagram with a ring put round one of its strands.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramEdges
import Canon.Lemmas.Kontsevich.Combinatorial.Insertion.Levels

/-!
# The cuts of a diagram with a ring inserted

A ring round the strand at the point `p` of the cut `j`, with bracketing `t`, of a diagram `D`
takes six levels put in at that cut.  The cut `j` is then doubled and five cuts with two points
more come between the two copies.

* `Kontsevich.ParenthesizedDiagram.IsRingSite`: a place where a ring can be put.
* `Kontsevich.ParenthesizedDiagram.insertLevels`, `Kontsevich.ParenthesizedDiagram.insertDirs`,
  `Kontsevich.ParenthesizedDiagram.insertWalk`: the levels, directions and walks afterwards.
* `Kontsevich.ParenthesizedDiagram.IsRingSite.chained`,
  `Kontsevich.ParenthesizedDiagram.IsRingSite.isOrientation`: they fit.
-/

open Kontsevich.Level.Shape (ringShape ringShapes ringDirs passPlace midPlace ringPath)

namespace Diagram

/-- Directions that fit every row of a word are an orientation of it. -/
theorem Sliced.isOrientation_of_forall {w : List (List Elementary)} {o : List (List Bool)}
    (hlen : o.length = w.length + 1)
    (h : ∀ r (hr : r < w.length),
      Sliced.orientedRow w[r] (o.getD r []) (o.getD (r + 1) []) = true) :
    Sliced.IsOrientation w o := by
  induction w generalizing o with
  | nil =>
    rcases o with _ | ⟨x, _ | ⟨y, o⟩⟩ <;> simp at hlen
    trivial
  | cons s w ih =>
    rcases o with _ | ⟨x, _ | ⟨y, o⟩⟩
    · simp at hlen
    · simp at hlen
    refine ⟨?_, ih (by simpa using hlen) fun r hr => ?_⟩
    · exact h 0 (Nat.succ_pos _)
    · exact h (r + 1) (Nat.succ_lt_succ hr)

end Diagram

namespace Kontsevich.ParenthesizedDiagram

variable {k : ℕ}

/-- A place for a ring in a diagram: the cut `j` has the bracketing `t` and the strand through its
point `p` is directed downwards. -/
structure IsRingSite (D : ParenthesizedDiagram k) (j : ℕ) (t : FreeMagma Unit) (p : ℕ) : Prop where
  /-- The cut lies above a level. -/
  lt_length : j < D.levels.length
  /-- The bracketing of the cut. -/
  above_eq : (D.levels[j]'lt_length).above = (t : NonAssocWord Unit)
  /-- The point is one of the cut. -/
  lt_leaves : p < t.length
  /-- The strand is directed downwards. -/
  down : D.isUp (j, p) = false

/-- The levels with a ring put in. -/
def insertLevels (D : ParenthesizedDiagram k) (j : ℕ) (t : FreeMagma Unit) (p : ℕ)
    (hp : p < t.length) : List Level.Shape :=
  D.levels.take j ++ ringShapes t p hp ++ D.levels.drop j

/-- The directions along the cuts with a ring put in. -/
def insertDirs (D : ParenthesizedDiagram k) (j p : ℕ) : List (List Bool) :=
  D.dirs.take (j + 1) ++ List.replicate 5 (ringDirs (D.dirs.getD j []) p) ++ D.dirs.drop j

/-- The place of a point of an old cut, the lower copy of the cut `j` taken. -/
def shiftCut (j : ℕ) (x : ℕ × ℕ) : ℕ × ℕ := if x.1 < j then x else (x.1 + 6, x.2)

/-- The points through which the old strand at the point `b` of the cut `j` runs, from the top. -/
def ringColumn (j p b : ℕ) : List (ℕ × ℕ) :=
  (List.range 7).map fun a => (j + a, passPlace p a b)

/-- The points that replace a point of a walk. -/
def insertPoint (D : ParenthesizedDiagram k) (j p : ℕ) (x : ℕ × ℕ) : List (ℕ × ℕ) :=
  if x.1 = j then
    if D.isUp x then (ringColumn j p x.2).reverse else ringColumn j p x.2
  else [shiftCut j x]

/-- The walks with a ring put in: the ring is the last component. -/
def insertWalk (D : ParenthesizedDiagram k) (j p : ℕ) : Fin (k + 1) → List (ℕ × ℕ) :=
  Fin.snoc (fun c => (D.walk c).flatMap (D.insertPoint j p))
    ((ringPath p).map fun z => (j + 1 + z.1, z.2))

namespace IsRingSite

variable {D : ParenthesizedDiagram k} {j p : ℕ} {t : FreeMagma Unit} (h : D.IsRingSite j t p)
include h

/-- The number of points of the cut of the ring. -/
theorem length_dirs_cut : (D.dirs.getD j []).length = t.length := by
  rw [D.length_dirs h.lt_length, Level.Shape.cutWidth_eq h.lt_length, h.above_eq]
  rfl

/-- The cut of a ring is not the first one. -/
theorem one_le : 1 ≤ j := by
  by_contra hj
  obtain rfl : j = 0 := by omega
  have hb := D.brackets
  have hl := h.lt_length
  rcases hls : D.levels with _ | ⟨l, ls⟩
  · simp [hls] at hl
  · simp only [hls, List.map_cons, List.cons_append, List.cons.injEq] at hb
    have := h.above_eq
    simp only [hls, List.getElem_cons_zero] at this
    rw [this] at hb
    exact WithOne.coe_ne_one hb.1

/-- A ring adds six levels. -/
theorem length_insertLevels :
    (D.insertLevels j t p h.lt_leaves).length = D.levels.length + 6 := by
  have := h.lt_length
  simp [insertLevels, Level.Shape.ringShapes]
  omega

/-- A ring adds six cuts. -/
theorem length_insertDirs : (D.insertDirs j p).length = D.levels.length + 7 := by
  have := h.lt_length
  have hd : D.dirs.length = D.levels.length + 1 := by
    simp [ParenthesizedDiagram.dirs, ParenthesizedDiagram.levels, Level.dirsOf, Level.shapes]
  simp [insertDirs, hd]
  omega

/-- A ring has six levels. -/
theorem length_ringShapes : (ringShapes t p h.lt_leaves).length = 6 :=
  List.length_ofFn

/-- The levels above the ring. -/
theorem getElem_insertLevels_lt {r : ℕ} (hr : r < j)
    (hrl : r < (D.insertLevels j t p h.lt_leaves).length) :
    (D.insertLevels j t p h.lt_leaves)[r] = D.levels[r]'(by have := h.lt_length; omega) := by
  have := h.lt_length
  simp only [insertLevels]
  rw [List.getElem_append_left (by rw [List.length_append, List.length_take]; omega),
    List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]

/-- The levels of the ring. -/
theorem getElem_insertLevels_ring (a : Fin 6)
    (hrl : j + (a : ℕ) < (D.insertLevels j t p h.lt_leaves).length) :
    (D.insertLevels j t p h.lt_leaves)[j + (a : ℕ)] = ringShape t p h.lt_leaves a := by
  have := h.lt_length
  have := h.length_ringShapes
  simp only [insertLevels]
  rw [List.getElem_append_left (by rw [List.length_append, List.length_take]; omega),
    List.getElem_append_right (by rw [List.length_take]; omega)]
  simp only [Level.Shape.ringShapes, List.getElem_ofFn, List.length_take]
  exact congrArg _ (Fin.ext (by simp only; omega))

/-- The levels below the ring. -/
theorem getElem_insertLevels_ge {r : ℕ} (hr : j ≤ r) (hr' : r < D.levels.length)
    (hrl : r + 6 < (D.insertLevels j t p h.lt_leaves).length) :
    (D.insertLevels j t p h.lt_leaves)[r + 6] = D.levels[r] := by
  have := h.lt_length
  have := h.length_ringShapes
  simp only [insertLevels]
  rw [List.getElem_append_right (by rw [List.length_append, List.length_take]; omega)]
  simp only [List.getElem_drop, List.length_append, List.length_take]
  congr 1
  omega

/-- The directions at the cuts. -/
theorem getD_insertDirs (r : ℕ) :
    (D.insertDirs j p).getD r [] =
      if r ≤ j then D.dirs.getD r []
      else if r ≤ j + 5 then ringDirs (D.dirs.getD j []) p
      else D.dirs.getD (r - 6) [] := by
  have := h.lt_length
  have hd : D.dirs.length = D.levels.length + 1 := by
    simp [ParenthesizedDiagram.dirs, ParenthesizedDiagram.levels, Level.dirsOf, Level.shapes]
  have hm : min (j + 1) D.dirs.length = j + 1 := by omega
  simp only [insertDirs, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_append,
    List.length_take, List.length_replicate, hm]
  split_ifs <;>
    first
    | omega
    | simp only [List.getElem?_take, show r < j + 1 by omega, if_true]
    | simp only [List.getElem?_replicate, show r - (j + 1) < 5 by omega, if_true, Option.getD_some]
    | simp only [List.getElem?_drop, show j + (r - (j + 1 + 5)) = r - 6 by omega]

/-- The levels with a ring put in join up. -/
theorem brackets :
    (D.insertLevels j t p h.lt_leaves).map Level.Shape.above ++ [1] =
      1 :: (D.insertLevels j t p h.lt_leaves).map Level.Shape.below := by
  have hlt := h.lt_length
  set A := D.levels.map Level.Shape.above with hA
  set B := D.levels.map Level.Shape.below with hB
  have hAB : A ++ [1] = 1 :: B := D.brackets
  have hAl : A.length = D.levels.length := by simp [hA]
  have h1 : A.take j ++ [(t : NonAssocWord Unit)] = 1 :: B.take j := by
    have := congrArg (List.take (j + 1)) hAB
    rw [List.take_succ_cons, List.take_append_of_le_length (by omega),
      List.take_succ_eq_append_getElem (by omega)] at this
    simpa [hA, h.above_eq] using this
  have h2 : A.drop j ++ [1] = (t : NonAssocWord Unit) :: B.drop j := by
    have := congrArg (List.drop (j + 1)) hAB
    rw [List.drop_succ_cons, List.drop_append_of_le_length (by omega)] at this
    rw [← this, List.drop_eq_getElem_cons (i := j) (l := A) (by omega), List.cons_append]
    simp [hA, h.above_eq]
  have h3 := Level.Shape.ringShapes_brackets t p h.lt_leaves
  simp only [insertLevels, List.map_append, List.map_take, List.map_drop, ← hA, ← hB,
    List.append_assoc]
  rw [h2]
  calc A.take j ++ ((ringShapes t p h.lt_leaves).map Level.Shape.above ++
        (t : NonAssocWord Unit) :: B.drop j)
      = A.take j ++ (((ringShapes t p h.lt_leaves).map Level.Shape.above ++
          [(t : NonAssocWord Unit)]) ++ B.drop j) := by simp
    _ = (A.take j ++ [(t : NonAssocWord Unit)]) ++
          ((ringShapes t p h.lt_leaves).map Level.Shape.below ++ B.drop j) := by
      rw [h3]
      simp
    _ = _ := by rw [h1, List.cons_append]

/-- The levels with a ring put in form a chain. -/
theorem chained : Level.Shape.Chained (D.insertLevels j t p h.lt_leaves) 1 :=
  Level.Shape.chained_of_brackets h.brackets

/-- The levels with a ring put in draw a sliced diagram. -/
theorem isSliced :
    Diagram.IsSliced ((D.insertLevels j t p h.lt_leaves).map Level.Shape.row) 0 0 := by
  have := h.chained.isSliced
  rwa [NonAssocWord.length_one] at this

/-- The directions with a ring put in fit. -/
theorem isOrientation :
    Diagram.Sliced.IsOrientation ((D.insertLevels j t p h.lt_leaves).map Level.Shape.row)
      (D.insertDirs j p) := by
  have hlt := h.lt_length
  refine Diagram.Sliced.isOrientation_of_forall
    (by rw [List.length_map, h.length_insertLevels, h.length_insertDirs]) fun r hr => ?_
  rw [List.length_map, h.length_insertLevels] at hr
  rw [List.getElem_map, h.getD_insertDirs, h.getD_insertDirs]
  rcases lt_or_ge r j with hrj | hrj
  · rw [if_pos hrj.le, if_pos (by omega), h.getElem_insertLevels_lt hrj]
    exact D.oriented (by omega)
  rcases lt_or_ge r (j + 6) with hr6 | hr6
  · obtain ⟨a, rfl⟩ : ∃ a : Fin 6, r = j + (a : ℕ) := ⟨⟨r - j, by omega⟩, by simp; omega⟩
    rw [h.getElem_insertLevels_ring a]
    convert Level.Shape.orientedRow_ringShape t p h.lt_leaves h.length_dirs_cut h.down a using 2
    · by_cases ha : a = 0
      · subst ha
        simp
      · have : (a : ℕ) ≠ 0 := fun e => ha (Fin.ext e)
        rw [if_neg (by omega), if_pos (by omega), if_neg ha]
    · by_cases ha : a = 5
      · subst ha
        simp
      · have : (a : ℕ) ≠ 5 := fun e => ha (Fin.ext e)
        rw [if_neg (by omega), if_pos (by omega), if_neg ha]
  · obtain ⟨r, rfl⟩ : ∃ r', r = r' + 6 := ⟨r - 6, by omega⟩
    rw [h.getElem_insertLevels_ge (r := r) (by omega) (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      Nat.add_sub_cancel, show r + 6 + 1 - 6 = r + 1 by omega]
    exact D.oriented (by omega)

/-- No point lies below the last level. -/
theorem getD_insertDirs_last :
    (D.insertDirs j p).getD (D.insertLevels j t p h.lt_leaves).length [] = [] := by
  have hlt := h.lt_length
  rw [h.length_insertLevels, h.getD_insertDirs, if_neg (by omega), if_neg (by omega),
    Nat.add_sub_cancel]
  simp [ParenthesizedDiagram.dirs, ParenthesizedDiagram.levels, Level.dirsOf, Level.shapes]

end IsRingSite

end Kontsevich.ParenthesizedDiagram
