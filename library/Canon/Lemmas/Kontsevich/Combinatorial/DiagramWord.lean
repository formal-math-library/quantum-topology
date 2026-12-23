/-
The word of a parenthesised diagram is closed.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramEdges

/-!
# The word of a parenthesised diagram is closed

The slabs of the levels of a decomposed parenthesised diagram fit together to a word from the
empty level to the empty level: directions that fit the row of a level spell the ends of its
slab, and the outer cuts carry no points.

## Main statements

* `Kontsevich.ParenthesizedDiagram.isPath_slabWord`.
-/

open Autonomous.WordCat TangleB Diagram.Sliced
open Diagram (Elementary)

namespace Diagram.Sliced

/-- Directions along vertical strands in front of more pieces. -/
theorem exists_of_orientedRow_replicate_append {s : List Elementary} : ∀ {i : ℕ}
    {t b : List Bool}, orientedRow (List.replicate i .id ++ s) t b = true →
      ∃ A t' b' : List Bool, A.length = i ∧ t = A ++ t' ∧ b = A ++ b' ∧
        orientedRow s t' b' = true
  | 0, t, b, h => ⟨[], t, b, rfl, rfl, rfl, h⟩
  | i + 1, [], _, h => by simp [List.replicate_succ, orientedRow] at h
  | i + 1, _ :: _, [], h => by simp [List.replicate_succ, orientedRow] at h
  | i + 1, x :: t, y :: b, h => by
    simp only [List.replicate_succ, List.cons_append, orientedRow, Bool.and_eq_true,
      beq_iff_eq] at h
    obtain ⟨A, t', b', hA, rfl, rfl, h'⟩ := exists_of_orientedRow_replicate_append h.2
    exact ⟨x :: A, t', b', by simp [hA], rfl, by rw [h.1]; rfl, h'⟩

/-- Directions along vertical strands are the same on both sides. -/
theorem eq_of_orientedRow_replicate {r : ℕ} {t b : List Bool}
    (h : orientedRow (List.replicate r .id) t b = true) : t = b := by
  rw [← List.append_nil (List.replicate r Elementary.id)] at h
  obtain ⟨A, t', b', -, rfl, rfl, h'⟩ := exists_of_orientedRow_replicate_append h
  rcases t' with _ | _ <;> rcases b' with _ | _ <;> simp [orientedRow] at h'
  rfl

end Diagram.Sliced

namespace Kontsevich

namespace ParenthesizedDiagram

variable {k : ℕ} (D : ParenthesizedDiagram k)

/-- The slabs of one level lead from the cut below it to the cut above it. -/
theorem isPath_window {j : ℕ} (hj : j < D.levels.length) :
    IsPath (S := RibbonCat.sig) (D.signs (j + 1)) (D.window j) (D.signs j) := by
  have h := D.oriented hj
  cases hl : D.levels[j] with
  | @crossing p t i hp =>
    rw [hl, Level.Shape.row, List.append_assoc, List.singleton_append] at h
    obtain ⟨A, t', b', hA, ht, hb, h'⟩ := exists_of_orientedRow_replicate_append h
    match p, t', b', h' with
    | true, x :: y :: tt, u :: v :: bb, h' | false, x :: y :: tt, u :: v :: bb, h' =>
      simp only [if_true, Bool.false_eq_true, if_false, orientedRow, Bool.and_eq_true,
        beq_iff_eq] at h'
      obtain ⟨⟨rfl, rfl⟩, h'⟩ := h'
      obtain rfl := eq_of_orientedRow_replicate h'
      simp only [List.getD_eq_getElem?_getD] at ht hb
      simp [window, List.getElem?_eq_getElem hj, hl, slab, isUp, signs, ht, hb, ← hA,
        IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod, List.drop_append,
        List.drop_eq_nil_of_le]
    | true, [], _, h' | true, [_], _, h' | true, _ :: _ :: _, [], h'
    | true, _ :: _ :: _, [_], h' | false, [], _, h' | false, [_], _, h'
    | false, _ :: _ :: _, [], h' | false, _ :: _ :: _, [_], h' =>
      simp [orientedRow] at h'
  | @cap t i hp =>
    rw [hl, Level.Shape.row, List.append_assoc, List.singleton_append] at h
    obtain ⟨A, t', b', hA, ht, hb, h'⟩ := exists_of_orientedRow_replicate_append h
    match t', b', h' with
    | _, [], h' | _, [_], h' => simp [orientedRow] at h'
    | tt, u :: v :: bb, h' =>
      simp only [orientedRow, Bool.and_eq_true, bne_iff_ne, ne_eq] at h'
      obtain ⟨huv, h'⟩ := h'
      obtain rfl : v = !u := Bool.eq_not.2 (Ne.symm huv)
      obtain rfl := eq_of_orientedRow_replicate h'
      simp only [List.getD_eq_getElem?_getD] at ht hb
      simp [window, List.getElem?_eq_getElem hj, hl, slab, isUp, signs, ht, hb, ← hA,
        IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod, List.drop_append]
  | @cup t i hp =>
    rw [hl, Level.Shape.row, List.append_assoc, List.singleton_append] at h
    obtain ⟨A, t', b', hA, ht, hb, h'⟩ := exists_of_orientedRow_replicate_append h
    match t', b', h' with
    | [], _, h' | [_], _, h' => simp [orientedRow] at h'
    | x :: y :: tt, bb, h' =>
      simp only [orientedRow, Bool.and_eq_true, bne_iff_ne, ne_eq] at h'
      obtain ⟨hxy, h'⟩ := h'
      obtain rfl : y = !x := Bool.eq_not.2 (Ne.symm hxy)
      obtain rfl := eq_of_orientedRow_replicate h'
      simp only [List.getD_eq_getElem?_getD] at ht hb
      simp [window, List.getElem?_eq_getElem hj, hl, slab, isUp, signs, ht, hb, ← hA,
        IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod, List.drop_append]
  | @move rev t i A B C hp =>
    rw [hl, Level.Shape.row] at h
    have htb := eq_of_orientedRow_replicate h
    simp only [List.getD_eq_getElem?_getD] at htb
    simp [window, List.getElem?_eq_getElem hj, hl, slab, signs, htb, IsPath]

/-- The slabs above a cut lead from it to the top. -/
theorem isPath_windows : ∀ {m : ℕ}, m ≤ D.levels.length →
    IsPath (S := RibbonCat.sig) (D.signs m) ((List.range m).map D.window).reverse.flatten
      (D.signs 0)
  | 0, _ => rfl
  | m + 1, hm => by
    rw [List.range_succ, List.map_append, List.reverse_append]
    simpa using (D.isPath_window (by omega : m < D.levels.length)).append
      (isPath_windows (by omega : m ≤ D.levels.length))

/-- The cut below the last level of a diagram has no points. -/
theorem signs_length (h : D.levels ≠ []) : D.signs D.levels.length = [] := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (fun e => h (List.length_eq_zero_iff.1 e))
  have hj : n < D.levels.length := by omega
  have e := (Level.Shape.dirs_of_orientedRow (D.oriented hj)).2.1
  rw [D.chained.below_eq hj, Level.Shape.cutWidth_of_le (by omega), List.length_eq_zero_iff,
    show n + 1 = D.levels.length from hn.symm] at e
  simp only [signs, e, List.map_nil]

/-- The cut above the first level of a diagram has no points. -/
theorem signs_zero (h : D.levels ≠ []) : D.signs 0 = [] := by
  have hj := List.length_pos_iff.2 h
  have e := D.length_dirs hj
  have hb := congrArg List.head? D.brackets
  rw [Level.Shape.cutWidth_eq hj] at e
  rw [List.head?_append, List.head?_map, List.head?_eq_getElem?, List.getElem?_eq_getElem hj,
    Option.map_some, Option.some_or, List.head?_cons, Option.some.injEq] at hb
  rw [hb, NonAssocWord.length_one, List.length_eq_zero_iff] at e
  simp only [signs, e, List.map_nil]

/-- **The word of a diagram is closed.** -/
theorem isPath_slabWord : IsPath (S := RibbonCat.sig) [] D.slabWord [] := by
  by_cases h : D.levels = []
  · simp [slabWord, h, IsPath]
  · have := D.isPath_windows le_rfl
    rwa [D.signs_zero h, D.signs_length h] at this

end ParenthesizedDiagram

end Kontsevich
