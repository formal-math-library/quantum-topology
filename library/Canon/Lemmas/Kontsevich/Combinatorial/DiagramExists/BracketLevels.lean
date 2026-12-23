/-
Levels with brackets for a word of slabs.
-/
import Canon.Kontsevich.Combinatorial.Diagram
import Canon.Lemmas.Diagram.SlicedOrientable
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.SlabRow
import Canon.Lemmas.Kontsevich.Combinatorial.SubstituteCoherence

/-!
# Levels with brackets for a word of slabs

Give every cut of a word of slabs the left-normed bracketing. At a slab whose node begins at the
first place the pair of the node is then innermost already; otherwise one move of brackets above
it and one below it make the pair innermost and undo this.

* `Kontsevich.Level.Shape.Draws₁`: a level that draws a slab, or none, between two sign words.
* `Kontsevich.exists_bracketed_levels`: levels with their brackets and cuts for a word of slabs.
* `Kontsevich.isOrientation_rows`: the directions of such levels are an orientation.
-/

open Autonomous.WordCat TangleB
open Diagram (Elementary)
open Diagram.Sliced (orientedRow IsOrientation)

namespace Kontsevich

/-- The left-normed bracketing of `n + 1` letters. -/
def leftComb : ℕ → FreeMagma Unit
  | 0 => .of ()
  | n + 1 => leftComb n * .of ()

/-- The left-normed word of `n` letters. -/
def leftNormed : ℕ → NonAssocWord Unit
  | 0 => 1
  | n + 1 => (leftComb n : FreeMagma Unit)

/-- The left-normed bracketing of `n + 1` letters has `n + 1` letters. -/
@[simp]
theorem length_leftComb : ∀ n, (leftComb n).length = n + 1
  | 0 => rfl
  | n + 1 => by simp [leftComb, length_leftComb n]

/-- A word put for the first leaf of a left-normed bracketing and followed by one more letter. -/
theorem substAt_leftComb_succ_zero (v : NonAssocWord Unit) (n : ℕ) :
    NonAssocWord.substAt v (leftComb (n + 1)) 0 =
      NonAssocWord.substAt v (leftComb n) 0 * NonAssocWord.of () := by
  rw [leftComb]
  show (if 0 < (leftComb n).length then _ else _) = _
  rw [if_pos (by simp)]
  rfl

/-- A left-normed word put for the first leaf of a left-normed bracketing. -/
theorem substAt_leftComb_leftComb (m : ℕ) : ∀ r, NonAssocWord.substAt
    ((leftComb m : FreeMagma Unit) : NonAssocWord Unit) (leftComb r) 0 = leftNormed (m + r + 1)
  | 0 => rfl
  | r + 1 => by
    rw [substAt_leftComb_succ_zero, substAt_leftComb_leftComb m r]
    rfl

/-- The pair in the first two places of a left-normed word is innermost. -/
theorem substAt_pair_leftComb_zero (m : ℕ) :
    NonAssocWord.substAt Level.Shape.pair (leftComb m) 0 = leftNormed (m + 2) := by
  rw [show Level.Shape.pair = ((leftComb 1 : FreeMagma Unit) : NonAssocWord Unit) from rfl,
    substAt_leftComb_leftComb]
  congr 1
  omega

/-- An innermost pair further right is one move away from the left-normed word. -/
theorem substAt_pair_leftComb_succ (a : ℕ) : ∀ r,
    NonAssocWord.substAt Level.Shape.pair (leftComb (a + 1 + r)) (a + 1) =
      NonAssocWord.substAt (Level.Shape.rightWord (leftComb a) (.of ()) (.of ())) (leftComb r) 0
  | 0 => by
    rw [leftComb]
    show (if a + 1 < (leftComb a).length then _ else _) = _
    rw [if_neg (by simp), length_leftComb, Nat.sub_self]
    rfl
  | r + 1 => by
    rw [substAt_leftComb_succ_zero, ← substAt_pair_leftComb_succ a r]
    show (if a + 1 < (leftComb (a + 1 + r)).length then _ else _) = _
    rw [if_pos (by simp)]
    rfl

/-- Deleting a leaf of a left-normed bracketing leaves a left-normed word. -/
theorem substAt_one_leftComb : ∀ m i, i ≤ m →
    NonAssocWord.substAt (1 : NonAssocWord Unit) (leftComb m) i = leftNormed m
  | 0, i, h => by
    obtain rfl : i = 0 := by omega
    rfl
  | m + 1, i, h => by
    rw [leftComb]
    show (if i < (leftComb m).length then _ else _) = _
    by_cases hi : i < (leftComb m).length
    · rw [if_pos hi, substAt_one_leftComb m i (by simp at hi; omega)]
      cases m <;> rfl
    · obtain rfl : i = m + 1 := by simp at hi; omega
      rw [if_neg hi, length_leftComb, Nat.sub_self]
      exact mul_one _

namespace Level.Shape

/-- The level `l` draws the slab `o`, or nothing, between the words of signs `Y` above and `X`
below: its rows and directions fit, and in every diagram with these signs on the two cuts it has
this slab. -/
structure Draws₁ (l : Level.Shape) (o : Option (Slab RibbonCat.sig)) (Y X : List Bool) : Prop where
  /-- The cut above has the points of the word above. -/
  length_above : l.above.length = Y.length
  /-- The cut below has the points of the word below. -/
  length_below : l.below.length = X.length
  /-- The slab runs from the word below to the word above. -/
  ends : Option.elim o (Y = X) fun s => s.tgt = Y ∧ s.src = X
  /-- The row is the row of the slab, or of vertical strands. -/
  row_eq : l.row = Option.elim o (List.replicate Y.length .id) CutWalk.slabRow
  /-- The directions fit the row. -/
  oriented : orientedRow l.row (Y.map not) (X.map not) = true
  /-- The slab of the level in a diagram with these signs. -/
  slab_eq : ∀ {k : ℕ} (D : ParenthesizedDiagram k) (j : ℕ),
    D.signs j = Y → D.signs (j + 1) = X → D.slab j l = o

end Level.Shape

/-- Vertical strands on the left of a row keep their directions. -/
theorem orientedRow_replicate_append (r : List Elementary) (t b : List Bool) : ∀ L : List Bool,
    orientedRow (List.replicate L.length .id ++ r) (L ++ t) (L ++ b) = orientedRow r t b
  | [] => rfl
  | x :: L => by
    simp [List.replicate_succ, orientedRow, orientedRow_replicate_append r t b L]

/-- A row of vertical strands keeps all directions. -/
theorem orientedRow_replicate (L : List Bool) :
    orientedRow (List.replicate L.length .id) L L = true := by
  simpa [orientedRow] using orientedRow_replicate_append [] [] [] L

/-- The direction at a point of a cut from the signs of the cut. -/
theorem ParenthesizedDiagram.not_isUp {k : ℕ} (D : ParenthesizedDiagram k) {j i : ℕ}
    {X : List Bool} (h : D.signs j = X) (hi : i < X.length) : (!D.isUp (j, i)) = X[i] := by
  subst h
  have hi' : i < (D.dirs.getD j []).length := by simpa [signs] using hi
  simp only [signs, isUp, List.getElem_map, List.getD_eq_getElem _ _ hi']

/-- The directions at the two places of the node of a cut. -/
theorem getElem_node {L R : List Bool} {a b : Bool} {i : ℕ} (hi : i = L.length)
    (h₀ : i < (L ++ a :: b :: R).length) (h₁ : i + 1 < (L ++ a :: b :: R).length) :
    (L ++ a :: b :: R)[i] = a ∧ (L ++ a :: b :: R)[i + 1] = b := by
  subst hi
  constructor
  · simp
  · rw [List.getElem_append_right (by omega)]
    simp

/-- The level with the node of a slab, with the left-normed bracketing of the other points. -/
def nodeLevel (s : Slab RibbonCat.sig) : Level.Shape :=
  match s.gen with
  | .box g =>
    .crossing g.1 (leftComb (s.left.length + s.right.length)) s.left.length (hi := by simp)
  | .cup _ => .cup (leftComb (s.left.length + s.right.length)) s.left.length (hi := by simp)
  | .cap _ => .cap (leftComb (s.left.length + s.right.length)) s.left.length (hi := by simp)

/-- The level of a node draws its slab. -/
theorem draws₁_nodeLevel (s : Slab RibbonCat.sig) :
    (nodeLevel s).Draws₁ (some s) s.tgt s.src := by
  obtain ⟨L, g, R⟩ := s
  have hi : L.length < (leftComb (L.length + R.length)).length := by simp
  have hw := fun v => NonAssocWord.length_substAt v (leftComb (L.length + R.length)) L.length hi
  have e1 : Level.Shape.pair.length = 2 := rfl
  have hR : (leftComb (L.length + R.length)).length - 1 - L.length = R.length := by simp
  rcases g with ⟨p, u, v⟩ | x | x
  all_goals
    refine ⟨?_, ?_, ⟨rfl, rfl⟩, ?_, ?_, fun D j hY hX => ?_⟩
  · have := hw Level.Shape.pair
    simp [nodeLevel, Level.Shape.above, Slab.tgt, Gen.cod] at this ⊢; omega
  · have := hw Level.Shape.pair
    simp [nodeLevel, Level.Shape.below, Slab.src, Gen.dom] at this ⊢; omega
  · cases p <;> simp [nodeLevel, Level.Shape.row, CutWalk.slabRow, CutWalk.piece]
  · have h := orientedRow_replicate (R.map not)
    rw [List.length_map] at h
    cases p <;> simp [nodeLevel, Level.Shape.row, Slab.tgt, Slab.src, Gen.cod, Gen.dom] <;>
      rw [← List.length_map (f := not) (as := L), orientedRow_replicate_append] <;>
      simp [orientedRow, h]
  · have h0 := D.not_isUp hX (i := L.length) (by simp [Slab.src, Gen.dom])
    have h1 := D.not_isUp hX (i := L.length + 1) (by simp [Slab.src, Gen.dom])
    simp only [Slab.src, Gen.dom, RibbonCat.sig, List.cons_append, List.nil_append] at h0 h1
    rw [(getElem_node rfl (by simp) (by simp)).1] at h0
    rw [(getElem_node rfl (by simp) (by simp)).2] at h1
    simp [nodeLevel, ParenthesizedDiagram.slab, hY, h0, h1, Slab.tgt, Gen.cod,
      List.drop_append]
  · have := hw Level.Shape.pair
    simp [nodeLevel, Level.Shape.above, Slab.tgt, Gen.cod] at this ⊢; omega
  · have := hw 1
    simp [nodeLevel, Level.Shape.below, Slab.src, Gen.dom, NonAssocWord.length_one] at this ⊢; omega
  · simp [nodeLevel, Level.Shape.row, CutWalk.slabRow, CutWalk.piece]
  · have h := orientedRow_replicate (R.map not)
    rw [List.length_map] at h
    simp [nodeLevel, Level.Shape.row, Slab.tgt, Slab.src, Gen.cod, Gen.dom]
    rw [← List.length_map (f := not) (as := L), orientedRow_replicate_append]
    simp [orientedRow, h]
  · have h0 := D.not_isUp hY (i := L.length) (by simp [Slab.tgt, Gen.cod])
    simp only [Slab.tgt, Gen.cod, RibbonCat.sig, List.cons_append, List.nil_append] at h0
    rw [(getElem_node rfl (by simp) (by simp)).1] at h0
    simp [nodeLevel, ParenthesizedDiagram.slab, hX, h0, Slab.src, Gen.dom]
  · have := hw 1
    simp [nodeLevel, Level.Shape.above, Slab.tgt, Gen.cod, NonAssocWord.length_one] at this ⊢; omega
  · have := hw Level.Shape.pair
    simp [nodeLevel, Level.Shape.below, Slab.src, Gen.dom] at this ⊢; omega
  · simp [nodeLevel, Level.Shape.row, CutWalk.slabRow, CutWalk.piece]
  · have h := orientedRow_replicate (R.map not)
    rw [List.length_map] at h
    simp [nodeLevel, Level.Shape.row, Slab.tgt, Slab.src, Gen.cod, Gen.dom]
    rw [← List.length_map (f := not) (as := L), orientedRow_replicate_append]
    simp [orientedRow, h]
  · have h0 := D.not_isUp hX (i := L.length) (by simp [Slab.src, Gen.dom])
    simp only [Slab.src, Gen.dom, RibbonCat.sig, List.cons_append, List.nil_append] at h0
    rw [(getElem_node rfl (by simp) (by simp)).1] at h0
    simp only [Equiv.coe_fn_mk, Bool.not_eq_eq_eq_not, Bool.not_not] at h0
    simp [nodeLevel, ParenthesizedDiagram.slab, hY, h0, Slab.tgt, Gen.cod]

/-- A move at the first place between two left-normed bracketings draws nothing. -/
theorem draws₁_move (rev : Bool) (a r : ℕ) (Z : List Bool) (hZ : Z.length = a + 3 + r) :
    (Level.Shape.move rev (leftComb r) 0 (leftComb a) (.of ()) (.of ())
      (hi := by simp)).Draws₁ none Z Z := by
  have hi : 0 < (leftComb r).length := by simp
  have hw := fun v => NonAssocWord.length_substAt v (leftComb r) 0 hi
  have e : ∀ v, v = Level.Shape.rightWord (leftComb a) (.of ()) (.of ()) ∨
      v = Level.Shape.leftWord (leftComb a) (.of ()) (.of ()) → v.length = a + 3 := by
    rintro v (rfl | rfl)
    · rw [Level.Shape.rightWord, NonAssocWord.length_coe]
      simp
    · rw [Level.Shape.leftWord, NonAssocWord.length_coe]
      simp
  have hab : ∀ v, v = Level.Shape.rightWord (leftComb a) (.of ()) (.of ()) ∨
      v = Level.Shape.leftWord (leftComb a) (.of ()) (.of ()) →
      (NonAssocWord.substAt v (leftComb r) 0).length = Z.length := by
    intro v hv
    have := hw v
    rw [e v hv, length_leftComb] at this
    omega
  have habove : (Level.Shape.move rev (leftComb r) 0 (leftComb a) (.of ()) (.of ())
      (hi := hi)).above.length = Z.length := by
    cases rev
    exacts [hab _ (Or.inl rfl), hab _ (Or.inr rfl)]
  have hrow : (Level.Shape.move rev (leftComb r) 0 (leftComb a) (.of ()) (.of ())
      (hi := hi)).row = List.replicate Z.length .id := by
    exact congrArg (fun n => List.replicate n _) habove
  refine ⟨habove, ?_, rfl, hrow, ?_, fun D j _ _ => rfl⟩
  · cases rev
    exacts [hab _ (Or.inr rfl), hab _ (Or.inl rfl)]
  · rw [hrow, ← List.length_map (f := not) (as := Z)]
    exact orientedRow_replicate _

/-- **The levels of one slab**: a list of levels with the words of their cuts that carries the
left-normed bracketing of the target to that of the source and draws the slab once. -/
theorem exists_levels_slab (s : Slab RibbonCat.sig) :
    ∃ st : List (Level.Shape × Option (Slab RibbonCat.sig) × List Bool),
      st.filterMap (fun x => x.2.1) = [s] ∧ (∀ x ∈ st, x.2.2.length = x.1.above.length) ∧
      (st.map fun x => x.1.above) ++ [leftNormed s.src.length] =
        leftNormed s.tgt.length :: st.map (fun x => x.1.below) ∧
      st.head?.map (fun x => x.2.2) = some s.tgt ∧
      ∀ j (hj : j < st.length), (st[j].1).Draws₁ st[j].2.1 st[j].2.2
        (((st.map fun x => x.2.2) ++ [s.src]).getD (j + 1) []) := by
  have hnode := draws₁_nodeLevel s
  obtain ⟨L, g, R⟩ := s
  rcases Nat.eq_zero_or_pos L.length with hL | hL
  · obtain rfl : L = [] := List.eq_nil_of_length_eq_zero hL
    refine ⟨[(nodeLevel ⟨[], g, R⟩, some ⟨[], g, R⟩, Slab.tgt ⟨[], g, R⟩)], rfl, ?_, ?_, rfl, ?_⟩
    · simp [hnode.length_above]
    · rcases g with ⟨p, u, v⟩ | x | x <;>
        simp [nodeLevel, Level.Shape.above, Level.Shape.below, Slab.src, Slab.tgt, Gen.dom, Gen.cod,
          substAt_pair_leftComb_zero, substAt_one_leftComb]
    · intro j hj
      obtain rfl : j = 0 := by simpa using hj
      simpa using hnode
  · obtain ⟨a, ha⟩ : ∃ a, L.length = a + 1 := ⟨L.length - 1, by omega⟩
    let up : Level.Shape :=
      .move true (leftComb R.length) 0 (leftComb a) (.of ()) (.of ()) (hi := by simp)
    let down : Level.Shape :=
      .move false (leftComb R.length) 0 (leftComb a) (.of ()) (.of ()) (hi := by simp)
    have eL : ∀ (t : Bool), NonAssocWord.substAt
        (if t then Level.Shape.leftWord (leftComb a) (.of ()) (.of ()) else
          Level.Shape.leftWord (leftComb a) (.of ()) (.of ())) (leftComb R.length) 0 =
        leftNormed (L.length + R.length + 2) := by
      intro t
      rw [ite_self, show Level.Shape.leftWord (leftComb a) (.of ()) (.of ()) =
        ((leftComb (a + 2) : FreeMagma Unit) : NonAssocWord Unit) from rfl,
        substAt_leftComb_leftComb]
      congr 1
      omega
    have eR := substAt_pair_leftComb_succ a R.length
    have eD := substAt_one_leftComb (L.length + R.length) L.length (by omega)
    have eu : up.above = leftNormed (L.length + R.length + 2) ∧ up.below =
        NonAssocWord.substAt Level.Shape.pair (leftComb (L.length + R.length)) L.length := by
      refine ⟨eL true, ?_⟩
      rw [ha, eR]
      rfl
    have ed : down.below = leftNormed (L.length + R.length + 2) ∧ down.above =
        NonAssocWord.substAt Level.Shape.pair (leftComb (L.length + R.length)) L.length := by
      refine ⟨eL false, ?_⟩
      rw [ha, eR]
      rfl
    have hup : ∀ Z : List Bool, Z.length = L.length + R.length + 2 → up.Draws₁ none Z Z :=
      fun Z hZ => draws₁_move true a R.length Z (by omega)
    have hdown : ∀ Z : List Bool, Z.length = L.length + R.length + 2 → down.Draws₁ none Z Z :=
      fun Z hZ => draws₁_move false a R.length Z (by omega)
    rcases g with ⟨p, u, v⟩ | x | x
    · refine ⟨[(up, none, Slab.tgt ⟨L, .box (p, u, v), R⟩),
        (nodeLevel ⟨L, .box (p, u, v), R⟩, some _, Slab.tgt ⟨L, .box (p, u, v), R⟩),
        (down, none, Slab.src ⟨L, .box (p, u, v), R⟩)], rfl, ?_, ?_, rfl, ?_⟩
      · simp [hnode.length_above, (hup (Slab.tgt ⟨L, .box (p, u, v), R⟩)
          (by simp [Slab.tgt, Gen.cod]; omega)).length_above,
          (hdown (Slab.src ⟨L, .box (p, u, v), R⟩) (by simp [Slab.src, Gen.dom]; omega)).length_above]
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, eu, ed]
        simp [nodeLevel, Level.Shape.above, Level.Shape.below, Slab.src, Slab.tgt, Gen.dom, Gen.cod]
        simp only [show L.length + (R.length + 1 + 1) = L.length + R.length + 2 by omega, and_self]
      · intro j hj
        match j, hj with
        | 0, _ => exact hup _ (by simp [Slab.tgt, Gen.cod]; omega)
        | 1, _ => exact hnode
        | 2, _ => exact hdown _ (by simp [Slab.src, Gen.dom]; omega)
    · refine ⟨[(up, none, Slab.tgt ⟨L, .cup x, R⟩), (nodeLevel ⟨L, .cup x, R⟩, some _, Slab.tgt ⟨L, .cup x, R⟩)],
        rfl, ?_, ?_, rfl, ?_⟩
      · simp [hnode.length_above, (hup (Slab.tgt ⟨L, .cup x, R⟩)
          (by simp [Slab.tgt, Gen.cod]; omega)).length_above]
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, eu]
        simp [eD, nodeLevel, Level.Shape.above, Level.Shape.below, Slab.src, Slab.tgt, Gen.dom, Gen.cod]
        simp only [show L.length + (R.length + 1 + 1) = L.length + R.length + 2 by omega]
      · intro j hj
        match j, hj with
        | 0, _ => exact hup _ (by simp [Slab.tgt, Gen.cod]; omega)
        | 1, _ => exact hnode
    · refine ⟨[(nodeLevel ⟨L, .cap x, R⟩, some _, Slab.tgt ⟨L, .cap x, R⟩),
        (down, none, Slab.src ⟨L, .cap x, R⟩)], rfl, ?_, ?_, rfl, ?_⟩
      · simp [hnode.length_above,
          (hdown (Slab.src ⟨L, .cap x, R⟩) (by simp [Slab.src, Gen.dom]; omega)).length_above]
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, ed]
        simp [eD, nodeLevel, Level.Shape.above, Level.Shape.below, Slab.src, Slab.tgt, Gen.dom, Gen.cod]
        simp only [show L.length + (R.length + 1 + 1) = L.length + R.length + 2 by omega]
      · intro j hj
        match j, hj with
        | 0, _ => exact hnode
        | 1, _ => exact hdown _ (by simp [Slab.src, Gen.dom]; omega)

/-- The lists of brackets of two runs of levels that share their middle bracketing join. -/
theorem map_append_brackets {α : Type*} {f g : α → NonAssocWord Unit} {l l' : List α}
    {x y z : NonAssocWord Unit} (h : l.map f ++ [y] = x :: l.map g)
    (h' : l'.map f ++ [z] = y :: l'.map g) :
    (l ++ l').map f ++ [z] = x :: (l ++ l').map g := by
  rw [List.map_append, List.map_append, List.append_assoc, h', ← List.singleton_append (x := y),
    ← List.append_assoc, h]
  rfl

/-- **Levels for a word of slabs.** Levels, with the word of the cut above each, that carry the
left-normed bracketing of the end of a word of slabs down to that of its start and draw its slabs
from the top down. -/
theorem exists_bracketed_levels : ∀ {w : List (Slab RibbonCat.sig)} {X Y : List Bool},
    IsPath (S := RibbonCat.sig) X w Y →
    ∃ st : List (Level.Shape × Option (Slab RibbonCat.sig) × List Bool),
      (st.filterMap fun x => x.2.1) = w.reverse ∧
      (st.map fun x => x.1.above) ++ [leftNormed X.length] =
        leftNormed Y.length :: st.map (fun x => x.1.below) ∧
      ((st.map fun x => x.2.2) ++ [X]).getD 0 [] = Y ∧
      ∀ j (hj : j < st.length), (st[j].1).Draws₁ st[j].2.1 st[j].2.2
        (((st.map fun x => x.2.2) ++ [X]).getD (j + 1) [])
  | [], X, Y, h => by
    obtain rfl : X = Y := h
    exact ⟨[], rfl, rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | s :: w, X, Y, h => by
    obtain ⟨rfl, hw⟩ := h
    obtain ⟨up, hf, hb, h0, hd⟩ := exists_bracketed_levels hw
    obtain ⟨st, sf, -, sb, s0, sd⟩ := exists_levels_slab s
    have hne : st ≠ [] := fun e => by simp [e] at sf
    obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at s0
    refine ⟨up ++ first :: rest, ?_, map_append_brackets hb sb, ?_, fun j hj => ?_⟩
    · rw [List.filterMap_append, hf, sf, List.reverse_cons]
    · rcases up with _ | ⟨a, up⟩
      · simpa [s0] using h0
      · simpa using h0
    · by_cases hju : j < up.length
      · rw [show (up ++ first :: rest)[j] = up[j] from List.getElem_append_left hju]
        have e : (((up ++ first :: rest).map fun x => x.2.2) ++ [s.src]).getD (j + 1) [] =
            ((up.map fun x => x.2.2) ++ [s.tgt]).getD (j + 1) [] := by
          simp only [List.getD_eq_getElem?_getD, List.map_append, List.map_cons, s0]
          rcases Nat.lt_or_ge (j + 1) up.length with h1 | h1
          · simp [List.getElem?_append, h1]
          · simp [show j + 1 = up.length by omega]
        rw [e]
        exact hd j hju
      · obtain ⟨i, rfl⟩ : ∃ i, j = up.length + i := ⟨j - up.length, by omega⟩
        have hi : i < (first :: rest).length := by simpa using hj
        have e : (((up ++ first :: rest).map fun x => x.2.2) ++ [s.src]).getD (up.length + i + 1) [] =
            (((first :: rest).map fun x => x.2.2) ++ [s.src]).getD (i + 1) [] := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.map_append,
            List.append_assoc, List.getElem?_append_right (by simp; omega)]
          congr 2
          simp; omega
        rw [e, show (up ++ first :: rest)[up.length + i] = (first :: rest)[i] by simp]
        exact sd i hi

/-- The directions of levels that draw between the words of their cuts are an orientation. -/
theorem isOrientation_rows : ∀ (st : List (Level.Shape × Option (Slab RibbonCat.sig) × List Bool))
    (X : List Bool),
    (∀ j (hj : j < st.length), (st[j].1).Draws₁ st[j].2.1 st[j].2.2
      (((st.map fun x => x.2.2) ++ [X]).getD (j + 1) [])) →
    IsOrientation (st.map fun x => x.1.row)
      (((st.map fun x => x.2.2) ++ [X]).map fun Z => Z.map not)
  | [], _, _ => trivial
  | [x], X, h => by
    simpa [IsOrientation] using (h 0 (by simp)).oriented
  | x :: y :: st, X, h => by
    exact ⟨(h 0 (Nat.zero_lt_succ _)).oriented,
      isOrientation_rows (y :: st) X fun j hj => h (j + 1) (Nat.succ_lt_succ hj)⟩

end Kontsevich
