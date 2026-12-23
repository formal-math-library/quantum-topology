/-
The steps along the strands of a diagram with a ring inserted.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramBase
import Canon.Lemmas.Kontsevich.Combinatorial.GroupLike
import Canon.Lemmas.Kontsevich.Combinatorial.Insertion.Cuts

/-!
# The steps along a diagram with a ring inserted

A walk is followed from the point at which a strand enters a piece to the next one.  With a ring
put in, the old points are followed along their columns and between them as before, and the ring
along its path.

* `Kontsevich.Level.entrance`: the end at which the strand through a point enters a piece.
* `Kontsevich.ParenthesizedDiagram.exists_isChain_walk`: a walk is a closed chain of entrances.
* `Kontsevich.ParenthesizedDiagram.IsRingSite.isChain_ring`: so are the walks with a ring
  put in.
-/

open Kontsevich.Level.Shape (ringShape ringShapes ringDirs passPlace midPlace ringPath)
open Diagram (simpleThrough)

namespace Kontsevich

/-- The end at which the strand through a point of a cut, directed as `d` says, enters a piece. -/
def Level.entrance (d : List (List Bool)) (x : ℕ × ℕ) : ℕ × Bool × ℕ :=
  if (d.getD x.1 []).getD x.2 false then (x.1 - 1, false, x.2) else (x.1, true, x.2)

namespace ParenthesizedDiagram

attribute [-simp] List.getD_eq_getElem?_getD

variable {k : ℕ} (D : ParenthesizedDiagram k)

/-- The strand at a point `a` follows that at a point `b` in the pieces of `rows`. -/
def Steps (rows : List (List Diagram.Elementary)) (d : List (List Bool)) (a b : ℕ × ℕ) : Prop :=
  Diagram.Sliced.next rows (Level.entrance d a) = Level.entrance d b

/-- A point of a cut lies below the first level. -/
theorem one_le_of_mem_cutPoints {x : ℕ × ℕ}
    (hx : x ∈ Level.cutPoints D.dirs D.levels.length) : 1 ≤ x.1 := by
  obtain ⟨h1, h2⟩ := D.mem_cutPoints_iff.1 hx
  by_contra h0
  rw [show x.1 = 0 by omega, D.chained.cutWidth_zero, NonAssocWord.length_one] at h2
  omega

/-- The directed entrance at a point lies over the point. -/
theorem cutPoint_entrance {x : ℕ × ℕ} (hx : x ∈ Level.cutPoints D.dirs D.levels.length) :
    Level.cutPoint (Level.entrance D.dirs x) = x := by
  have := D.one_le_of_mem_cutPoints hx
  unfold Level.entrance Level.cutPoint
  split_ifs <;> simp_all

/-- An end at which a strand enters in its direction is the entrance at its point. -/
theorem entrance_cutPoint {g : ℕ × Bool × ℕ} (ha : Diagram.Sliced.along D.dirs g = true) :
    Level.entrance D.dirs (Level.cutPoint g) = g := by
  obtain ⟨r, b, a⟩ := g
  cases b
  · simp only [Diagram.Sliced.along, Bool.false_eq_true, if_false] at ha
    simp [Level.entrance, Level.cutPoint, ha]
  · simp only [Diagram.Sliced.along, if_true, Bool.not_eq_true'] at ha
    simp [Level.entrance, Level.cutPoint, ha]

/-- **A walk is a closed chain of entrances.** -/
theorem exists_isChain_walk (c : Fin k) :
    ∃ (x : ℕ × ℕ) (l : List (ℕ × ℕ)), D.walk c = x :: l ∧
      List.IsChain (fun a b => a ∈ Level.cutPoints D.dirs D.levels.length ∧
        b ∈ Level.cutPoints D.dirs D.levels.length ∧ Steps D.rows D.dirs a b)
        (x :: l ++ [x]) := by
  obtain ⟨g, m, hg, hga, hm, hw⟩ := D.exists_entrance c (D.walk_ne_nil c)
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := by
    refine ⟨m - 1, ?_⟩
    have : m ≠ 0 := fun h => D.walk_ne_nil c (by rw [hw, h]; rfl)
    omega
  have halong : ∀ i, Diagram.Sliced.along D.dirs ((Diagram.Sliced.next D.rows)^[i] g) = true := by
    intro i
    induction i with
    | zero => exact hga
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (D.follows_next (hg.iterate_next D.isSliced i) ih).1
  set f : ℕ → ℕ × ℕ := fun i => Level.cutPoint ((Diagram.Sliced.next D.rows)^[i] g) with hf
  have hw' : D.walk c = (List.range (m + 1)).map f := by
    rw [hw, ← List.range_map_iterate, List.map_map]
    rfl
  refine ⟨f 0, (List.range m).map fun i => f (i + 1), ?_, ?_⟩
  · rw [hw', List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl
  · have e : f 0 :: ((List.range m).map fun i => f (i + 1)) ++ [f 0] =
        (List.range (m + 2)).map f := by
      rw [List.range_succ, List.map_append, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [List.map_cons, List.map_nil, hf]
      rw [hm]
      rfl
    rw [e, List.isChain_map, List.isChain_iff_getElem]
    intro i hi
    simp only [List.getElem_range]
    refine ⟨D.isEnd_iff.1 (hg.iterate_next D.isSliced i),
      D.isEnd_iff.1 (hg.iterate_next D.isSliced (i + 1)), ?_⟩
    unfold Steps
    simp only [hf]
    rw [D.entrance_cutPoint (halong i), D.entrance_cutPoint (halong (i + 1)),
      Function.iterate_succ_apply']

/-- A chain stays a chain when every point is replaced by a chain whose ends step as it does. -/
theorem isChain_flatMap {α β : Type*} {R : α → α → Prop} {R' : β → β → Prop} {f : α → List β}
    (hf : ∀ a, f a ≠ [])
    (hR : ∀ a b, R a b → ∀ u ∈ (f a).getLast?, ∀ v ∈ (f b).head?, R' u v) :
    ∀ l : List α, (∀ a ∈ l, List.IsChain R' (f a)) → List.IsChain R l →
      List.IsChain R' (l.flatMap f)
  | [], _, _ => List.IsChain.nil
  | [a], hin, _ => by simpa using hin a List.mem_cons_self
  | a :: b :: l, hin, h => by
    rw [List.isChain_cons_cons] at h
    rw [List.flatMap_cons]
    refine (hin a List.mem_cons_self).append
      (isChain_flatMap hf hR (b :: l) (fun c hc => hin c (List.mem_cons_of_mem _ hc)) h.2) ?_
    intro u hu v hv
    rw [List.flatMap_cons, List.head?_append_of_ne_nil _ (hf b)] at hv
    exact hR a b h.1 u hu v hv

namespace IsRingSite

variable {D} {j p : ℕ} {t : FreeMagma Unit} (h : D.IsRingSite j t p)
include h

/-- The directions at an old point on the new cuts. -/
theorem getD_ringDirs_midPlace (a : ℕ) {b : ℕ} (hb : b < t.length) :
    (ringDirs (D.dirs.getD j []) p).getD (midPlace p a b) false = D.isUp (j, b) := by
  have hs := h.length_dirs_cut
  have hp := h.lt_leaves
  have hd : (D.dirs.getD j []).getD p false = false := h.down
  show _ = (D.dirs.getD j []).getD b false
  generalize D.dirs.getD j [] = s at hs hd
  have hmin : min p s.length = p := by omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  simp only [ringDirs, midPlace, List.getElem?_append, List.length_append, List.length_take, hmin,
    List.length_cons, List.length_nil]
  split_ifs <;>
    first
    | omega
    | simp only [List.getElem?_take, show b < p by omega, if_true]
    | (subst b
       rw [← List.getD_eq_getElem?_getD (l := s), hd]
       simp)
    | (rw [List.getElem?_drop]
       congr 2
       omega)

/-- The directions of the ring: its left side and the strand down, its right side up. -/
theorem getD_ringDirs_ring :
    (ringDirs (D.dirs.getD j []) p).getD p false = false ∧
      (ringDirs (D.dirs.getD j []) p).getD (p + 1) false = false ∧
      (ringDirs (D.dirs.getD j []) p).getD (p + 2) false = true := by
  have hs := h.length_dirs_cut
  have hp := h.lt_leaves
  generalize D.dirs.getD j [] = s at hs
  have hmin : min p s.length = p := by omega
  simp only [ringDirs, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_append,
    List.length_take, hmin, List.length_cons, List.length_nil]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;>
    first
    | omega
    | simp [show p + 1 - p = 1 by omega]

/-- The directions at a shifted point. -/
theorem getD_insertDirs_shiftCut {x : ℕ × ℕ} :
    ((D.insertDirs j p).getD (shiftCut j x).1 []).getD (shiftCut j x).2 false = D.isUp x := by
  show _ = (D.dirs.getD x.1 []).getD x.2 false
  rw [h.getD_insertDirs]
  unfold shiftCut
  split_ifs <;> first | omega | rfl

/-- The directions along a column. -/
theorem getD_insertDirs_column {a b : ℕ} (ha : a ≤ 6) (hb : b < t.length) :
    ((D.insertDirs j p).getD (j + a) []).getD (passPlace p a b) false = D.isUp (j, b) := by
  rw [h.getD_insertDirs]
  match a with
  | 0 => rw [if_pos (by omega)]; rfl
  | 6 =>
    rw [if_neg (by omega), if_neg (by omega), show j + 6 - 6 = j by omega]
    rfl
  | 1 | 2 | 3 | 4 | 5 =>
    rw [if_neg (by omega), if_pos (by omega)]
    exact h.getD_ringDirs_midPlace _ hb

/-- The rows above the ring. -/
theorem layer_insertLevels_lt {r : ℕ} (hr : r < j) :
    Diagram.Sliced.layer ((D.insertLevels j t p h.lt_leaves).map Level.Shape.row) r =
      Diagram.Sliced.layer D.rows r := by
  have := h.lt_length
  have hl := h.length_insertLevels
  rw [Diagram.Sliced.layer_eq_of_getElem? (s := (D.levels[r]'(by omega)).row)
      (by rw [List.getElem?_map, List.getElem?_eq_getElem (by omega),
        h.getElem_insertLevels_lt hr]; rfl),
    Diagram.Sliced.layer_eq_of_getElem? (s := (D.levels[r]'(by omega)).row)
      (by simp [ParenthesizedDiagram.rows, show r < D.levels.length by omega])]

/-- The rows of the ring. -/
theorem layer_insertLevels_ring (a : Fin 6) :
    Diagram.Sliced.layer ((D.insertLevels j t p h.lt_leaves).map Level.Shape.row) (j + (a : ℕ)) =
      (ringShape t p h.lt_leaves a).row := by
  have := h.lt_length
  have hl := h.length_insertLevels
  refine Diagram.Sliced.layer_eq_of_getElem? ?_
  rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), h.getElem_insertLevels_ring]
  rfl

/-- The rows below the ring. -/
theorem layer_insertLevels_ge {r : ℕ} (hr : j ≤ r) (hrl : r < D.levels.length) :
    Diagram.Sliced.layer ((D.insertLevels j t p h.lt_leaves).map Level.Shape.row) (r + 6) =
      Diagram.Sliced.layer D.rows r := by
  have hl := h.length_insertLevels
  rw [Diagram.Sliced.layer_eq_of_getElem? (s := D.levels[r].row)
      (by rw [List.getElem?_map, List.getElem?_eq_getElem (by omega),
        h.getElem_insertLevels_ge hr hrl]; rfl),
    Diagram.Sliced.layer_eq_of_getElem? (s := D.levels[r].row)
      (by simp [ParenthesizedDiagram.rows, hrl])]

/-- The pieces of the ring join the points of a column. -/
theorem steps_column {a b : ℕ} (ha : a < 6) (hb : b < t.length) :
    if D.isUp (j, b) then
      Steps ((D.insertLevels j t p h.lt_leaves).map Level.Shape.row) (D.insertDirs j p)
        (j + (a + 1), passPlace p (a + 1) b) (j + a, passPlace p a b)
    else
      Steps ((D.insertLevels j t p h.lt_leaves).map Level.Shape.row) (D.insertDirs j p)
        (j + a, passPlace p a b) (j + (a + 1), passPlace p (a + 1) b) := by
  obtain ⟨h1, h2⟩ := Level.Shape.simpleThrough_ringShape t p h.lt_leaves b hb ⟨a, ha⟩
  have hl := h.layer_insertLevels_ring ⟨a, ha⟩
  have hu := h.getD_insertDirs_column (a := a) (by omega) hb
  have hu' := h.getD_insertDirs_column (a := a + 1) (by omega) hb
  simp only at hl h1 h2
  split_ifs with hup <;> unfold Steps Level.entrance Diagram.Sliced.next Diagram.Sliced.exit <;>
    simp only [hu, hu', hup, Bool.false_eq_true, if_true, if_false] <;>
    simp only [← Nat.add_assoc, Nat.add_sub_cancel, hl]
  · rw [h2]
    rfl
  · rw [h1]
    rfl

/-- The steps between old points stay steps. -/
theorem steps_outer {x y : ℕ × ℕ} (hx : x ∈ Level.cutPoints D.dirs D.levels.length)
    (hy : y ∈ Level.cutPoints D.dirs D.levels.length) (hs : Steps D.rows D.dirs x y) {u v : ℕ × ℕ}
    (hu : u ∈ (D.insertPoint j p x).getLast?) (hv : v ∈ (D.insertPoint j p y).head?) :
    Steps ((D.insertLevels j t p h.lt_leaves).map Level.Shape.row) (D.insertDirs j p) u v := by
  have hlt := h.lt_length
  have hj := h.one_le
  have hx1 := D.one_le_of_mem_cutPoints hx
  have hy1 := D.one_le_of_mem_cutPoints hy
  have hxl := (D.mem_cutPoints_iff.1 hx)
  have hyl := (D.mem_cutPoints_iff.1 hy)
  have hwj : Level.Shape.cutWidth D.levels j = t.length := by
    rw [← D.length_dirs hlt, h.length_dirs_cut]
  -- the last point of the column of `x`
  have hu' : u = if x.1 = j then (if D.isUp x then (j, x.2) else (j + 6, x.2))
      else shiftCut j x := by
    unfold insertPoint ringColumn at hu
    split_ifs at hu ⊢ <;>
      simp [show List.range 7 = [0, 1, 2, 3, 4, 5, 6] from rfl, passPlace] at hu <;>
      exact hu.symm
  have hv' : v = if y.1 = j then (if D.isUp y then (j + 6, y.2) else (j, y.2))
      else shiftCut j y := by
    unfold insertPoint ringColumn at hv
    split_ifs at hv ⊢ <;>
      simp [show List.range 7 = [0, 1, 2, 3, 4, 5, 6] from rfl, passPlace] at hv <;>
      exact hv.symm
  have hdu : ((D.insertDirs j p).getD u.1 []).getD u.2 false = D.isUp x := by
    subst hu'
    split_ifs with he hup
    · have := h.getD_insertDirs_column (a := 0) (b := x.2) (by omega) (by rw [← hwj, ← he]; exact hxl.2)
      rw [show D.isUp x = D.isUp (j, x.2) by rw [← he]]
      exact this
    · have := h.getD_insertDirs_column (a := 6) (b := x.2) (by omega) (by rw [← hwj, ← he]; exact hxl.2)
      simp only [passPlace] at this
      rw [show D.isUp x = D.isUp (j, x.2) by rw [← he]]
      exact this
    · exact h.getD_insertDirs_shiftCut
  have hdv : ((D.insertDirs j p).getD v.1 []).getD v.2 false = D.isUp y := by
    subst hv'
    split_ifs with he hup
    · have := h.getD_insertDirs_column (a := 6) (b := y.2) (by omega) (by rw [← hwj, ← he]; exact hyl.2)
      simp only [passPlace] at this
      rw [show D.isUp y = D.isUp (j, y.2) by rw [← he]]
      exact this
    · have := h.getD_insertDirs_column (a := 0) (b := y.2) (by omega) (by rw [← hwj, ← he]; exact hyl.2)
      rw [show D.isUp y = D.isUp (j, y.2) by rw [← he]]
      exact this
    · exact h.getD_insertDirs_shiftCut
  -- both ends of the step, in the new rows
  let σ : ℕ × Bool × ℕ → ℕ × Bool × ℕ := fun g => (if g.1 < j then g.1 else g.1 + 6, g.2)
  have hex : Level.entrance (D.insertDirs j p) u = σ (Level.entrance D.dirs x) := by
    unfold Level.entrance
    rw [hdu]
    show _ = σ (if D.isUp x then _ else _)
    subst hu'
    simp only [σ, shiftCut]
    split_ifs <;> simp only [Prod.mk.injEq, and_true] <;> omega
  have hin : Diagram.Sliced.IsEnd D.rows (Level.entrance D.dirs x) := by
    rw [D.isEnd_iff, D.cutPoint_entrance hx]
    exact hx
  have hrow : (Level.entrance D.dirs x).1 < D.levels.length := by
    have := Diagram.Sliced.lt_length_of_lt_simpleEnds hin
    simpa [ParenthesizedDiagram.rows] using this
  have hexit : Diagram.Sliced.exit ((D.insertLevels j t p h.lt_leaves).map Level.Shape.row)
      (σ (Level.entrance D.dirs x)) = σ (Diagram.Sliced.exit D.rows (Level.entrance D.dirs x)) := by
    simp only [σ, Diagram.Sliced.exit]
    split_ifs with hr
    · rw [h.layer_insertLevels_lt hr]
    · rw [h.layer_insertLevels_ge (Nat.le_of_not_lt hr) hrow]
  unfold Steps Diagram.Sliced.next at hs ⊢
  rw [hex, hexit]
  have hend := hin.exit
  generalize Diagram.Sliced.exit D.rows (Level.entrance D.dirs x) = e at hs hend ⊢
  obtain ⟨r, side, q⟩ := e
  have hr0 : side = true → 1 ≤ r := by
    rintro rfl
    exact D.one_le_of_mem_cutPoints (x := (r, q)) (D.isEnd_top_iff.1 hend)
  unfold Level.entrance at hs ⊢
  rw [hdv]
  change _ = if D.isUp y then _ else _ at hs
  subst hv'
  simp only [σ, shiftCut, Diagram.Sliced.cross] at hs ⊢
  cases side
  · simp only [Bool.false_eq_true, if_false] at hs ⊢
    split_ifs at hs ⊢ <;> simp only [Prod.mk.injEq, Bool.true_eq_false, false_and, and_false,
      true_and] at hs ⊢ <;> omega
  · have := hr0 rfl
    simp only [if_true] at hs ⊢
    split_ifs at hs ⊢ <;> simp only [Prod.mk.injEq, Bool.false_eq_true,
      false_and, and_false, true_and] at hs ⊢ <;> omega

/-- The ring is a closed chain. -/
theorem isChain_ring :
    List.IsChain (Steps ((D.insertLevels j t p h.lt_leaves).map Level.Shape.row)
        (D.insertDirs j p))
      (((ringPath p).map fun z => (j + 1 + z.1, z.2)) ++ [(j + 1, p + 1)]) := by
  obtain ⟨hpd, hld, hrd⟩ := h.getD_ringDirs_ring
  have hd : ∀ a, 1 ≤ a → a ≤ 5 →
      (D.insertDirs j p).getD (j + a) [] = ringDirs (D.dirs.getD j []) p := fun a h1 h5 => by
    rw [h.getD_insertDirs, if_neg (by omega), if_pos (by omega)]
  obtain ⟨t0, t5⟩ := Level.Shape.simpleThrough_ringShape_turn t p h.lt_leaves
  obtain ⟨l1, r1⟩ := Level.Shape.simpleThrough_ringShape_sides t p h.lt_leaves (a := 1)
    (by decide) (by decide)
  obtain ⟨l2, r2⟩ := Level.Shape.simpleThrough_ringShape_sides t p h.lt_leaves (a := 2)
    (by decide) (by decide)
  obtain ⟨l3, r3⟩ := Level.Shape.simpleThrough_ringShape_sides t p h.lt_leaves (a := 3)
    (by decide) (by decide)
  obtain ⟨l4, r4⟩ := Level.Shape.simpleThrough_ringShape_sides t p h.lt_leaves (a := 4)
    (by decide) (by decide)
  have L : ∀ a : Fin 6, Diagram.Sliced.layer ((D.insertLevels j t p h.lt_leaves).map
      Level.Shape.row) (j + (a : ℕ)) = (ringShape t p h.lt_leaves a).row :=
    h.layer_insertLevels_ring
  have L0 := L 0
  have L1 := L 1
  have L2 := L 2
  have L3 := L 3
  have L4 := L 4
  have L5 := L 5
  simp at L0 L1 L2 L3 L4 L5 l1 l2 l3 l4
  simp only [ringPath, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.isChain_cons_cons, List.IsChain.singleton, and_true, Nat.add_assoc, Nat.reduceAdd]
  unfold Steps Level.entrance Diagram.Sliced.next Diagram.Sliced.exit
  simp only [hd 1 le_rfl (by omega), hd 2 (by omega) (by omega), hd 3 (by omega) (by omega),
    hd 4 (by omega) (by omega), hd 5 (by omega) le_rfl, hpd, hld, hrd, Bool.false_eq_true, if_true,
    if_false, show j + 5 - 1 = j + 4 by omega, show j + 4 - 1 = j + 3 by omega,
    show j + 3 - 1 = j + 2 by omega, show j + 2 - 1 = j + 1 by omega, show j + 1 - 1 = j by omega,
    L0, L1, L2, L3, L4, L5, l1, l2, l3, l4, r1, r2, r3, r4, t0, t5, Diagram.Sliced.cross,
    Nat.add_assoc, Nat.reduceAdd, and_self]

end IsRingSite

end ParenthesizedDiagram

end Kontsevich
