import Canon.Diagram.Sliced
import Canon.Lemmas.StrandChord.SlicedPlat.Reduction

/-!
# The events of a sliced diagram and the elementary pieces

The proofs read a sliced diagram as a list of events, `StrandChord.SlicedPlat.Event`: each level has
one crossing, maximum or minimum at a given place, and a flag says whether the left leg of a maximum
or a minimum is directed downwards.  The official sliced diagrams are words in the elementary pieces
`Diagram.Elementary`, the vertical strands being pieces of their own, with directions of the strands
as a separate datum.

So an event is an elementary piece other than a vertical strand, with its place and, at a maximum or
a minimum, its direction; the lists of events are the sliced diagrams with one such piece in each
row.

## Main results

* `existsUnique_event`: the events are the elementary pieces other than vertical strands, with their
  places and directions.
* `valid_iff_isSliced`: a list of events is valid exactly if the rows that it draws are an official
  sliced diagram with the right number of minima.
* `existsUnique_events`: an official sliced diagram with directions and with one piece other than
  vertical strands in each row is drawn by exactly one list of events.
* `signs_rows_cross`: the flag of a crossing is the official sign for two downward strands.
-/

open Diagram StrandChord.SlicedPlat

namespace Published2.Links.SlicedEvent

/-- The elementary piece of an event. -/
def piece : Event → Elementary
  | .cross _ pos => if pos then .crossPos else .crossNeg
  | .cap _ _ => .max
  | .cup _ _ => .min

/-- The place of an event: the number of edges to the left of its piece. -/
def place : Event → ℕ
  | .cross i _ | .cap i _ | .cup i _ => i

/-- The row of elementary pieces that an event draws below `m` live edges. -/
def row (e : Event) (m : ℕ) : List Elementary :=
  List.replicate (place e) .id ++
    piece e :: List.replicate (m - (place e + (piece e).ends true)) .id

/-- The rows of elementary pieces that a list of events draws below `m` live edges, from the top
down. -/
def rows : List Event → ℕ → List (List Elementary)
  | [], _ => []
  | e :: l, m => row e m :: rows l (simpleEnds (row e m) false)

/-- The flag of a maximum or a minimum tells whether its left leg is directed downwards, for the
directions `t` of the edges above the event and `b` of those below it, upwards being `true`. -/
def IsDirected : Event → List Bool → List Bool → Prop
  | .cross _ _, _, _ => True
  | .cap i flip, _, b => b.getD i false = !flip
  | .cup i flip, t, _ => t.getD i false = !flip

/-- The flags of a list of events fit the directions `o` of the edges on the lines between them. -/
def AreDirected : List Event → List (List Bool) → Prop
  | [], _ => True
  | e :: l, o => IsDirected e o.headI o.tail.headI ∧ AreDirected l o.tail

/-- The number of ends of a piece between vertical strands. -/
theorem simpleEnds_replicate_append (i j : ℕ) (g : Elementary) (b : Bool) :
    simpleEnds (List.replicate i .id ++ g :: List.replicate j .id) b = i + g.ends b + j := by
  simp [simpleEnds, Elementary.ends, add_assoc]

/-- **Lists of events are official sliced diagrams.**  A list of events fits on `n` pairs of edges,
from a level with `d` ended pairs and `m` live edges down to the level in which all pairs have
ended, exactly if the rows of elementary pieces that it draws are an official sliced diagram with
`m` end points at the top and none at the bottom, and have `n - d` minima. -/
theorem valid_iff_isSliced (n : ℕ) (l : List Event) (d m : ℕ) :
    Valid n l d m ↔
      IsSliced (rows l m) 0 m ∧ d + (rows l m).flatten.count .min = n := by
  induction l generalizing d m with
  | nil => simp [Valid, rows, IsSliced, eq_comm, and_comm]
  | cons e l ih =>
    have hc : (row e m).count .min = if piece e = .min then 1 else 0 := by
      simp [row, List.count_cons, List.count_replicate]
    rw [rows, IsSliced, List.flatten_cons, List.count_append, hc, ← add_assoc, and_assoc, ← ih]
    rw [row, simpleEnds_replicate_append, simpleEnds_replicate_append]
    cases e with
    | cross i pos =>
      have hp : piece (.cross i pos) ≠ .min := by cases pos <;> simp [piece]
      have h₂ : ∀ b, (piece (.cross i pos)).ends b = 2 := fun b => by
        cases pos <;> simp [piece, Elementary.ends]
      rw [if_neg hp, h₂, h₂, Valid]
      simp only [place, add_zero]
      constructor
      · rintro ⟨h₁, -, h⟩
        rw [show i + 2 + (m - (i + 2)) = m by omega]
        exact ⟨rfl, h⟩
      · rintro ⟨h₁, h⟩
        rw [h₁] at h
        exact ⟨by omega, h.facts.2, h⟩
    | cap i fl =>
      rw [if_neg (by simp [piece]), Valid]
      simp only [place, piece, Elementary.ends, add_zero]
      constructor
      · rintro ⟨h₁, -, h⟩
        rw [show i + 2 + (m - i) = m + 2 by omega]
        exact ⟨by omega, h⟩
      · rintro ⟨h₁, h⟩
        rw [show i + 2 + (m - i) = m + 2 by omega] at h
        have := h.facts.2
        exact ⟨by omega, by omega, h⟩
    | cup i fl =>
      rw [if_pos (by simp [piece]), Valid]
      simp only [place, piece, Elementary.ends, add_zero]
      constructor
      · rintro ⟨h₁, -, h⟩
        rw [show i + (m - (i + 2)) = m - 2 by omega]
        exact ⟨by omega, h⟩
      · rintro ⟨h₁, h⟩
        rw [show i + (m - (i + 2)) = m - 2 by omega] at h
        have := h.facts.2
        exact ⟨by omega, by omega, h⟩

/-- A row with exactly one piece that is not a vertical strand has vertical strands on both sides of
this piece. -/
theorem exists_eq_of_countP {s : List Elementary} (h : s.countP (· ≠ .id) = 1) :
    ∃ i g j, g ≠ .id ∧ s = List.replicate i .id ++ g :: List.replicate j .id := by
  induction s with
  | nil => simp at h
  | cons g s ih =>
    by_cases hg : g = .id
    · rw [List.countP_cons_of_neg (by simpa using hg)] at h
      obtain ⟨i, g', j, hg', rfl⟩ := ih h
      exact ⟨i + 1, g', j, hg', by rw [hg]; rfl⟩
    · rw [List.countP_cons_of_pos (by simpa using hg)] at h
      refine ⟨0, g, s.length, hg, ?_⟩
      have h0 : s.countP (· ≠ .id) = 0 := by omega
      rw [List.countP_eq_zero] at h0
      rw [List.replicate_zero, List.nil_append]
      congr 1
      exact List.eq_replicate_iff.2 ⟨rfl, fun x hx => by simpa using h0 x hx⟩

/-- The number of vertical strands to the left of the first other piece of a row, and this piece,
are determined by the row. -/
theorem eq_and_eq_of_replicate_append {i i' : ℕ} {g g' : Elementary} {t t' : List Elementary}
    (hg : g ≠ .id) (hg' : g' ≠ .id)
    (h : List.replicate i .id ++ g :: t = List.replicate i' .id ++ g' :: t') :
    i = i' ∧ g = g' := by
  induction i generalizing i' with
  | zero =>
    cases i' with
    | zero => exact ⟨rfl, (List.cons.inj h).1⟩
    | succ i' => exact absurd (List.cons.inj h).1 hg
  | succ i ih =>
    cases i' with
    | zero => exact absurd (List.cons.inj h).1.symm hg'
    | succ i' =>
      obtain ⟨rfl, e⟩ := ih (List.cons.inj h).2
      exact ⟨rfl, e⟩

theorem piece_ne_id (e : Event) : piece e ≠ .id := by
  cases e with
  | cross i pos => cases pos <;> simp [piece]
  | cap => simp [piece]
  | cup => simp [piece]

/-- **Events are official elementary pieces**, those other than vertical strands, each with a place
and, at a maximum or a minimum, a direction: for every place `i`, every such piece `g` and all
directions `t`, `b` of the edges above and below there is exactly one event that fits them. -/
theorem existsUnique_event (i : ℕ) {g : Elementary} (hg : g ≠ .id) (t b : List Bool) :
    ∃! e, place e = i ∧ piece e = g ∧ IsDirected e t b := by
  refine existsUnique_of_exists_of_unique ?_ ?_
  · cases g with
    | id => exact absurd rfl hg
    | crossPos => exact ⟨.cross i true, rfl, rfl, trivial⟩
    | crossNeg => exact ⟨.cross i false, rfl, rfl, trivial⟩
    | max => exact ⟨.cap i !(b.getD i false), rfl, rfl, (Bool.not_not _).symm⟩
    | min => exact ⟨.cup i !(t.getD i false), rfl, rfl, (Bool.not_not _).symm⟩
  · rintro (⟨j, x⟩ | ⟨j, x⟩ | ⟨j, x⟩) (⟨j', y⟩ | ⟨j', y⟩ | ⟨j', y⟩) ⟨rfl, rfl, h⟩ ⟨hj, hg, h'⟩ <;>
      obtain rfl : j' = j := hj <;> cases x <;> cases y <;> simp_all [piece, IsDirected]

/-- **Official sliced diagrams are lists of events.**  An official sliced diagram without end points
at the bottom, in each row of which exactly one piece is not a vertical strand, is drawn by exactly
one list of events whose flags fit the directions `o` of its strands. -/
theorem existsUnique_events {w : List (List Elementary)} {m : ℕ} (hw : IsSliced w 0 m)
    (h : ∀ s ∈ w, s.countP (· ≠ .id) = 1) (o : List (List Bool)) :
    ∃! l : List Event, rows l m = w ∧ AreDirected l o := by
  induction w generalizing m o with
  | nil =>
    refine ⟨[], ⟨rfl, trivial⟩, fun l hl => ?_⟩
    cases l with
    | nil => rfl
    | cons e l => exact absurd hl.1 (List.cons_ne_nil _ _)
  | cons s w ih =>
    obtain ⟨i, g, j, hg, rfl⟩ := exists_eq_of_countP (h s List.mem_cons_self)
    obtain ⟨e, ⟨he, heg, hd⟩, hue⟩ := existsUnique_event i hg o.headI o.tail.headI
    subst he heg
    obtain ⟨l, ⟨hl, hdl⟩, hu⟩ := ih hw.2 (fun s hs => h s (List.mem_cons_of_mem _ hs)) o.tail
    have hrow : row e m = List.replicate (place e) .id ++ piece e :: List.replicate j .id := by
      have hm := hw.1
      rw [simpleEnds_replicate_append] at hm
      rw [row, ← hm, Nat.add_sub_cancel_left]
    refine ⟨e :: l, ⟨by rw [rows, hrow, hl], hd, hdl⟩, fun l' hl' => ?_⟩
    cases l' with
    | nil => exact absurd hl'.1.symm (List.cons_ne_nil _ _)
    | cons e' l' =>
      obtain ⟨hr, hd', hdl'⟩ := hl'
      obtain ⟨hr₁, hr₂⟩ := List.cons.inj hr
      obtain ⟨hp, hg'⟩ := eq_and_eq_of_replicate_append (piece_ne_id e') (piece_ne_id e) hr₁
      obtain rfl := hue e' ⟨hp, hg', hd'⟩
      rw [hr₁] at hr₂
      rw [hu l' ⟨hr₂, hdl'⟩]

/-- The flag of a crossing is its official sign when both strands are directed downwards. -/
theorem signs_rows_cross (pos : Bool) :
    Sliced.signs (rows [.cross 0 pos] 2) [[false, false], [false, false]] =
      [if pos then 1 else -1] := by
  cases pos <;> decide

end Published2.Links.SlicedEvent
