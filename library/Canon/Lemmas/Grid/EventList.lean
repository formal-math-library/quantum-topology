/-
Grid diagrams as lists of column events, and the relation of being joined by grid moves.
-/
import Canon.Grid.Moves
import Canon.Lemmas.Grid.LabelledMoves
import Mathlib.Logic.Relation
import Mathlib.Data.Real.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort

/-!
# Grid diagrams as lists of column events

A planar grid diagram is determined by the list of its columns, read from the left, each column
being recorded by the heights of its `X` and of its `O`.  Such a pair is called an event: along
the oriented link, wrapped on a cylinder about an axis parallel to the columns so that every row
is run towards the right, a strand leaves the row of the `X` and arrives in the row of the `O`.
The heights may be any real numbers, and only their order matters, which makes it possible to
insert a new row between two rows without renumbering, and to describe a change in one part of a
diagram as a change of a sublist.

## Main definitions

* `Grid.Events.Valid E`: the list of events `E` is the list of the columns of a grid diagram.
* `Grid.Events.step`, `Grid.Events.after`, `Grid.Events.init`: the set of the rows that carry a
  strand, after an event, after a list of events, and on the left of the first column.
* `Grid.Events.sym`, `Grid.Events.jw`: the jump of an event in terms of the ranks of the rows
  among the rows that carry a strand, and the list of the jumps of a list of events.
* `Grid.Events.Runs A E`: the events of `E` can be read one after the other from the rows `A`.
* `Grid.Events.Apart`: two events that are not interleaved, so that a commutation of columns
  may exchange them.
* `Grid.Events.strands`, `Grid.Events.word`: the number of strands and the braid word of a list
  of events; `Grid.Events.letters`, `Grid.Events.wordOf`, `Grid.Events.unitJump`,
  `Grid.Events.closing` and `Grid.finWord` describe words of crossings and lists of jumps.
* `Grid.Diagram.IsDiagOf D E`: the list `E` of real events is the list of the columns of the
  diagram `D`, for some increasing heights of its rows.
* `Grid.Events.Coloured χ E`: for a colouring `χ` of the heights, every event of `E` joins two
  heights of one colour, so that the colours number the components of the link;
  `Grid.Events.DenseColours χ`: every colour occurs between any two heights.
* `Grid.Events.labels χ A`: the colours of the rows of `A`, from the lowest to the highest;
  `Grid.Events.labelStep`, `Grid.Events.labelsAfter`: what a jump, and a list of jumps, does to
  such a list of colours.
* `Grid.Events.MoveEquiv χ E E'`: the diagrams of the lists `E` and `E'`, their columns labelled
  by the colours of the heights they leave, are joined by labelled grid moves.
* `Grid.Events.Joined χ d L d' L'`: all valid coloured lists with the strands and the word `d`
  and the colours `L` of the strands are joined by labelled grid moves to all those with `d'`
  and `L'`.
-/

namespace Grid

namespace Events

section Colour

variable {H κ : Type*}

/-- For the colouring `χ` of the heights, every event of the list `E` joins two heights of one
colour: the colour of a height is then the same all along a component of the link. -/
def Coloured (χ : H → κ) (E : List (H × H)) : Prop := ∀ e ∈ E, χ e.1 = χ e.2

/-- The empty list of events is coloured. -/
theorem coloured_nil (χ : H → κ) : Coloured χ [] := fun _ h => absurd h List.not_mem_nil

/-- A list of events is coloured if its first event and the rest are. -/
theorem coloured_cons {χ : H → κ} {e : H × H} {E : List (H × H)} :
    Coloured χ (e :: E) ↔ χ e.1 = χ e.2 ∧ Coloured χ E := by
  simp [Coloured]

/-- Two lists of events, one after the other, are coloured if both are. -/
theorem coloured_append {χ : H → κ} {E E' : List (H × H)} :
    Coloured χ (E ++ E') ↔ Coloured χ E ∧ Coloured χ E' := by
  simp only [Coloured, List.mem_append]
  exact ⟨fun h => ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩,
    fun h e he => he.elim (h.1 e) (h.2 e)⟩

/-- A list with the events of a coloured list in another order is coloured. -/
theorem Coloured.perm {χ : H → κ} {E E' : List (H × H)} (h : Coloured χ E)
    (hp : E.Perm E') : Coloured χ E' := fun e he => h e (hp.mem_iff.2 he)

/-- The colours of the strands, listed by rank, after the jump `j`: the colour at the rank
`j.1` is taken out and put in again at the rank `j.2.1`. -/
def labelStep (L : List κ) (j : ℕ × ℕ × Bool) : List κ :=
  if h : j.1 < L.length then (L.eraseIdx j.1).insertIdx j.2.1 L[j.1] else L

/-- The colours of the strands, listed by rank, after the jumps of the list `J`. -/
def labelsAfter (L : List κ) (J : List (ℕ × ℕ × Bool)) : List κ :=
  J.foldl labelStep L

/-- No jump changes nothing. -/
theorem labelsAfter_nil (L : List κ) : labelsAfter L [] = L := rfl

/-- The colours of the strands after a list of jumps are found one jump at a time. -/
theorem labelsAfter_cons (L : List κ) (j : ℕ × ℕ × Bool) (J : List (ℕ × ℕ × Bool)) :
    labelsAfter L (j :: J) = labelsAfter (labelStep L j) J := rfl

/-- The colours of the strands after two lists of jumps. -/
theorem labelsAfter_append (L : List κ) (J J' : List (ℕ × ℕ × Bool)) :
    labelsAfter L (J ++ J') = labelsAfter (labelsAfter L J) J' := by
  simp [labelsAfter, List.foldl_append]

end Colour

variable {H : Type*} [LinearOrder H]

/-- The list `E` of events is the list of the columns of a grid diagram whose rows are the
heights that occur: no height is left twice, no height is reached twice, the heights left are the
heights reached, and no event leaves and reaches the same height. -/
def Valid (E : List (H × H)) : Prop :=
  (E.map Prod.fst).Nodup ∧ (E.map Prod.snd).Nodup ∧
    (∀ y, y ∈ E.map Prod.fst ↔ y ∈ E.map Prod.snd) ∧ ∀ e ∈ E, e.1 ≠ e.2

/-- The rows that carry a strand after the event `e`, if the rows in `A` carried one before it:
the strand of the row `e.1` has gone to the row `e.2`. -/
def step (A : Finset H) (e : H × H) : Finset H := insert e.2 (A.erase e.1)

/-- The rows that carry a strand after the events of the list `E`, if the rows in `A` carried one
before them. -/
def after (A : Finset H) (E : List (H × H)) : Finset H := E.foldl step A

/-- The rows that carry a strand on the left of the first event of the list `E`: the heights that
are left before they are reached. -/
def init (E : List (H × H)) : Finset H :=
  (E.map Prod.fst).toFinset.filter fun y =>
    (E.map Prod.fst).idxOf y < (E.map Prod.snd).idxOf y

/-- The jump of the event `e` when the rows in `A` carry a strand: the rank of the row that is
left among the rows of `A`, the rank of the row that is reached among the rows that carry a
strand after the event, both counted from the bottom, and whether the jump goes upwards. -/
def sym (A : Finset H) (e : H × H) : ℕ × ℕ × Bool :=
  ((A.filter (· < e.1)).card, ((A.erase e.1).filter (· < e.2)).card, decide (e.1 < e.2))

/-- The list of the jumps of the events of a list, if the rows in `A` carry a strand before its
first event. -/
def jw : Finset H → List (H × H) → List (ℕ × ℕ × Bool)
  | _, [] => []
  | A, e :: E => sym A e :: jw (step A e) E

/-- No event changes nothing. -/
theorem after_nil (A : Finset H) : after A [] = A := rfl

/-- The rows that carry a strand after a list of events are found one event at a time. -/
theorem after_cons (A : Finset H) (e : H × H) (E : List (H × H)) :
    after A (e :: E) = after (step A e) E := rfl

/-- The rows that carry a strand after two lists of events. -/
theorem after_append (A : Finset H) (E E' : List (H × H)) :
    after A (E ++ E') = after (after A E) E' := by
  simp [after, List.foldl_append]

/-- The jumps of two lists of events, one after the other. -/
theorem jw_append (A : Finset H) (E E' : List (H × H)) :
    jw A (E ++ E') = jw A E ++ jw (after A E) E' := by
  induction E generalizing A with
  | nil => rfl
  | cons e E ih => simp [jw, after_cons, ih]

/-- There are as many jumps as events. -/
theorem length_jw (A : Finset H) (E : List (H × H)) : (jw A E).length = E.length := by
  induction E generalizing A with
  | nil => rfl
  | cons e E ih => simp [jw, ih]

/-- The list `E` of events can be read from the set `A` of rows: every event leaves a row that
carries a strand at that moment and reaches a row that carries none. -/
def Runs : Finset H → List (H × H) → Prop
  | _, [] => True
  | A, e :: E => e.1 ∈ A ∧ e.2 ∉ A ∧ Runs (step A e) E

/-- The two events are not interleaved: their four heights are different, and the intervals
between the two heights of each event are disjoint or one contains the other. -/
def Apart (e f : H × H) : Prop :=
  max e.1 e.2 < min f.1 f.2 ∨ max f.1 f.2 < min e.1 e.2 ∨
    (min e.1 e.2 < min f.1 f.2 ∧ max f.1 f.2 < max e.1 e.2) ∨
    (min f.1 f.2 < min e.1 e.2 ∧ max e.1 e.2 < max f.1 f.2)

/-- The number of strands of a list of events: the number of the rows that carry a strand on
the left of the first event. -/
def strands (E : List (H × H)) : ℕ := (init E).card

/-- The crossings of a jump from the rank `p` to the rank `q`, as pairs of a position and a
sign: upwards through the positions `p, p + 1, …, q - 1` with the sign `false`, downwards
through the positions `p - 1, p - 2, …, q` with the sign `true`. -/
def letters (p q : ℕ) : List (ℕ × Bool) :=
  if p ≤ q then (List.range' p (q - p)).map fun i => (i, false)
  else (List.range' q (p - q)).reverse.map fun i => (i, true)

/-- The crossings of a list of jumps. -/
def wordOf (J : List (ℕ × ℕ × Bool)) : List (ℕ × Bool) := J.flatMap fun j => letters j.1 j.2.1

/-- The braid word of a list of events: the crossings of its jumps, from the first event to the
last. -/
def word (E : List (H × H)) : List (ℕ × Bool) := wordOf (jw (init E) E)

/-- The jump that makes the single crossing `l`: for the sign `false` the strand of rank `l.1`
jumps over the next strand above it, for the sign `true` the strand of rank `l.1 + 1` jumps over
the next strand below it. -/
def unitJump (l : ℕ × Bool) : ℕ × ℕ × Bool :=
  if l.2 then (l.1 + 1, l.1, false) else (l.1, l.1 + 1, true)

/-- A list of jumps without crossings in which each of `s` strands jumps twice: first every
strand jumps upwards, the highest one first, then every strand jumps downwards, the lowest one
first. -/
def closing (s : ℕ) : List (ℕ × ℕ × Bool) :=
  ((List.range s).reverse.map fun r => (r, r, true)) ++ (List.range s).map fun r => (r, r, false)

/-- Every colour of the colouring `χ` occurs between any two heights. -/
def DenseColours {κ : Type*} (χ : H → κ) : Prop :=
  ∀ (i : κ) (a b : H), a < b → ∃ h, a < h ∧ h < b ∧ χ h = i

/-- The colours of the rows of `A`, listed from the lowest row to the highest. -/
def labels {κ : Type*} (χ : H → κ) (A : Finset H) : List κ := A.sort.map χ

end Events

/-- The letters of a word of crossings as generators of the braid group on `s` strands and
their inverses; a letter whose position is not smaller than `s - 1` is dropped. -/
def finWord (s : ℕ) (w : List (ℕ × Bool)) : List (Fin (s - 1) × Bool) :=
  w.filterMap fun l => if h : l.1 < s - 1 then some (⟨l.1, h⟩, l.2) else none

namespace Diagram

variable {n : ℕ}

/-- The list `E` of real events is the list of the columns of the grid diagram `D`, from the
left, for some increasing heights of the rows of `D`: the column `j` is recorded by the heights
of its `X` and of its `O`. -/
def IsDiagOf (D : Diagram n) (E : List (ℝ × ℝ)) : Prop :=
  ∃ β : Fin n → ℝ, StrictMono β ∧ E = List.ofFn fun j => (β (D.X j), β (D.O j))

/-- The list of the columns of a diagram of grid number `n` has `n` events. -/
theorem IsDiagOf.length_eq {D : Diagram n} {E : List (ℝ × ℝ)} (h : D.IsDiagOf E) :
    E.length = n := by
  obtain ⟨β, -, rfl⟩ := h
  simp

end Diagram

namespace Events

/-- The grid diagrams of the lists `E` and `E'` of real events are joined by labelled grid
moves, the column of an event being labelled by the colour of the height that the event
leaves. -/
def MoveEquiv {l : ℕ} (χ : ℝ → Fin l) (E E' : List (ℝ × ℝ)) : Prop :=
  ∀ (n n' : ℕ) (D : Diagram n) (D' : Diagram n'), D.IsDiagOf E → D'.IsDiagOf E' →
    D.LMoveEquiv (fun j => χ (E.getD j 0).1) D' (fun j => χ (E'.getD j 0).1)

/-- Any valid coloured list of real events with `d.1` strands, the braid word `d.2` and the
colours `L` of its strands on the left of the first column, from the lowest to the highest, is
joined by labelled grid moves to any valid coloured list with `d'.1` strands, the braid word
`d'.2` and the colours `L'`. -/
def Joined {l : ℕ} (χ : ℝ → Fin l) (d : ℕ × List (ℕ × Bool)) (L : List (Fin l))
    (d' : ℕ × List (ℕ × Bool)) (L' : List (Fin l)) : Prop :=
  ∀ E E' : List (ℝ × ℝ), Valid E → Valid E' → Coloured χ E → Coloured χ E' →
    strands E = d.1 → word E = d.2 → labels χ (init E) = L →
    strands E' = d'.1 → word E' = d'.2 → labels χ (init E') = L' → MoveEquiv χ E E'

end Events

end Grid
