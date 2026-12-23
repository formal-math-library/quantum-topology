/-
Column programs and the events of a sliced web.
-/
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Logic.Function.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Column programs for sliced webs

A generic height function on a plane web gives at each regular level the list of the winding
numbers of the regions, from left to right, and between two levels an event: two strands merge or
cap off, or a strand splits or a cup appears.  In a column program every column carries a true
height and an upward height, congruent modulo `N`, the upward ones falling by at most `N` from
one column to the next, and one column changes at a time.  A change is a bend of a strand or one
of the events.

## Main definitions

* `GlFoam.SliceEvent`, `GlFoam.SliceStep`, `GlFoam.SliceChain`: events of a sliced web.
* `GlFoam.IsColumnState`: true and upward heights of the columns.
* `GlFoam.ColumnChange`, `GlFoam.ColumnRun`: changes of one column, and the events they make.
* `GlFoam.columnEvent`: the event of a change.
-/

namespace GlFoam

open Function

/-- An event between two regular levels of a sliced web.  The number is that of the strands to the
left of it; a split and a cup also give the height of the new region. -/
inductive SliceEvent where
  /-- Two strands merge. -/
  | merge (k : ℕ)
  /-- Two strands cap off. -/
  | cap (k : ℕ)
  /-- A strand splits. -/
  | split (k : ℕ) (M : ℤ)
  /-- A cup appears. -/
  | cup (k : ℕ) (M : ℤ)

/-- The lists of heights of the regions below and above an event. -/
inductive SliceStep : List ℤ → SliceEvent → List ℤ → Prop
  /-- The middle region ends between two different ones. -/
  | merge (A B : List ℤ) (L M R : ℤ) (h : L ≠ R) :
      SliceStep (A ++ L :: M :: R :: B) (.merge A.length) (A ++ L :: R :: B)
  /-- The middle region ends inside one region. -/
  | cap (A B : List ℤ) (L M : ℤ) :
      SliceStep (A ++ L :: M :: L :: B) (.cap A.length) (A ++ L :: B)
  /-- A region appears between two different ones. -/
  | split (A B : List ℤ) (L M R : ℤ) (h : L ≠ R) :
      SliceStep (A ++ L :: R :: B) (.split A.length M) (A ++ L :: M :: R :: B)
  /-- A region appears inside one region. -/
  | cup (A B : List ℤ) (L M : ℤ) :
      SliceStep (A ++ L :: B) (.cup A.length M) (A ++ L :: M :: L :: B)

/-- The heights of the regions of a regular level: zero outside, and neighbours differ by a
thickness between `1` and `N`. -/
def IsSlice (N : ℕ) (S : List ℤ) : Prop :=
  S.head? = some 0 ∧ S.getLast? = some 0 ∧
    List.IsChain (fun a b => a ≠ b ∧ |a - b| ≤ (N : ℤ)) S

/-- A sequence of regular levels with the events between them. -/
inductive SliceChain (N : ℕ) : List ℤ → List SliceEvent → List ℤ → Prop
  /-- A single level. -/
  | nil (S : List ℤ) : SliceChain N S [] S
  /-- One event more. -/
  | cons {S S' S'' : List ℤ} {e : SliceEvent} {es : List SliceEvent} :
      IsSlice N S → SliceStep S e S' → IsSlice N S' → SliceChain N S' es S'' →
        SliceChain N S (e :: es) S''

/-- True heights `T` and upward heights `U` of the columns: congruent modulo `N`, the true ones
differ by at most `N` between neighbours and the upward ones fall by at most `N`. -/
structure IsColumnState (N : ℕ) (U T : ℤ → ℤ) : Prop where
  /-- The upward heights do not rise to the right. -/
  antitone : ∀ c, U (c + 1) ≤ U c
  /-- They fall by at most `N`. -/
  fall : ∀ c, U c ≤ U (c + 1) + N
  /-- They are congruent to the true ones. -/
  dvd : ∀ c, (N : ℤ) ∣ U c - T c
  /-- The true heights jump by at most `N`. -/
  jump : ∀ c, |T c - T (c + 1)| ≤ N

/-- The column `b` may take the true height `t`: it bends a strand leftwards or lets the region in
it grow into a gap, merges or caps two strands, splits a strand or opens a cup. -/
def ColumnChange (N : ℕ) (T : ℤ → ℤ) (b t : ℤ) : Prop :=
  |t - T b| ≤ N ∧ ((T (b - 1) = T b ∧ (t = T (b + 1) ∨ t ≠ T b)) ∨
    (T (b - 1) ≠ T b ∧ T b ≠ T (b + 1) ∧ t = T (b + 1)))

open Classical in
/-- The number of strands left of the boundary of the columns `b - 1` and `b`. -/
noncomputable def strandsLeft (T : ℤ → ℤ) (b : ℤ) : ℕ :=
  Set.ncard {c : ℤ | c < b - 1 ∧ T c ≠ T (c + 1)}

/-- The event that a change of the column `b` to the true height `t` makes, none for a bend. -/
noncomputable def columnEvent (T : ℤ → ℤ) (b t : ℤ) : Option SliceEvent :=
  if T (b - 1) = T b then
    if t = T (b + 1) then none
    else if T b = T (b + 1) then some (.cup (strandsLeft T b) t)
    else some (.split (strandsLeft T b) t)
  else
    if T (b - 1) = T (b + 1) then some (.cap (strandsLeft T b))
    else some (.merge (strandsLeft T b))

/-- A sequence of changes, each given by the column, its new true height and its new upward
height, from one state to another, with the events that it makes in their order. -/
inductive ColumnRun (N : ℕ) : (ℤ → ℤ) → (ℤ → ℤ) → List (ℤ × ℤ × ℤ) → (ℤ → ℤ) → (ℤ → ℤ) →
    List SliceEvent → Prop
  /-- No change. -/
  | nil {U T : ℤ → ℤ} : IsColumnState N U T → ColumnRun N U T [] U T []
  /-- One change more. -/
  | cons {U T U' T' : ℤ → ℤ} {b t u : ℤ} {ops : List (ℤ × ℤ × ℤ)} {es : List SliceEvent} :
      IsColumnState N U T → ColumnChange N T b t →
        ColumnRun N (update U b u) (update T b t) ops U' T' es →
        ColumnRun N U T ((b, t, u) :: ops) U' T' ((columnEvent T b t).toList ++ es)

namespace ColumnRun

variable {N : ℕ} {U T U' T' U'' T'' : ℤ → ℤ} {ops ops' : List (ℤ × ℤ × ℤ)}
  {es es' : List SliceEvent}

/-- A run ends in a state. -/
theorem isColumnState_right (h : ColumnRun N U T ops U' T' es) : IsColumnState N U' T' := by
  induction h with
  | nil h => exact h
  | cons _ _ _ ih => exact ih

/-- Runs compose. -/
theorem trans (h : ColumnRun N U T ops U' T' es) (h' : ColumnRun N U' T' ops' U'' T'' es') :
    ColumnRun N U T (ops ++ ops') U'' T'' (es ++ es') := by
  induction h with
  | nil _ => exact h'
  | cons h1 h2 _ ih =>
    rw [List.append_assoc]
    exact .cons h1 h2 (ih h')

/-- A single change. -/
theorem single {b t u : ℤ} (h : IsColumnState N U T) (hc : ColumnChange N T b t)
    (h' : IsColumnState N (update U b u) (update T b t)) :
    ColumnRun N U T [(b, t, u)] (update U b u) (update T b t) (columnEvent T b t).toList := by
  simpa using ColumnRun.cons h hc (.nil h')

end ColumnRun

end GlFoam
