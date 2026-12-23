/-
The program of the six-valent foam.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.LocalWalkTables
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylLevels

/-!
# The six-valent program

Four crossings of the letters `a`, `a + 1`, `a`, `a + 1` have five arcs between them.  From the
resolution with thick edges at the first three to the one with thick edges at the last three lead
five walks of one unit: round the first triangle, round the square at the last crossing, two
across the middle and round the second triangle, and the same walks backwards lead back.  With
three roles for the colours at the positions `a`, `a + 1`, `a + 2` the tables of colours follow from
the choices at the thick edges.

* `GlFoam.BraidSix.next`, `GlFoam.BraidSix.inner`: the arcs.
* `GlFoam.BraidSix.program`: the walks of the way there and of the way back.
* `GlFoam.BraidSix.table`: the colours at the crossings.
-/

namespace GlFoam

namespace BraidSix

open LocalStep ChainStep

/-- Where the arcs between the crossings end. -/
def next (x : Fin 4 × Bool) : Fin 4 × Bool :=
  if x = (0, false) then (1, false)
  else if x = (0, true) then (2, false)
  else if x = (1, true) then (2, true)
  else if x = (2, false) then (3, false)
  else (3, true)

/-- The arcs between the crossings. -/
def inner : List (Fin 4 × Bool) :=
  [(0, false), (0, true), (1, true), (2, false), (1, false)]

/-- A step along a piece. -/
abbrev along (c : Fin 4) (k : Fin 8) : LocalStep (Fin 4) :=
  ⟨c, k, true⟩

/-- A step against a piece. -/
abbrev against (c : Fin 4) (k : Fin 8) : LocalStep (Fin 4) :=
  ⟨c, k, false⟩

/-- The five walks of the way there. -/
def forth : List (ChainStep (Fin 4)) :=
  [⟨[along 0 7, along 1 1, along 1 4, along 1 2, along 1 5, along 1 6, along 2 0, against 2 4,
      against 2 1, against 0 6, against 0 5], false, ![true, true, true, false]⟩,
    ⟨[along 3 4, along 3 2, along 3 5, against 3 3], false, ![true, true, true, true]⟩,
    ⟨[along 1 5, along 1 6, along 2 0, along 2 2, along 2 7, along 3 1, along 3 4, against 3 0,
      against 1 7], true, ![true, true, true, true]⟩,
    ⟨[along 0 3, along 0 6, along 2 1, along 2 4, against 2 0, against 1 6, against 1 5,
      against 1 2, against 1 4, against 1 1, against 0 7, against 0 2, against 0 4], true,
      ![false, true, true, true]⟩,
    ⟨[along 1 7, along 3 0, against 3 4, against 3 1, against 2 7, against 2 2, against 2 0,
      against 1 6, against 1 5], false, ![false, true, true, true]⟩]

/-- A walk backwards, leading to the crossings with a thick edge that it came from. -/
def stepBack (x : ChainStep (Fin 4) × (Fin 4 → Bool)) : ChainStep (Fin 4) :=
  ⟨(x.1.walk.map LocalStep.flip).reverse, !x.1.left, x.2⟩

/-- The five walks from one end to the other, backwards for `true`. -/
def program (back : Bool) : List (ChainStep (Fin 4)) :=
  if back then
    ((forth.zip (![true, true, true, false] :: forth.map ChainStep.state)).map stepBack).reverse
  else forth

/-- The crossings with a thick edge at the source and, for `true`, at the target. -/
def wideAt (top : Bool) : Fin 4 → Bool :=
  bif top then ![false, true, true, true] else ![true, true, true, false]

/-- The first of the two positions of a crossing. -/
def position : Fin 4 → Fin 2 :=
  ![0, 1, 0, 1]

/-- The choices at the crossings of an end from those at its thick edges. -/
def choiceAt (top : Bool) (e : Fin 3 → Bool) : Fin 4 → Bool :=
  bif top then ![false, e 0, e 1, e 2] else ![e 0, e 1, e 2, false]

/-- The roles at the level above a crossing of an end. -/
def levelAt (top : Bool) (e : Fin 3 → Bool) (l : ℕ) : Fin 3 → Fin 3 :=
  Vinyl.bottomLevel ((List.ofFn fun c => (position c : ℕ)).take l) id
    ((List.ofFn (choiceAt top e)).take l)

/-- The colours of the pieces of a ladder from those at the two positions above and below. -/
def ladderTable {C : Type*} [DecidableEq C] (wide : Bool) (lo hi lo' hi' : C) :
    Fin 8 → Finset C :=
  if wide then ![{hi}, {lo}, {hi, lo}, ∅, {lo}, {lo'}, {lo'}, {hi'}]
  else ![{hi}, {lo}, {hi}, {lo}, ∅, ∅, {lo'}, {hi'}]

/-- The roles on the pieces at an end. -/
def table (top : Bool) (e : Fin 3 → Bool) (c : Fin 4) : Fin 8 → Finset (Fin 3) :=
  let y := levelAt top e c
  let z := levelAt top e (c + 1 : ℕ)
  ladderTable (wideAt top c) (y (position c).castSucc) (y (position c).succ)
    (z (position c).castSucc) (z (position c).succ)

/-- The thicknesses at an end. -/
def thickness (top : Bool) (c : Fin 4) : Fin 8 → ℕ :=
  stateTable (wideAt top c)

/-- The programs give steps between webs. -/
theorem isProgram : ∀ back, IsProgram next inner (program back) (thickness back) := by
  decide +kernel

/-- A program ends at the other end. -/
theorem thicknessAt_length : ∀ back c k,
    thicknessAt (program back) (thickness back) (program back).length c k =
      thickness (!back) c k := by
  decide +kernel

/-- Every walk runs against some piece. -/
theorem exists_against : ∀ back, ∀ s ∈ program back, ∃ c k, flow s.walk c k = -1 := by
  decide +kernel

end BraidSix

end GlFoam
