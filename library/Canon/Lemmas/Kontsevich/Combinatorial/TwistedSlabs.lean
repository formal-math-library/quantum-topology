/-
A word of crossings, cups and caps with curls at its extrema, and its list of events.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.PlatSlabs
import Canon.Lemmas.StrandChord.SlicedPlat.Word
import Canon.Lemmas.Tangle.MorseWord

/-!
# Curls at the extrema of a word of slabs

The slabs of a closed diagram, read from the top down, are a list of events of a sliced diagram.
A maximum that is passed from right to left becomes, in the plat of these events, a maximum
passed from left to right above a crossing of its legs, and this is the old maximum with a
negative curl on its left leg; the same holds at the minima.  So the words of the diagram and of
the plat are compared with curls at the extrema: the negative curls of these exchanges and, so
that the components can be told apart, a prescribed number of curls below each maximum.

## Main definitions

* `Kontsevich.Plat.eventOfSlab`, `Kontsevich.Plat.slabEvents`: the events of a word.
* `Kontsevich.Plat.numCaps`: the number of maxima of a word.
* `Kontsevich.Plat.twistedSlab`, `Kontsevich.Plat.twistedSlabs`: the word with curls at its
  extrema.

## Main statements

* `Kontsevich.Plat.isPath_twistedSlabs`: the word with curls has the ends of the word.
-/

open Autonomous.WordCat StrandChord.SlicedPlat TangleB

namespace Kontsevich

namespace Plat

/-- The event of a slab; the flag of an extremum says that its left leg is directed downwards. -/
def eventOfSlab : Slab RibbonCat.sig → Event
  | ⟨L, .box g, _⟩ => .cross L.length g.1
  | ⟨L, .cap s, _⟩ => .cap L.length (!s)
  | ⟨L, .cup s, _⟩ => .cup L.length s

/-- The events of a word of slabs, from the top down. -/
def slabEvents (w : List (Slab RibbonCat.sig)) : List Event :=
  (w.map eventOfSlab).reverse

/-- The number of maxima of a word of slabs. -/
def numCaps : List (Slab RibbonCat.sig) → ℕ
  | [] => 0
  | ⟨_, .cap _, _⟩ :: w => numCaps w + 1
  | _ :: w => numCaps w

/-- A slab with curls at an extremum: `m` curls on the left leg of a maximum, one fewer if this
leg is directed downwards, and a negative curl on the left leg of a minimum if it is directed
downwards. -/
def twistedSlab (m : ℤ) : Slab RibbonCat.sig → List (Slab RibbonCat.sig)
  | ⟨L, .box g, R⟩ => [⟨L, .box g, R⟩]
  | ⟨L, .cap s, R⟩ => twistSlabs (if s then m else m - 1) (!s) L (s :: R) ++ [⟨L, .cap s, R⟩]
  | ⟨L, .cup s, R⟩ => ⟨L, .cup s, R⟩ :: twistSlabs (if s then -1 else 0) s L ((!s) :: R)

/-- A word with curls at its extrema, `N j` of them below the maximum number `j`, the maxima
numbered from `0` at the top. -/
def twistedSlabs (N : ℕ → ℤ) : List (Slab RibbonCat.sig) → List (Slab RibbonCat.sig)
  | [] => []
  | s :: w => twistedSlab (N (numCaps w)) s ++ twistedSlabs N w

/-- The number of maxima is additive. -/
theorem numCaps_append (w w' : List (Slab RibbonCat.sig)) :
    numCaps (w ++ w') = numCaps w + numCaps w' := by
  induction w with
  | nil => simp [numCaps]
  | cons s w ih =>
    obtain ⟨L, g, R⟩ := s
    cases g <;> simp [numCaps, ih, Nat.add_right_comm]

/-- Curls at the extrema of a composed word. -/
theorem twistedSlabs_append (N : ℕ → ℤ) (w w' : List (Slab RibbonCat.sig)) :
    twistedSlabs N (w ++ w') =
      twistedSlabs (fun j => N (numCaps w' + j)) w ++ twistedSlabs N w' := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    simp only [List.cons_append, twistedSlabs, ih, numCaps_append, List.append_assoc]
    rw [add_comm (numCaps w)]

/-- A slab with curls has the ends of the slab. -/
theorem isPath_twistedSlab (m : ℤ) (s : Slab RibbonCat.sig) :
    IsPath (S := RibbonCat.sig) s.src (twistedSlab m s) s.tgt := by
  obtain ⟨L, g, R⟩ := s
  cases g with
  | box g => exact ⟨rfl, rfl⟩
  | cap s =>
    refine IsPath.append (Y := L ++ ((!s) :: s :: R)) ?_ ?_
    · simpa [Slab.src, Gen.dom] using isPath_twistSlabs (if s then m else m - 1) (!s) L (s :: R)
    · simp [IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod]
  | cup s =>
    refine ⟨rfl, ?_⟩
    simpa [Slab.tgt, Gen.cod] using
      isPath_twistSlabs (if s then -1 else 0) s L ((!s) :: R)

/-- A word with curls has the ends of the word. -/
theorem isPath_twistedSlabs (N : ℕ → ℤ) {v w : List Bool} {W : List (Slab RibbonCat.sig)}
    (h : IsPath v W w) : IsPath v (twistedSlabs N W) w := by
  induction W generalizing v with
  | nil => exact h
  | cons s W ih =>
    obtain ⟨rfl, h'⟩ := h
    exact (isPath_twistedSlab _ s).append (ih h')

end Plat

end Kontsevich
