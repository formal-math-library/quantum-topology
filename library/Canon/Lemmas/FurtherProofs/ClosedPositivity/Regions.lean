import Canon.Lemmas.FurtherProofs.ClosedPositivity.LabelledStates

/-!
# Regions of a partly smoothed diagram and their chips

The faces of a diagram with edges `e` are the cycles of `faceNext e`: from the corner `(c, i)` go
along the edge of the dart `(c, i)` and turn sharply left. A partial state `p : C → Option Bool`
smooths the crossings with a value. At such a crossing two opposite corners are joined (`join p`),
and the classes of corners under `faceNext e` and `join p` are the regions of the partly smoothed
diagram (`region e p`). The region of the corner `(c, i)` lies on the left of the dart `(c, i)`,
directed away from `c`, and the region of `(c, i - 1)` on its right.

The Euler characteristics of the faces are given by a function `u` on the corners: the sum of `u`
over a face is its Euler characteristic, hence at most one, and exactly one for a disc. A region has
the Euler characteristic of its faces minus the number of its joints. Its chips `chips e u p` are
the number of its odd corners at crossings without a value, minus twice its Euler characteristic.
-/

namespace FurtherProofs.ClosedPositivity

open StateCircles Finset

variable {C : Type*}

/-- The corners `0` and `2` of a crossing are even, the corners `1` and `3` odd. -/
def isEven (i : ZMod 4) : Bool := decide (i = 0 ∨ i = 2)

/-- Neighbouring corners have different parities. -/
@[simp] theorem isEven_add_one (i : ZMod 4) : isEven (i + 1) = !isEven i := by
  revert i; decide

/-- Neighbouring corners have different parities. -/
@[simp] theorem isEven_sub_one (i : ZMod 4) : isEven (i - 1) = !isEven i := by
  revert i; decide

/-- Opposite corners have the same parity. -/
@[simp] theorem isEven_add_two (i : ZMod 4) : isEven (i + 2) = isEven i := by
  revert i; decide

/-- The next corner of a face, counterclockwise. -/
def faceNext (e : C × ZMod 4 → C × ZMod 4) (d : C × ZMod 4) : C × ZMod 4 :=
  ((e d).1, (e d).2 - 1)

/-- The corner that the smoothing joins to `d`, or `d` itself if it is not joined to another one. -/
def join (p : C → Option Bool) (d : C × ZMod 4) : C × ZMod 4 :=
  if p d.1 = some (isEven d.2) then (d.1, d.2 + 2) else d

/-- The relation that two corners lie in one region of the partly smoothed diagram. -/
abbrev region (e : C × ZMod 4 → C × ZMod 4) (p : C → Option Bool) : Setoid (C × ZMod 4) :=
  circleSetoid (faceNext e) (join p)

/-- The weight of a corner is `1` if it is joined to another one, or odd at a crossing without
a value. -/
def cornerWeight (p : C → Option Bool) (d : C × ZMod 4) : ℤ :=
  if isEven d.2 = decide (p d.1 = some true) then 1 else 0

open Classical in
/-- The chips of the region of a corner. The corners of weight `1` in the region are its odd corners
at crossings without a value and two for each of its joints. -/
noncomputable def chips [Fintype C] (e : C × ZMod 4 → C × ZMod 4) (u : C × ZMod 4 → ℤ)
    (p : C → Option Bool) (d : C × ZMod 4) : ℤ :=
  ∑ d' with region e p d d', (cornerWeight p d' - 2 * u d')

end FurtherProofs.ClosedPositivity
