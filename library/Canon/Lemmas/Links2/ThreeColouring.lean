import Canon.Lemmas.Diagram.SlicedStateSum

/-!
# Colourings of sliced diagrams with three colours

The Fox colourings of a sliced tangle diagram with three colours, counted by a state sum.

## Main definitions

* `Published2.ThreeColouring.colour`: the weights of the state sum.
* `Published2.ThreeColouring.IsSame`: two diagrams with the same numbers of colourings.
-/

namespace Published2.ThreeColouring

open Diagram Diagram.Sliced

/-- The weights of the colourings with three colours: an upper strand keeps its colour, and a lower
strand is reflected in the colour of the upper one. -/
def colour : Weights ℤ (ZMod 3) where
  pos x y u v := if u = y then if v = 2 * y - x then 1 else 0 else 0
  neg x y u v := if u = 2 * x - y then if v = x then 1 else 0 else 0
  cup x y := if x = y then 1 else 0
  cap u v := if u = v then 1 else 0

variable {s : List Elementary} {f : List (ZMod 3) → ℤ} {x y : ZMod 3} {u : List (ZMod 3)}

/-- A vertical strand keeps its colour. -/
theorem rowOp_id : colour.rowOp (.id :: s) f (x :: u) = colour.rowOp s (fun v => f (x :: v)) u :=
  rfl

/-- The colours below a crossing `crossPos`. -/
theorem rowOp_pos : colour.rowOp (.crossPos :: s) f (x :: y :: u) =
    colour.rowOp s (fun v => f (y :: (2 * y - x) :: v)) u := by
  simp [Weights.rowOp, colour]

/-- The colours below a crossing `crossNeg`. -/
theorem rowOp_neg : colour.rowOp (.crossNeg :: s) f (x :: y :: u) =
    colour.rowOp s (fun v => f ((2 * x - y) :: x :: v)) u := by
  simp [Weights.rowOp, colour]

/-- A maximum has any colour. -/
theorem rowOp_max : colour.rowOp (.max :: s) f u =
    ∑ i, colour.rowOp s (fun v => f (i :: i :: v)) u := by
  simp [Weights.rowOp, colour]

/-- The two ends of a minimum have the same colour. -/
theorem rowOp_min : colour.rowOp (.min :: s) f (x :: y :: u) =
    if x = y then colour.rowOp s f u else 0 := by
  simp [Weights.rowOp, colour]

/-- A row without pieces. -/
theorem rowOp_nil : colour.rowOp [] f u = f u :=
  rfl

/-- The two words have the same ends and the same numbers of colourings, whatever the colours of the
ends are. -/
def IsSame (M M' : List (List Elementary)) : Prop :=
  ∃ b t, IsSliced M b t ∧ IsSliced M' b t ∧ colour.Same t M M'

/-- The relation is symmetric. -/
theorem IsSame.symm {M M' : List (List Elementary)} (h : IsSame M M') : IsSame M' M :=
  let ⟨b, t, h1, h2, h3⟩ := h
  ⟨b, t, h2, h1, fun f u hu => (h3 f u hu).symm⟩

end Published2.ThreeColouring
