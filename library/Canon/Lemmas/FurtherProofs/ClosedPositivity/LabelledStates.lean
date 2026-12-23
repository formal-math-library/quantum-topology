import Canon.Lemmas.StateCircles.Basic

/-!
# Labelled states of a diagram given by its edges

A diagram with crossings `C` has the darts `C × ZMod 4`: the dart `(c, i)` is the `i`-th end of an
edge at the crossing `c`, counted counterclockwise, and the corner `(c, i)` lies between the darts
`(c, i)` and `(c, i + 1)`. The map `e` sends a dart to the other end of its edge.

A state `s : C → Bool` smooths every crossing. At a crossing with value `true` the even corners are
joined, so that the arcs join the darts `1, 2` and `3, 0`; at a crossing with value `false` the odd
corners are joined and the arcs join `0, 1` and `2, 3`. A labelled state marks every circle of the
smoothing by `false` (the unit `1`) or `true` (the generator `X` with square zero).

* `arc s`: the arcs of the smoothing;
* `circle e s`: two darts lie on one circle;
* `LabelledState e`: the labelled states;
* `Step c x y`: the labelled state `y` occurs in the image of `x` under the change of smoothing
  at `c`.
-/

namespace FurtherProofs.ClosedPositivity

open StateCircles

variable {C : Type*}

/-- The arcs of the smoothing `s`: the dart at the other end of the arc that starts at `d`. -/
def arc (s : C → Bool) (d : C × ZMod 4) : C × ZMod 4 :=
  (d.1, (if s d.1 then -1 else 1) - d.2)

/-- An arc stays at its crossing. -/
@[simp] theorem arc_fst (s : C → Bool) (d : C × ZMod 4) : (arc s d).1 = d.1 := rfl

/-- The arcs of a smoothing are an involution. -/
@[simp] theorem arc_arc (s : C → Bool) (d : C × ZMod 4) : arc s (arc s d) = d :=
  Prod.ext rfl (sub_sub_cancel _ _)

/-- An arc joins different darts. -/
theorem arc_ne (s : C → Bool) (d : C × ZMod 4) : arc s d ≠ d := by
  have key : ∀ (i : ZMod 4) (b : Bool), (if b then -1 else 1) - i ≠ i := by decide
  exact fun h => key d.2 (s d.1) (congrArg Prod.snd h)

/-- The relation that two darts lie on one circle of the smoothing `s`. -/
abbrev circle (e : C × ZMod 4 → C × ZMod 4) (s : C → Bool) : Setoid (C × ZMod 4) :=
  circleSetoid e (arc s)

/-- A state together with a label on each of its circles: `false` stands for the unit and `true` for
the generator with square zero. -/
@[ext] structure LabelledState (e : C × ZMod 4 → C × ZMod 4) where
  /-- The smoothing of every crossing. -/
  state : C → Bool
  /-- The label of the circle through a dart. -/
  label : C × ZMod 4 → Bool
  label_edge : ∀ d, label (e d) = label d
  label_arc : ∀ d, label (arc state d) = label d

variable {e : C × ZMod 4 → C × ZMod 4}

/-- Labels are constant on circles. -/
theorem LabelledState.label_eq (x : LabelledState e) {d d' : C × ZMod 4}
    (h : circle e x.state d d') : x.label d = x.label d' := by
  refine Setoid.eqvGen_le (s := Setoid.ker x.label) ?_ h
  rintro a b (rfl | rfl)
  · exact (x.label_edge a).symm
  · exact (x.label_arc a).symm

/-- A labelled state from a function that is constant on circles. -/
def LabelledState.ofLabel (s : C → Bool) (l : C × ZMod 4 → Bool)
    (h : ∀ d d', circle e s d d' → l d = l d') : LabelledState e where
  state := s
  label := l
  label_edge d := (h _ _ (circleSetoid_apply_left e (arc s) d)).symm
  label_arc d := (h _ _ (circleSetoid_apply_right e (arc s) d)).symm

instance [Finite C] : Finite (LabelledState e) :=
  Finite.of_injective (fun x => (x.state, x.label)) fun _ _ h =>
    LabelledState.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The labelled state `y` occurs in the image of `x` under the change of the smoothing at `c` from
`true` to `false`. Away from the crossing the labels agree. If two circles merge, the product of
their labels is the label of the new one; if a circle is cut in two, the new labels occur in the
coproduct of the old one. If the number of circles does not change, there is no such `y`. -/
def Step [DecidableEq C] (c : C) (x y : LabelledState e) : Prop :=
  x.state c = true ∧ y.state = Function.update x.state c false ∧
    (∀ d, ¬ circle e x.state d (c, 0) → ¬ circle e x.state d (c, 2) → y.label d = x.label d) ∧
    (¬ circle e x.state (c, 0) (c, 2) ∧ (x.label (c, 0) && x.label (c, 2)) = false ∧
        y.label (c, 0) = (x.label (c, 0) || x.label (c, 2)) ∨
      ¬ circle e y.state (c, 0) (c, 2) ∧ (y.label (c, 0) || y.label (c, 2)) = true ∧
        x.label (c, 0) = (y.label (c, 0) && y.label (c, 2)))

end FurtherProofs.ClosedPositivity
