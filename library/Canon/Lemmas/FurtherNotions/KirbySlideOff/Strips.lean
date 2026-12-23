/-
The framed links before and after the slide of a foot of a 1-handle, drawn in space.
-/
import Canon.Lemmas.FurtherNotions.KirbySlideOff.Shapes
import Canon.Lemmas.FurtherNotions.KirbySteps.PushLayers

/-!
# The links before and after the slide

The framed links of the two relative 2-handlebodies are strips of half width `ε`.  They differ only
over the right foot of the standing handle `v - 1` and over the feet of the handle `v`.

## Main definitions

* `FurtherNotions.KirbySlideOff.footLegs`: the legs on the right foot of the handle `v - 1`.
* `FurtherNotions.KirbySlideOff.bentStrips`, `FurtherNotions.KirbySlideOff.frontStrips`: their
  continuations, before and after the slide.
* `FurtherNotions.KirbySlideOff.strips`: strips over the feet of the handle `v`.
-/

open Set
open FurtherNotions.RelativeHandlebody

noncomputable section

namespace FurtherNotions.KirbySlideOff

/-- The `n` legs on the right foot of the standing handle `v - 1`, up to the height `1`. -/
def footLegs (v n : ℕ) (ε : ℝ) : Set Space :=
  {q | 1 / 2 < q 2 ∧ q 2 ≤ 1 ∧ |q 1| ≤ ε * spread (q 2 - 1 / 2) ∧
    ∃ j < n, q 0 = 2 * v - 1 / 2 + offset n j * spread (q 2 - 1 / 2)}

/-- The strips that join these legs to the left foot of the handle `v`. -/
def bentStrips (f : ℝ → ℝ) (v n : ℕ) (ε : ℝ) : Set Space :=
  {q | |q 1| ≤ ε ∧ ∃ j < n, ∃ t ∈ Icc (0 : ℝ) 1,
    (q 0, q 2 - 1) = TangleB.bendMap f (2 * v) (2 * v - 1 / 2 + offset n j, t)}

/-- The strips that run from these legs to the right, in front of the legs on the handle `v`. -/
def frontStrips (v n m : ℕ) (ε : ℝ) : Set Space :=
  {q | q 2 ∈ Ico (1 : ℝ) 7 ∧ ∃ j < n,
    q 0 = (frontStrand (2 * v - 1 / 2 + offset n j) (2 * v + 3 / 2 + offset (n + m) (m + j))
      (q 2 - 1)).1 ∧
    |q 1 - (frontStrand (2 * v - 1 / 2 + offset n j) (2 * v + 3 / 2 + offset (n + m) (m + j))
      (q 2 - 1)).2| ≤ ε}

/-- Strips over the feet of the standing handle `v`, below the height `7`: over the foot `b` they
are given by the pairs `(x, z)` of a place and a height in `Q b`. -/
def strips (v : ℕ) (ε : ℝ) (Q : Bool → Set (ℝ × ℝ)) : Set Space :=
  {q | ∃ (b : Bool) (x : ℝ × ℝ), ∃ z ∈ Ioo (0 : ℝ) (13 / 2), |x.2| ≤ ε ∧ (x.1, z) ∈ Q b ∧
    legPoint v (1 / 2) b x z = q}

/-- The places of the strips over the feet of the handle `v` before the slide. -/
def joinedPlaces (n m : ℕ) (b : Bool) : Set (ℝ × ℝ) :=
  {y | ∃ j < n + m, y.1 = offset (n + m) j ∧ (y.2 ≤ 1 / 2 ∨ b = true ∨ n ≤ j)}

/-- The places of the strips over the feet of the handle `v` after the slide. -/
def crossedPlaces (n m : ℕ) : Set (ℝ × ℝ) :=
  {y | ∃ j < m, y.1 = offset m j +
    TangleB.Curve.smoothStep (y.2 - 1 / 2) * (offset (n + m) (n + j) - offset m j)}

end FurtherNotions.KirbySlideOff

end
