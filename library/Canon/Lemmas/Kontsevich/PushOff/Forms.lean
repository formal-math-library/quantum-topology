/-
The forms of the chords from a string picture to its push-off along a horizontal framing.
-/
import Canon.Lemmas.Kontsevich.Milnor.BridgeForms
import Canon.Lemmas.Kontsevich.PushOff.Defs

/-!
# The forms of the chords to the push-off

Let the string picture `M` present a framed string link with a horizontal framing. The push-off of
the string link has the same heights, so its points are given by the edges of `M` too. This file
defines the form of a chord from the point of an edge to the point of the push-off on another or
the same edge, as a function of the height.

## Main definitions

* `Kontsevich.PushOff.edgeFrame`: the framing vector at the point of an edge.
* `Kontsevich.PushOff.pushForm`: the form of a chord to the push-off.
-/

noncomputable section

namespace Kontsevich.PushOff

open Milnor

variable {m : ℕ}

/-- The complex coordinate of the framing vector at the point of height `t` of the edge `e`. -/
def edgeFrame (F : FramedTangleB m 0) (M : StringPicture m) (a b : Fin M.c → ℝ) (e : Fin M.c)
    (t : ℝ) : ℂ :=
  planar F.arcFrame (M.strand e) (edgeParam M F.toTangleB a b e t)

/-- The coefficient of `dt` in `(dz - dz') / (z - z')` for the point `z` of the edge `q.1` and the
point `z'` of the push-off by `ε` on the edge `q.2`, both at the height `t`, if the framing is
horizontal. -/
def pushForm (F : FramedTangleB m 0) (M : StringPicture m) (a b : Fin M.c → ℝ) (ε : ℝ)
    (q : Fin M.c × Fin M.c) (t : ℝ) : ℂ :=
  (deriv (M.pos q.1) t - deriv (M.pos q.2) t - ε * deriv (edgeFrame F M a b q.2) t) /
    (M.pos q.1 t - M.pos q.2 t - ε * edgeFrame F M a b q.2 t)

end Kontsevich.PushOff

end
