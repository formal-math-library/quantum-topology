/-
The points of a knot on the edges of a picture that presents it.
-/
import Canon.Lemmas.Kontsevich.Invariance.Picture
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# The edges of a picture on the knot

A picture presents a Morse knot through a choice of parameters `s 0 < ⋯ < s c = s 0 + 2π` of its
critical points. With such a choice, the edge `e` of the picture is the arc of the knot between
the parameters `s e` and `s (e + 1)`, and at each height of the edge there is one point of this
arc. The horizontal chords of the knot at a height are the pairs of these points.

## Main definitions

* `Picture.PresentsBy`: the picture presents the knot with the critical parameters `s`.
* `Kontsevich.Invariance.edgeParam`: the parameter in the arc of an edge of the point of a height.
* `Kontsevich.Invariance.edgePoint`: this point, as a point of the circle of parameters.
* `Kontsevich.Invariance.edgeChord`: the chord of the knot that joins the points of two edges at
  a height.
-/

open ChordDiagram

noncomputable section

namespace Kontsevich

namespace Invariance

/-- The picture `M` presents the knot `K` with the critical parameters `s`: these increase, the
last one is the first one a period later, the critical points of the height are the parameters
`s e` up to the period, and the edge `e` is the arc between `s e` and `s (e + 1)`: its direction,
its interval of heights and its positions are those of the arc. -/
structure Picture.PresentsBy (M : Picture) (K : Knot3) (s : Fin (M.c + 1) → ℝ) : Prop where
  /-- The critical parameters increase. -/
  strictMono : StrictMono s
  /-- The last parameter is the first one a period later. -/
  last : s (Fin.last M.c) = s 0 + 2 * Real.pi
  /-- The critical points of the height are the parameters `s e`, up to the period. -/
  crit : ∀ x : ℝ, deriv (K.height 0) x = 0 ↔
    ∃ (e : Fin M.c) (k : ℤ), x = s e.castSucc + k * (2 * Real.pi)
  /-- An edge is ascending when the height is larger at the end of its arc. -/
  up : ∀ e : Fin M.c, M.up e = true ↔ K.height 0 (s e.castSucc) < K.height 0 (s e.succ)
  /-- The lowest height of an edge. -/
  lo : ∀ e : Fin M.c, M.lo e = min (K.height 0 (s e.castSucc)) (K.height 0 (s e.succ))
  /-- The highest height of an edge. -/
  hi : ∀ e : Fin M.c, M.hi e = max (K.height 0 (s e.castSucc)) (K.height 0 (s e.succ))
  /-- The position of an edge at the height of a point of its arc is the complex coordinate of
  the point. -/
  pos : ∀ e : Fin M.c, ∀ x ∈ Set.Ioo (s e.castSucc) (s e.succ),
    M.pos e (K.height 0 x) = integral.planar K 0 x

/-- A picture presents a knot exactly when it presents it with some critical parameters. -/
theorem Picture.presents_iff {M : Picture} {K : Knot3} :
    M.Presents K ↔ ∃ s, M.PresentsBy K s := by
  constructor
  · rintro ⟨s, h1, h2, h3, h4⟩
    exact ⟨s, h1, h2, h3, fun e => (h4 e).1, fun e => (h4 e).2.1, fun e => (h4 e).2.2.1,
      fun e => (h4 e).2.2.2⟩
  · rintro ⟨s, h⟩
    exact ⟨s, h.strictMono, h.last, h.crit, fun e => ⟨h.up e, h.lo e, h.hi e, h.pos e⟩⟩

/-- The parameter, in the arc of the knot between the critical parameters `s e` and `s (e + 1)`,
of the point of height `t` of that arc; a parameter without meaning if there is no such
point. -/
def edgeParam (K : Knot3) {c : ℕ} (s : Fin (c + 1) → ℝ) (e : Fin c) (t : ℝ) : ℝ :=
  Function.invFunOn (K.height 0) (Set.Ioo (s e.castSucc) (s e.succ)) t

/-- The point of height `t` of the arc number `e` of the knot, as a point of the circle of
parameters: the number of the circle and the parameter in `[0, 2π)`. -/
def edgePoint (K : Knot3) {c : ℕ} (s : Fin (c + 1) → ℝ) (e : Fin c) (t : ℝ) : Fin 1 × ℝ :=
  (0, toIcoMod Real.two_pi_pos 0 (edgeParam K s e t))

/-- The horizontal chord of the knot at the height `t` that joins the points of the arcs number
`q.1` and `q.2`, the point with the smaller parameter first. -/
def edgeChord (K : Knot3) {c : ℕ} (s : Fin (c + 1) → ℝ) (q : Fin c × Fin c) (t : ℝ) :
    (Fin 1 × ℝ) × (Fin 1 × ℝ) :=
  if (edgePoint K s q.1 t).2 < (edgePoint K s q.2 t).2 then
    (edgePoint K s q.1 t, edgePoint K s q.2 t)
  else (edgePoint K s q.2 t, edgePoint K s q.1 t)

end Invariance

end Kontsevich

end
