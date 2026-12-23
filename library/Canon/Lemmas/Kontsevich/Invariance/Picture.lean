/-
Pictures of Morse knots: monotone edges with their positions at each height, and the Kontsevich
integral as a sum over words of chords.
-/
import Canon.Lemmas.Kontsevich.Invariance.Defs
import Canon.Lemmas.Kontsevich.Invariance.WordDefs
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Pictures of Morse knots

The critical points of the height cut a Morse knot into edges on which the height is strictly
monotone.  A point of an edge is determined by its height, so an edge is a function from an
interval of heights to the complex plane.  A *picture* records these functions, the intervals and
the directions of the edges, and nothing else; the Kontsevich integral of the knot is then a sum,
over the words of pairs of edges, of an integral over decreasing sequences of heights times the
class of a chord diagram that depends on the word and on the directions alone
(`wordDiagram` and `wordSign` of `Canon.Lemmas.Kontsevich.Invariance.WordDefs`).

A picture is a bare record.  The pictures of Morse knots satisfy `Picture.IsMorseLike`; cutting
off a neighbourhood of each critical point (`Picture.trunc`) gives pictures all of whose
integrals are integrals of bounded functions.

## Main definitions

* `Kontsevich.Invariance.Picture`: edges with directions, intervals of heights and positions.
* `Picture.succ`, `Picture.pred`: the next and the previous edge in the cyclic order of the knot;
  the critical point number `e` is the one between the edges `e` and `succ e`.
* `Picture.Alive`, `Picture.form`: the heights of an edge, and the coefficient of `dt` in
  `d log (ζ_e - ζ_f)`.
* `Picture.wordIntegrand`, `Picture.wordIntegral`: the iterated integral of a word of pairs of
  edges.
* `Picture.term`: the part of degree `m` of the Kontsevich integral of a picture.
* `Picture.tipLevel`, `Picture.topTip`, `Picture.botTip`, `Picture.trunc`, `Picture.clipBelow`,
  `Picture.clipAbove`: critical levels and cut-off pictures.
* `Picture.edgeWeight`: the weight that bounds the slope of an edge.
* `Picture.IsMorseLike`: the properties of the picture of a Morse knot.
* `Picture.Presents`: a picture presents a knot.
-/

open scoped ContDiff

open ChordDiagram MeasureTheory

noncomputable section

namespace Kontsevich

namespace Invariance

/-- A picture: `c` edges, numbered in the cyclic order in which an oriented knot runs through
them; the edge `e` is ascending if `up e` is true and descending otherwise, it lives at the
heights strictly between `lo e` and `hi e`, and `pos e t` is the position, a complex number, of
its point of height `t`.  The record carries no condition. -/
structure Picture where
  /-- The number of edges. -/
  c : ℕ
  /-- Whether the edge is ascending. -/
  up : Fin c → Bool
  /-- The lower end of the interval of heights of the edge. -/
  lo : Fin c → ℝ
  /-- The upper end of the interval of heights of the edge. -/
  hi : Fin c → ℝ
  /-- The position of the point of the edge at a given height. -/
  pos : Fin c → ℝ → ℂ

namespace Picture

variable (M : Picture)

/-- The edge after `e` in the cyclic order. -/
def succ (e : Fin M.c) : Fin M.c := finRotate M.c e

/-- The edge before `e` in the cyclic order. -/
def pred (e : Fin M.c) : Fin M.c := (finRotate M.c).symm e

/-- The height `t` is one of the heights of the edge `e`. -/
def Alive (e : Fin M.c) (t : ℝ) : Prop := M.lo e < t ∧ t < M.hi e

/-- The coefficient of `dt` in `d log (ζ_e - ζ_f)` for the pair `q = (e, f)` of edges at the
height `t`. -/
def form (q : Fin M.c × Fin M.c) (t : ℝ) : ℂ :=
  (deriv (M.pos q.1) t - deriv (M.pos q.2) t) / (M.pos q.1 t - M.pos q.2 t)

open Classical in
/-- The integrand of a word of pairs of edges at the heights `τ`: the product of the forms of
the pairs, and zero unless each height is a height of both edges of its pair. -/
def wordIntegrand {m : ℕ} (w : Fin m → Fin M.c × Fin M.c) (τ : Fin m → ℝ) : ℂ :=
  ∏ j, if M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j) then M.form (w j) (τ j) else 0

/-- The iterated integral of a word of pairs of edges: the integral of its integrand over the
strictly decreasing sequences of heights. -/
def wordIntegral {m : ℕ} (w : Fin m → Fin M.c × Fin M.c) : ℂ :=
  ∫ τ in {τ : Fin m → ℝ | StrictAnti τ}, M.wordIntegrand w τ

/-- The part of degree `m` of the Kontsevich integral of a picture: the sum over the words `w`
of `m` pairs `e < f` of edges of the sign of `w` times its iterated integral times the class of
its chord diagram, divided by `(2πi) ^ m`. -/
def term (m : ℕ) : ReducedSpace ℂ 1 :=
  ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m •
    ∑ w : Fin m → Fin M.c × Fin M.c,
      if ∀ j, (w j).1 < (w j).2 then
        (((wordSign M.up w : ℤ) : ℂ) * M.wordIntegral w) • ReducedSpace.of ℂ (wordDiagram M.up w)
      else 0

/-- The level of the critical point number `e`, the one between the edges `e` and `succ e`: the
upper end of `e` if `e` is ascending (a maximum), the lower end if it is descending. -/
def tipLevel (e : Fin M.c) : ℝ := if M.up e then M.hi e else M.lo e

/-- The height at the distance `u ^ 2` from the critical point number `e`, on the side of its two
edges: below a maximum, above a minimum. -/
def tipHeight (e : Fin M.c) (u : ℝ) : ℝ := if M.up e then M.hi e - u ^ 2 else M.lo e + u ^ 2

/-- The number of the critical point at the upper end of the edge `e`. -/
def topTip (e : Fin M.c) : Fin M.c := if M.up e then e else M.pred e

/-- The number of the critical point at the lower end of the edge `e`. -/
def botTip (e : Fin M.c) : Fin M.c := if M.up e then M.pred e else e

/-- The picture cut off near its critical points: every edge loses the heights at distance at
most `η p` from the level of the critical point number `p`, at each of its two ends. -/
def trunc (η : Fin M.c → ℝ) : Picture :=
  { M with
    lo := fun e => M.lo e + η (M.botTip e)
    hi := fun e => M.hi e - η (M.topTip e) }

/-- The part of the picture above the height `a`. -/
def clipBelow (a : ℝ) : Picture := { M with lo := fun e => max (M.lo e) a }

/-- The part of the picture below the height `a`. -/
def clipAbove (a : ℝ) : Picture := { M with hi := fun e => min (M.hi e) a }

/-- The weight of an edge at a height: the sum of the inverse square roots of the distances of
the height to the two ends of the interval of heights of the edge.  It bounds the slope of the
edge of a Morse knot. -/
def edgeWeight (e : Fin M.c) (t : ℝ) : ℝ :=
  (Real.sqrt (t - M.lo e))⁻¹ + (Real.sqrt (M.hi e - t))⁻¹

/-- The properties of the picture of a Morse knot.  Directions alternate, the two edges at a
critical point end on its level, positions are smooth inside the intervals of heights and
distinct edges are at distinct positions on a common height.  At the critical point number `e`
there is a chart `f e`, a smooth curve in the plane with nonzero velocity at `0`, such that the
points of the edges `e` and `succ e` at the distance `u ^ 2` from the critical level are
`f e (-u)` and `f e u`, for `0 < u < δ`.  The critical point `f e 0` is not on any other edge at
its level, and different critical points on one level are at different positions. -/
structure IsMorseLike : Prop where
  /-- Each edge has heights. -/
  lo_lt_hi : ∀ e, M.lo e < M.hi e
  /-- Directions alternate. -/
  up_succ : ∀ e, M.up (M.succ e) = !M.up e
  /-- The two edges at a maximum have the same upper end. -/
  hi_succ : ∀ e, M.up e = true → M.hi (M.succ e) = M.hi e
  /-- The two edges at a minimum have the same lower end. -/
  lo_succ : ∀ e, M.up e = false → M.lo (M.succ e) = M.lo e
  /-- Positions are smooth inside the interval of heights. -/
  smooth : ∀ e, ContDiffOn ℝ ∞ (M.pos e) (Set.Ioo (M.lo e) (M.hi e))
  /-- Different edges are at different positions on a common height. -/
  pos_ne : ∀ e f t, e ≠ f → M.Alive e t → M.Alive f t → M.pos e t ≠ M.pos f t
  /-- The charts at the critical points. -/
  tips : ∃ (f : Fin M.c → ℝ → ℂ) (δ : ℝ), 0 < δ ∧
    (∀ e, ContDiff ℝ ∞ (f e) ∧ deriv (f e) 0 ≠ 0 ∧ δ ^ 2 < M.hi e - M.lo e ∧
      ∀ u ∈ Set.Ioo (0 : ℝ) δ, M.pos e (M.tipHeight e u) = f e (-u) ∧
        M.pos (M.succ e) (M.tipHeight e u) = f e u) ∧
    (∀ e g, g ≠ e → g ≠ M.succ e → M.Alive g (M.tipLevel e) → M.pos g (M.tipLevel e) ≠ f e 0) ∧
    ∀ e e', e ≠ e' → M.tipLevel e = M.tipLevel e' → f e 0 ≠ f e' 0

/-- The picture `M` presents the knot `K`: there are parameters `s 0 < s 1 < ⋯ < s c = s 0 + 2π`
such that the critical points of the height of `K` are the `s e` up to the period, and for each
`e` the edge `e` of `M` is the arc of `K` between `s e` and `s (e + 1)`: it is ascending exactly
if the height is larger at the end of the arc, its interval of heights is spanned by the heights
of the two ends, and its position at the height of a point of the arc is the complex coordinate
of that point. -/
def Presents (K : Knot3) : Prop :=
  ∃ s : Fin (M.c + 1) → ℝ, StrictMono s ∧ s (Fin.last M.c) = s 0 + 2 * Real.pi ∧
    (∀ x : ℝ, deriv (K.height 0) x = 0 ↔
      ∃ (e : Fin M.c) (k : ℤ), x = s e.castSucc + k * (2 * Real.pi)) ∧
    ∀ e : Fin M.c,
      (M.up e = true ↔ K.height 0 (s e.castSucc) < K.height 0 (s e.succ)) ∧
      M.lo e = min (K.height 0 (s e.castSucc)) (K.height 0 (s e.succ)) ∧
      M.hi e = max (K.height 0 (s e.castSucc)) (K.height 0 (s e.succ)) ∧
      ∀ x ∈ Set.Ioo (s e.castSucc) (s e.succ), M.pos e (K.height 0 x) = integral.planar K 0 x

end Picture

end Invariance

end Kontsevich

end
