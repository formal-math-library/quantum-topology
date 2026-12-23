/-
Pictures of Morse string links: monotone edges with their positions at each height, string by
string.
-/
import Canon.Lemmas.Kontsevich.Invariance.Picture
import Canon.Kontsevich.StringLink

/-!
# Pictures of Morse string links

The critical points of the height cut every string of a Morse string link into edges on which
the height is strictly monotone.  A *string picture* is a picture
(`Kontsevich.Invariance.Picture`: the edges with their directions, intervals of heights and
positions) together with the string of each edge.  The edges are numbered string after string,
and along each string from its top end to its bottom end, so that the edge after `e` on its
string is the edge `e + 1`.

## Main definitions

* `Kontsevich.Milnor.StringPicture`: a picture with the string of each edge.
* `StringPicture.IsTip`, `StringPicture.next`, `StringPicture.IsFirst`: the edge `e` is followed
  on its string by another edge, across a critical point; that edge; the edge `e` is the first
  edge of its string.
* `StringPicture.dir`: the sign of an edge, `1` if it is ascending and `-1` if it is descending.
* `StringPicture.trunc`: the picture cut off near the ends of its edges.
* `StringPicture.IsMorseLike`: the properties of the picture of a Morse string link.
* `StringPicture.HasFormBound`: the bound of the forms of the pairs of edges by the weights of
  the edges.
* `StringPicture.Presents`: a string picture presents a tangle made of strings.
-/

open scoped ContDiff

open Set

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance

/-- A string picture with `m` strings: a picture, that is, edges with directions, intervals of
heights and positions, and the string `strand e` of each edge `e`.  The record carries no
condition. -/
structure StringPicture (m : ℕ) extends Picture where
  /-- The string of an edge. -/
  strand : Fin c → Fin m

namespace StringPicture

variable {m : ℕ} (M : StringPicture m)

/-- The edge `e` is followed on its string by the edge `e + 1`: the critical point number `e` is
the one between these two edges. -/
def IsTip (e : Fin M.c) : Prop :=
  ∃ h : (e : ℕ) + 1 < M.c, M.strand ⟨(e : ℕ) + 1, h⟩ = M.strand e

/-- The edge with the next number, and `e` itself if `e` is the last edge of the picture. -/
def next (e : Fin M.c) : Fin M.c :=
  if h : (e : ℕ) + 1 < M.c then ⟨(e : ℕ) + 1, h⟩ else e

/-- The edge `e` is the first edge of its string: the edge before it, if any, lies on another
string. -/
def IsFirst (e : Fin M.c) : Prop :=
  ∀ f : Fin M.c, (f : ℕ) + 1 = (e : ℕ) → M.strand f ≠ M.strand e

/-- The sign of an edge: `1` if it is ascending, `-1` if it is descending. -/
def dir (e : Fin M.c) : ℂ := if M.up e then 1 else -1

/-- The level of the critical point number `e`: the upper end of `e` if `e` is ascending (a
maximum), the lower end if it is descending. -/
def tipLevel (e : Fin M.c) : ℝ := M.toPicture.tipLevel e

/-- The height at the distance `u ^ 2` from the critical point number `e`, on the side of its two
edges. -/
def tipHeight (e : Fin M.c) (u : ℝ) : ℝ := M.toPicture.tipHeight e u

/-- The string picture cut off near the ends of its edges: every edge loses the heights at
distance at most `η` from each of its two ends. -/
def trunc (η : ℝ) : StringPicture m :=
  { M with
    lo := fun e => M.lo e + η
    hi := fun e => M.hi e - η }

/-- The properties of the picture of a Morse string link in a box of height `h`, whose `i`-th
string starts and ends over the point `p i` of the plane.  The edges are numbered string after
string and every string has an edge.  Along a string directions alternate and the two edges at
a critical point end on its level, which lies strictly inside the box; the first edge of a
string descends from the top of the box and its last edge descends to the bottom.  Positions are
smooth inside the intervals of heights and distinct edges are at distinct positions on a common
height.  At the critical point number `e` there is a chart `f e`, a smooth curve in the plane
with nonzero velocity at `0`, such that the points of the edges `e` and `next e` at the distance
`u ^ 2` from the critical level are `f e (-u)` and `f e u`, for `0 < u < δ`.  The critical point
`f e 0` is not on any other edge at its level, and different critical points on one level are at
different positions.  At the two ends of a string the position is a smooth function of the
square root of the distance to the face of the box, with the value `p i` at the face. -/
structure IsMorseLike (h : ℝ) (p : Fin m → ℂ) : Prop where
  /-- The edges are numbered string after string. -/
  strand_mono : Monotone M.strand
  /-- Every string has an edge. -/
  strand_surj : Function.Surjective M.strand
  /-- Each edge has heights. -/
  lo_lt_hi : ∀ e, M.lo e < M.hi e
  /-- Directions alternate along a string. -/
  up_next : ∀ e, M.IsTip e → M.up (M.next e) = !M.up e
  /-- The two edges at a maximum have the same upper end. -/
  hi_next : ∀ e, M.IsTip e → M.up e = true → M.hi (M.next e) = M.hi e
  /-- The two edges at a minimum have the same lower end. -/
  lo_next : ∀ e, M.IsTip e → M.up e = false → M.lo (M.next e) = M.lo e
  /-- The critical points lie strictly inside the box. -/
  tipLevel_mem : ∀ e, M.IsTip e → M.tipLevel e ∈ Ioo 0 h
  /-- The first edge of a string descends from the top of the box. -/
  first : ∀ e, M.IsFirst e → M.up e = false ∧ M.hi e = h
  /-- The last edge of a string descends to the bottom of the box. -/
  last : ∀ e, ¬ M.IsTip e → M.up e = false ∧ M.lo e = 0
  /-- Positions are smooth inside the interval of heights. -/
  smooth : ∀ e, ContDiffOn ℝ ∞ (M.pos e) (Ioo (M.lo e) (M.hi e))
  /-- Different edges are at different positions on a common height. -/
  pos_ne : ∀ e f t, e ≠ f → M.Alive e t → M.Alive f t → M.pos e t ≠ M.pos f t
  /-- The charts at the critical points. -/
  tips : ∃ (f : Fin M.c → ℝ → ℂ) (δ : ℝ), 0 < δ ∧
    (∀ e, M.IsTip e → ContDiff ℝ ∞ (f e) ∧ deriv (f e) 0 ≠ 0 ∧ δ ^ 2 < M.hi e - M.lo e ∧
      δ ^ 2 < M.hi (M.next e) - M.lo (M.next e) ∧
      ∀ u ∈ Ioo (0 : ℝ) δ, M.pos e (M.tipHeight e u) = f e (-u) ∧
        M.pos (M.next e) (M.tipHeight e u) = f e u) ∧
    (∀ e g, M.IsTip e → g ≠ e → g ≠ M.next e → M.Alive g (M.tipLevel e) →
      M.pos g (M.tipLevel e) ≠ f e 0) ∧
    ∀ e e', M.IsTip e → M.IsTip e' → e ≠ e' → M.tipLevel e = M.tipLevel e' → f e 0 ≠ f e' 0
  /-- The charts at the two ends of the strings. -/
  ends : ∃ (g₀ g₁ : Fin M.c → ℝ → ℂ) (δ : ℝ), 0 < δ ∧
    (∀ e, M.IsFirst e → ContDiff ℝ ∞ (g₀ e) ∧ g₀ e 0 = p (M.strand e) ∧
      δ ^ 2 < M.hi e - M.lo e ∧ ∀ u ∈ Ioo (0 : ℝ) δ, M.pos e (M.hi e - u ^ 2) = g₀ e u) ∧
    ∀ e, ¬ M.IsTip e → ContDiff ℝ ∞ (g₁ e) ∧ g₁ e 0 = p (M.strand e) ∧
      δ ^ 2 < M.hi e - M.lo e ∧ ∀ u ∈ Ioo (0 : ℝ) δ, M.pos e (M.lo e + u ^ 2) = g₁ e u

open Classical in
/-- The forms of the pairs of edges of the string picture are bounded with the constant `C`: at a
common height of two distinct edges the form of the pair is at most `C` times the sum of the
weights of the two edges, plus `C` over the distance to the level of a critical point whose two
edges are the edges of the pair. -/
def HasFormBound (C : ℝ) : Prop :=
  ∀ (e f : Fin M.c) (t : ℝ), e ≠ f → M.Alive e t → M.Alive f t →
    ‖M.form (e, f) t‖ ≤ C * (M.edgeWeight e t + M.edgeWeight f t)
      + (if M.IsTip e ∧ f = M.next e then C / |t - M.tipLevel e| else 0)
      + (if M.IsTip f ∧ e = M.next f then C / |t - M.tipLevel f| else 0)

/-- The string picture `M` presents the tangle `T` made of `m` strings: the edge `e` is the arc
of the string `strand e` between the parameters `a e < b e`; the arcs of a string follow each
other from the parameter `0` to the parameter `1`, the height has no critical point inside an
arc and has one at the parameter between two arcs.  The edge is ascending exactly if the height
is larger at the end of the arc, its interval of heights is spanned by the heights of the two
ends, and its position at the height of a point of the arc is the complex coordinate of that
point. -/
def Presents (T : TangleB m 0) : Prop :=
  ∃ a b : Fin M.c → ℝ,
    (∀ e, 0 ≤ a e ∧ a e < b e ∧ b e ≤ 1) ∧
    (∀ e, M.IsFirst e → a e = 0) ∧
    (∀ e, ¬ M.IsTip e → b e = 1) ∧
    (∀ e, M.IsTip e → a (M.next e) = b e ∧ deriv (T.arcHeight (M.strand e)) (b e) = 0) ∧
    ∀ e : Fin M.c,
      (∀ x ∈ Ioo (a e) (b e), deriv (T.arcHeight (M.strand e)) x ≠ 0) ∧
      (M.up e = true ↔ T.arcHeight (M.strand e) (a e) < T.arcHeight (M.strand e) (b e)) ∧
      M.lo e = min (T.arcHeight (M.strand e) (a e)) (T.arcHeight (M.strand e) (b e)) ∧
      M.hi e = max (T.arcHeight (M.strand e) (a e)) (T.arcHeight (M.strand e) (b e)) ∧
      ∀ x ∈ Ioo (a e) (b e),
        M.pos e (T.arcHeight (M.strand e) x) = stringLinkIntegral.planar T (M.strand e) x

end StringPicture

end Milnor

end Kontsevich

end
