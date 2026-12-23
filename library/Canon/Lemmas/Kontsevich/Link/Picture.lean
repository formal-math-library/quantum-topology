/-
Pictures of Morse links: the edges of all components, with the cyclic order of each component.
-/
import Canon.Lemmas.Kontsevich.Invariance.Picture
import Mathlib.GroupTheory.Perm.List

/-!
# Pictures of Morse links

The critical points of the height cut every component of a Morse link into edges on which the
height is strictly monotone.  A *link picture* is a picture (`Kontsevich.Invariance.Picture`:
the edges with their directions, intervals of heights and positions) together with the component
of each edge and, for each component, the list of its edges in the cyclic order in which the
component runs through them.  The numbering of the edges is arbitrary.  The Kontsevich integral
of the link is the sum, over the words of pairs of edges, of the iterated integral of the word,
which depends on the underlying picture alone, times the class of a chord diagram on the circles
of the components.

## Main definitions

* `Kontsevich.Link3`: links in `ℝ³` with `k` components.
* `Kontsevich.LinkInvariance.footCoord`, `Kontsevich.LinkInvariance.wordDiagram`: the place of a
  foot of a chord on the circle of its component, and the chord diagram of a word of chords.
* `Kontsevich.LinkInvariance.LinkPicture`: a picture with components and cyclic orders.
* `LinkPicture.rank`, `LinkPicture.succ`, `LinkPicture.pred`: the place of an edge in the list
  of its component, and the next and the previous edge of the component; the critical point
  number `e` is the one between the edges `e` and `succ e`.
* `LinkPicture.term`: the part of degree `m` of the Kontsevich integral of a link picture.
* `LinkPicture.tipLevel`, `LinkPicture.topTip`, `LinkPicture.botTip`, `LinkPicture.trunc`,
  `LinkPicture.clipBelow`, `LinkPicture.clipAbove`: critical levels and cut-off pictures.
* `LinkPicture.IsMorseLike`: the properties of the picture of a Morse link.
* `LinkPicture.IsAssembly`, `LinkPicture.Presents`: a link picture is made of pictures of
  knots, one for each component; a link picture presents a link.
-/

open scoped ContDiff Manifold

open ChordDiagram MeasureTheory

noncomputable section

namespace Kontsevich

/-- Links in `ℝ³` with `k` components. -/
abbrev Link3 (k : ℕ) := Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k

namespace LinkInvariance

open Invariance

variable {c m k : ℕ}

/-- The coordinate, on the circle of its component, of the foot on the edge `e` of the `j`-th of
`m` chords, the chord `0` being the highest: the edge of rank `r` occupies the interval
`[r, r + 1)`, and on an ascending edge the higher chords come later, on a descending edge they
come first. -/
def footCoord (up : Fin c → Bool) (rank : Fin c → ℕ) (m j : ℕ) (e : Fin c) : ℝ :=
  (rank e : ℝ) + if up e then ((m : ℝ) - j) / (m + 1) else ((j : ℝ) + 1) / (m + 1)

/-- The chord diagram, on `k` circles, of a word of chords between the edges of a link: the
`j`-th chord, counted from the top, joins the edges `(w j).1` and `(w j).2`; the edge `e` lies
on the circle `comp e`, at the place `rank e`. -/
def wordDiagram (up : Fin c → Bool) (comp : Fin c → Fin k) (rank : Fin c → ℕ)
    (w : Fin m → Fin c × Fin c) : OnCircles k :=
  ofEndpoints fun j b =>
    (comp (bif b then (w j).2 else (w j).1),
      footCoord up rank m j (bif b then (w j).2 else (w j).1))

/-- A link picture with `k` components: a picture, the component `comp e` of each edge `e`, and
for each component `i` the list `order i` of its edges, in the cyclic order in which the oriented
component runs through them.  The record carries no condition. -/
structure LinkPicture (k : ℕ) extends Picture where
  /-- The component of an edge. -/
  comp : Fin c → Fin k
  /-- The edges of a component, in the cyclic order of the component. -/
  order : Fin k → List (Fin c)

namespace LinkPicture

variable (M : LinkPicture k)

/-- The place of an edge in the list of the edges of its component. -/
def rank (e : Fin M.c) : ℕ := (M.order (M.comp e)).idxOf e

/-- The edge after `e` in the cyclic order of its component. -/
def succ (e : Fin M.c) : Fin M.c := (M.order (M.comp e)).formPerm e

/-- The edge before `e` in the cyclic order of its component. -/
def pred (e : Fin M.c) : Fin M.c := (M.order (M.comp e)).formPerm.symm e

/-- The part of degree `m` of the Kontsevich integral of a link picture: the sum over the words
`w` of `m` pairs `e < f` of edges of the sign of `w` times its iterated integral times the class
of its chord diagram on the circles of the components, divided by `(2πi) ^ m`. -/
def term (m : ℕ) : ReducedSpace ℂ k :=
  ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m •
    ∑ w : Fin m → Fin M.c × Fin M.c,
      if ∀ j, (w j).1 < (w j).2 then
        (((wordSign M.up w : ℤ) : ℂ) * M.wordIntegral w) •
          ReducedSpace.of ℂ (wordDiagram M.up M.comp M.rank w)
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

/-- The link picture cut off near its critical points: every edge loses the heights at distance
at most `η p` from the level of the critical point number `p`, at each of its two ends. -/
def trunc (η : Fin M.c → ℝ) : LinkPicture k :=
  { M with
    lo := fun e => M.lo e + η (M.botTip e)
    hi := fun e => M.hi e - η (M.topTip e) }

/-- The part of the link picture above the height `a`. -/
def clipBelow (a : ℝ) : LinkPicture k := { M with lo := fun e => max (M.lo e) a }

/-- The part of the link picture below the height `a`. -/
def clipAbove (a : ℝ) : LinkPicture k := { M with hi := fun e => min (M.hi e) a }

/-- The properties of the picture of a Morse link.  Every edge lies in the list of its
component and in no other, and no list repeats an edge.  Directions alternate along a
component, the two edges at a critical point end on its level, positions are smooth inside the
intervals of heights and distinct edges are at distinct positions on a common height.  At the
critical point number `e` there is a chart `f e`, a smooth curve in the plane with nonzero
velocity at `0`, such that the points of the edges `e` and `succ e` at the distance `u ^ 2` from
the critical level are `f e (-u)` and `f e u`, for `0 < u < δ`.  The critical point `f e 0` is
not on any other edge at its level, and different critical points on one level are at different
positions. -/
structure IsMorseLike : Prop where
  /-- No list of edges repeats an edge. -/
  nodup_order : ∀ i, (M.order i).Nodup
  /-- The list of a component consists of the edges of the component. -/
  mem_order : ∀ e i, e ∈ M.order i ↔ M.comp e = i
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

/-- The link picture `M` is made of the pictures `P i`, one for each component: the numbering
`φ` sends the edge `e` of `P i` to an edge of `M` on the component `i` with the same direction,
interval of heights and positions, and the edges of the component `i` of `M` are the edges of
`P i` in their order. -/
structure IsAssembly (P : Fin k → Picture) (φ : (Σ i, Fin (P i).c) ≃ Fin M.c) : Prop where
  /-- The edges of `P i` lie on the component `i`. -/
  comp : ∀ x, M.comp (φ x) = x.1
  /-- The edges of the component `i` are the edges of `P i`, in their order. -/
  order : ∀ i, M.order i = (List.finRange (P i).c).map fun e => φ ⟨i, e⟩
  /-- Directions are those of the pictures of the components. -/
  up : ∀ x, M.up (φ x) = (P x.1).up x.2
  /-- Lower ends are those of the pictures of the components. -/
  lo : ∀ x, M.lo (φ x) = (P x.1).lo x.2
  /-- Upper ends are those of the pictures of the components. -/
  hi : ∀ x, M.hi (φ x) = (P x.1).hi x.2
  /-- Positions are those of the pictures of the components. -/
  pos : ∀ x, M.pos (φ x) = (P x.1).pos x.2

/-- The link picture `M` presents the link `L`: it is made of pictures of knots that present
the components of `L`, under some numbering of its edges. -/
def Presents (L : Link3 k) : Prop :=
  ∃ (P : Fin k → Picture) (φ : (Σ i, Fin (P i).c) ≃ Fin M.c),
    M.IsAssembly P φ ∧ ∀ i, (P i).Presents (L.component i)

end LinkPicture

end LinkInvariance

end Kontsevich

end
