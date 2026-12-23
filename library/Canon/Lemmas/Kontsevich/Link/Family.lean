/-
Families of pictures of Morse links.
-/
import Canon.Lemmas.Kontsevich.Link.Picture
import Canon.Lemmas.Kontsevich.Invariance.Family

/-!
# Families of link pictures

A family of Morse links whose components keep their numbers of critical points is cut into
edges that move smoothly.  A `LinkPictureFamily` is a family of pictures
(`Kontsevich.Invariance.PictureFamily`) together with the component of each edge and the cyclic
order of the edges of each component, neither of which depends on the time.

## Main definitions

* `Kontsevich.LinkInvariance.LinkPictureFamily`: a family of pictures with components and cyclic
  orders.
* `LinkPictureFamily.pic`: the link picture at a time; `LinkPicture.const`: the constant family.
* `LinkPictureFamily.rank`, `LinkPictureFamily.succ`, `LinkPictureFamily.pred`: the place of an
  edge in its component, the next and the previous edge.
* `LinkPictureFamily.IsMorseLikeOn`: the properties of the family of link pictures of a smooth
  family of Morse links over a set of times.
* `LinkPictureFamily.IsStrictAt`: the critical points lie on pairwise different levels at a time.
* `LinkPictureFamily.PresentsOn`: the family presents a family of links over a set of times.
-/

open scoped ContDiff

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance

variable {k : ℕ}

/-- A family of link pictures with `k` components: a family of pictures, the component `comp e`
of each edge `e`, and for each component `i` the list `order i` of its edges in the cyclic order
of the component; components and orders are the same at all times.  The record carries no
condition. -/
structure LinkPictureFamily (k : ℕ) extends PictureFamily where
  /-- The component of an edge. -/
  comp : Fin c → Fin k
  /-- The edges of a component, in the cyclic order of the component. -/
  order : Fin k → List (Fin c)

/-- The constant family of a link picture. -/
def LinkPicture.const (M : LinkPicture k) : LinkPictureFamily k :=
  { M.toPicture.const with comp := M.comp, order := M.order }

namespace LinkPictureFamily

variable (F : LinkPictureFamily k)

/-- The link picture at the time `u`. -/
def pic (u : ℝ) : LinkPicture k :=
  { F.toPictureFamily.pic u with comp := F.comp, order := F.order }

/-- The place of an edge in the list of the edges of its component. -/
def rank (e : Fin F.c) : ℕ := (F.order (F.comp e)).idxOf e

/-- The edge after `e` in the cyclic order of its component. -/
def succ (e : Fin F.c) : Fin F.c := (F.order (F.comp e)).formPerm e

/-- The edge before `e` in the cyclic order of its component. -/
def pred (e : Fin F.c) : Fin F.c := (F.order (F.comp e)).formPerm.symm e

/-- The properties of the family of link pictures of a smooth family of Morse links over the
set `Λ` of times.  Every edge lies in the list of its component and in no other, and no list
repeats an edge.  At each time of `Λ` directions alternate along a component, the two edges at
a critical point end on its level and distinct edges are at distinct positions on a common
height; the ends of the intervals of heights are smooth in the time and the positions are
jointly smooth in the time and the height inside the intervals; and there are charts `f e u`,
jointly smooth in the time `u` and their variable, with nonzero velocity at `0`, such that at
each time `u` of `Λ` the points of the edges `e` and `succ e` at the distance `v ^ 2` from the
level of the critical point number `e` are `f e u (-v)` and `f e u v`, for `0 < v < δ`; a
critical point is on no other edge at its level, and different critical points on one level
are at different positions. -/
structure IsMorseLikeOn (Λ : Set ℝ) : Prop where
  /-- No list of edges repeats an edge. -/
  nodup_order : ∀ i, (F.order i).Nodup
  /-- The list of a component consists of the edges of the component. -/
  mem_order : ∀ e i, e ∈ F.order i ↔ F.comp e = i
  /-- Each edge has heights. -/
  lo_lt_hi : ∀ u ∈ Λ, ∀ e, F.lo e u < F.hi e u
  /-- Directions alternate. -/
  up_succ : ∀ e, F.up (F.succ e) = !F.up e
  /-- The two edges at a maximum have the same upper end. -/
  hi_succ : ∀ u ∈ Λ, ∀ e, F.up e = true → F.hi (F.succ e) u = F.hi e u
  /-- The two edges at a minimum have the same lower end. -/
  lo_succ : ∀ u ∈ Λ, ∀ e, F.up e = false → F.lo (F.succ e) u = F.lo e u
  /-- The lower ends move smoothly. -/
  smooth_lo : ∀ e, ContDiffOn ℝ ∞ (F.lo e) Λ
  /-- The upper ends move smoothly. -/
  smooth_hi : ∀ e, ContDiffOn ℝ ∞ (F.hi e) Λ
  /-- Positions are jointly smooth inside the intervals of heights. -/
  smooth : ∀ e, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F.pos e p.1 p.2)
    {p | p.1 ∈ Λ ∧ F.lo e p.1 < p.2 ∧ p.2 < F.hi e p.1}
  /-- Different edges are at different positions on a common height. -/
  pos_ne : ∀ u ∈ Λ, ∀ e f t, e ≠ f → (F.pic u).Alive e t → (F.pic u).Alive f t →
    F.pos e u t ≠ F.pos f u t
  /-- The charts at the critical points. -/
  tips : ∃ (f : Fin F.c → ℝ → ℝ → ℂ) (δ : ℝ), 0 < δ ∧
    (∀ e, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f e p.1 p.2) (Λ ×ˢ Set.univ) ∧
      ∀ u ∈ Λ, deriv (f e u) 0 ≠ 0 ∧ δ ^ 2 < F.hi e u - F.lo e u ∧
        ∀ v ∈ Set.Ioo (0 : ℝ) δ, F.pos e u ((F.pic u).tipHeight e v) = f e u (-v) ∧
          F.pos (F.succ e) u ((F.pic u).tipHeight e v) = f e u v) ∧
    (∀ u ∈ Λ, ∀ e g, g ≠ e → g ≠ F.succ e → (F.pic u).Alive g ((F.pic u).tipLevel e) →
      F.pos g u ((F.pic u).tipLevel e) ≠ f e u 0) ∧
    ∀ u ∈ Λ, ∀ e e', e ≠ e' → (F.pic u).tipLevel e = (F.pic u).tipLevel e' → f e u 0 ≠ f e' u 0

/-- At the time `u` the critical points of the link picture lie on pairwise different levels. -/
def IsStrictAt (u : ℝ) : Prop :=
  Function.Injective (F.pic u).tipLevel

/-- The family of link pictures presents the family `G` of links at the times of `Λ`. -/
def PresentsOn (G : ℝ → Link3 k) (Λ : Set ℝ) : Prop :=
  ∀ u ∈ Λ, (F.pic u).Presents (G u)

end LinkPictureFamily

end LinkInvariance

end Kontsevich

end
