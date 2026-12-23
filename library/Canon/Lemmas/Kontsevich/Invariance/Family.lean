/-
Families of pictures of Morse knots.
-/
import Canon.Lemmas.Kontsevich.Invariance.Picture

/-!
# Families of pictures

A family of Morse knots with a constant number of critical points is cut into edges that move
smoothly.  A `PictureFamily` records, for every time `u`, the picture of the knot at that time,
with a number of edges and directions that do not depend on the time.

## Main definitions

* `Kontsevich.Invariance.PictureFamily`: edges whose intervals of heights and positions depend
  on a time.
* `PictureFamily.pic`: the picture at a time; `Picture.const`: the constant family.
* `PictureFamily.IsMorseLikeOn`: the properties of the family of pictures of a smooth family of
  Morse knots over a set of times, with charts at the critical points that are jointly smooth.
* `PictureFamily.IsStrictAt`: the critical points lie on pairwise different levels at a time.
* `PictureFamily.PresentsOn`: the family presents a family of knots over a set of times.
-/

open scoped ContDiff

noncomputable section

namespace Kontsevich

namespace Invariance

/-- A family of pictures with `c` edges and fixed directions: the edge `e` lives at the time `u`
at the heights strictly between `lo e u` and `hi e u`, and `pos e u t` is the position of its
point of height `t` at the time `u`.  The record carries no condition. -/
structure PictureFamily where
  /-- The number of edges. -/
  c : ℕ
  /-- Whether the edge is ascending. -/
  up : Fin c → Bool
  /-- The lower end of the interval of heights of the edge at a time. -/
  lo : Fin c → ℝ → ℝ
  /-- The upper end of the interval of heights of the edge at a time. -/
  hi : Fin c → ℝ → ℝ
  /-- The position of the point of the edge at a time and a height. -/
  pos : Fin c → ℝ → ℝ → ℂ

/-- The constant family of a picture. -/
def Picture.const (M : Picture) : PictureFamily :=
  { c := M.c
    up := M.up
    lo := fun e _ => M.lo e
    hi := fun e _ => M.hi e
    pos := fun e _ => M.pos e }

namespace PictureFamily

variable (F : PictureFamily)

/-- The picture at the time `u`. -/
def pic (u : ℝ) : Picture :=
  { c := F.c
    up := F.up
    lo := fun e => F.lo e u
    hi := fun e => F.hi e u
    pos := fun e => F.pos e u }

/-- The properties of the family of pictures of a smooth family of Morse knots over the set `Λ`
of times: at each time of `Λ` directions alternate, the two edges at a critical point end on its
level and distinct edges are at distinct positions on a common height; the ends of the intervals
of heights are smooth in the time and the positions are jointly smooth in the time and the
height inside the intervals; and there are charts `f e u`, jointly smooth in the time `u` and
their variable, with nonzero velocity at `0`, such that at each time `u` of `Λ` the points of
the edges `e` and `succ e` at the distance `v ^ 2` from the level of the critical point number
`e` are `f e u (-v)` and `f e u v`, for `0 < v < δ`; a critical point is on no other edge at its
level, and different critical points on one level are at different positions. -/
structure IsMorseLikeOn (Λ : Set ℝ) : Prop where
  /-- Each edge has heights. -/
  lo_lt_hi : ∀ u ∈ Λ, ∀ e, F.lo e u < F.hi e u
  /-- Directions alternate. -/
  up_succ : ∀ e, F.up (finRotate F.c e) = !F.up e
  /-- The two edges at a maximum have the same upper end. -/
  hi_succ : ∀ u ∈ Λ, ∀ e, F.up e = true → F.hi (finRotate F.c e) u = F.hi e u
  /-- The two edges at a minimum have the same lower end. -/
  lo_succ : ∀ u ∈ Λ, ∀ e, F.up e = false → F.lo (finRotate F.c e) u = F.lo e u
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
          F.pos (finRotate F.c e) u ((F.pic u).tipHeight e v) = f e u v) ∧
    (∀ u ∈ Λ, ∀ e g, g ≠ e → g ≠ finRotate F.c e → (F.pic u).Alive g ((F.pic u).tipLevel e) →
      F.pos g u ((F.pic u).tipLevel e) ≠ f e u 0) ∧
    ∀ u ∈ Λ, ∀ e e', e ≠ e' → (F.pic u).tipLevel e = (F.pic u).tipLevel e' → f e u 0 ≠ f e' u 0

/-- At the time `u` the critical points of the picture lie on pairwise different levels. -/
def IsStrictAt (u : ℝ) : Prop :=
  Function.Injective (F.pic u).tipLevel

/-- The family of pictures presents the family `G` of knots at the times of `Λ`. -/
def PresentsOn (G : ℝ → Knot3) (Λ : Set ℝ) : Prop :=
  ∀ u ∈ Λ, (F.pic u).Presents (G u)

end PictureFamily

end Invariance

end Kontsevich

end
