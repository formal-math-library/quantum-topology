/-
The zigzag profile, its open picture, and the picture of a knot with a small zigzag inserted.
-/
import Canon.Lemmas.Kontsevich.Invariance.Picture
import Canon.Lemmas.Kontsevich.Invariance.ZigzagWord

/-!
# The picture of a zigzag

At the birth of two critical points of the height a short piece of a strand of a knot is replaced
by a zigzag.  In the model the strand is the graph of the identity and the zigzag is the graph of
a *profile*: a smooth function that is the identity outside `[-1, 1]`, rises to the value `1` at
a nondegenerate maximum, falls to the value `-1` at a nondegenerate minimum and rises again.

## Main definitions

* `Kontsevich.Invariance.ZigzagProfile`: a profile.
* `ZigzagProfile.branch`: the three branches of the inverse of a profile.
* `ZigzagProfile.picture`: the open zigzag picture, with three edges that live at the heights
  between `-1` and `1`; its terms are the terms of the factor by which a birth multiplies the
  Kontsevich integral.
* `Picture.zigzag`: the picture in which an edge of a picture, straight near a level, is replaced
  near that level by a scaled copy of the zigzag.
* `IsAboveWord`, `IsZigWord`, `IsBelowWord`: the words of chords above, inside and below the
  zigzag.
* `slabIndex`: the ways to cut a word into three parts.
-/

open scoped ContDiff

noncomputable section

namespace Kontsevich

namespace Invariance

/-- A zigzag profile: a smooth function on the line that is the identity outside `[-1, 1]`,
increases up to a nondegenerate maximum at `xP` with value `1`, decreases down to a nondegenerate
minimum at `xQ` with value `-1`, and increases after `xQ`. -/
structure ZigzagProfile where
  /-- The profile. -/
  toFun : ℝ → ℝ
  /-- The place of the maximum. -/
  xP : ℝ
  /-- The place of the minimum. -/
  xQ : ℝ
  /-- The profile is smooth. -/
  smooth : ContDiff ℝ ∞ toFun
  /-- The profile is the identity outside `[-1, 1]`. -/
  eq_self : ∀ x, 1 ≤ |x| → toFun x = x
  /-- The maximum is to the right of `-1`. -/
  neg_one_lt_xP : -1 < xP
  /-- The maximum comes before the minimum. -/
  xP_lt_xQ : xP < xQ
  /-- The minimum is to the left of `1`. -/
  xQ_lt_one : xQ < 1
  /-- The value at the maximum. -/
  apply_xP : toFun xP = 1
  /-- The value at the minimum. -/
  apply_xQ : toFun xQ = -1
  /-- The profile increases before the maximum. -/
  deriv_pos_of_lt : ∀ x, x < xP → 0 < deriv toFun x
  /-- The maximum is a critical point. -/
  deriv_xP : deriv toFun xP = 0
  /-- The profile decreases between the maximum and the minimum. -/
  deriv_neg : ∀ x, xP < x → x < xQ → deriv toFun x < 0
  /-- The minimum is a critical point. -/
  deriv_xQ : deriv toFun xQ = 0
  /-- The profile increases after the minimum. -/
  deriv_pos_of_gt : ∀ x, xQ < x → 0 < deriv toFun x
  /-- The maximum is nondegenerate. -/
  deriv_deriv_xP : deriv (deriv toFun) xP < 0
  /-- The minimum is nondegenerate. -/
  deriv_deriv_xQ : 0 < deriv (deriv toFun) xQ

namespace ZigzagProfile

variable (Z : ZigzagProfile)

/-- The three intervals on which a profile is strictly monotone: before the maximum, between the
maximum and the minimum, after the minimum. -/
def dom (j : Fin 3) : Set ℝ :=
  ![Set.Iio Z.xP, Set.Ioo Z.xP Z.xQ, Set.Ioi Z.xQ] j

/-- The values of a profile on its three intervals of monotonicity: below `1`, between `-1` and
`1`, above `-1`. -/
def heights (j : Fin 3) : Set ℝ :=
  ![Set.Iio (1 : ℝ), Set.Ioo (-1 : ℝ) 1, Set.Ioi (-1 : ℝ)] j

/-- The three branches of the inverse of a profile: `branch j θ` is the point of the `j`-th
interval of monotonicity at which the profile takes the value `θ`, for `θ` in `heights j`. -/
def branch (j : Fin 3) (θ : ℝ) : ℝ :=
  Function.invFunOn Z.toFun (Z.dom j) θ

/-- The open zigzag picture of a profile, ascending if `b` is true: three edges that live at the
heights between `-1` and `1`, the points of the graph of the profile at a given height, in the
order of the line; the outer two have the direction `b` and the middle one the opposite
direction.  In the descending zigzag the graph is read from the top to the bottom. -/
def picture (b : Bool) : Picture where
  c := 3
  up := ![b, !b, b]
  lo := fun _ => -1
  hi := fun _ => 1
  pos := fun j θ => (Z.branch j (if b then θ else -θ) : ℂ)

end ZigzagProfile

/-- The picture with a zigzag of size `ε`: the edge `e₀` of the picture `M`, which near the
height `h₁` is the straight line `t ↦ z₀ + w * (t - h₁)`, is replaced at the heights within `ε`
of `h₁` by the copy of the zigzag of the profile `Z` under the map
`(x, θ) ↦ (z₀ + w * lam * x, h₁ + lam * θ)`, where `lam` is `ε` if the edge `e₀` is ascending
and `-ε` if it is descending.  The new picture has two more edges; the edges `e₀`, `e₀ + 1`,
`e₀ + 2` are the three branches of the zigzag, the first and the last continued by the edge `e₀`
of `M` beyond the zigzag. -/
def Picture.zigzag (M : Picture) (Z : ZigzagProfile) (e₀ : Fin M.c) (h₁ : ℝ) (z₀ w : ℂ)
    (ε : ℝ) : Picture where
  c := M.c + 2
  up := zigUp M.up e₀
  lo := fun k =>
    if (e₀ : ℕ) ≤ k ∧ (k : ℕ) ≤ e₀ + 2 ∧ (k : ℕ) ≠ (if M.up e₀ then (e₀ : ℕ) else e₀ + 2) then
      h₁ - ε
    else M.lo (zigCollapse e₀ k)
  hi := fun k =>
    if (e₀ : ℕ) ≤ k ∧ (k : ℕ) ≤ e₀ + 2 ∧ (k : ℕ) ≠ (if M.up e₀ then (e₀ : ℕ) + 2 else e₀) then
      h₁ + ε
    else M.hi (zigCollapse e₀ k)
  pos := fun k t =>
    if (e₀ : ℕ) ≤ k ∧ (k : ℕ) ≤ e₀ + 2 ∧ |t - h₁| < ε then
      z₀ + w * ((if M.up e₀ then ε else -ε : ℝ) : ℂ) *
        (Z.branch (zigPlace e₀ k) ((t - h₁) / (if M.up e₀ then ε else -ε)) : ℂ)
    else M.pos (zigCollapse e₀ k) t

variable {c : ℕ}

/-- A word of chords above the zigzag: its chords meet the zigzag only in its upper end edge,
the edge `e₀ + 2` if `e₀` is ascending and the edge `e₀` if not. -/
def IsAboveWord (up : Fin c → Bool) (e₀ : Fin c) (u : List (Fin (c + 2) × Fin (c + 2))) : Prop :=
  ∀ q ∈ u, ∀ k, (k = q.1 ∨ k = q.2) → InZig e₀ k → (k : ℕ) = if up e₀ then (e₀ : ℕ) + 2 else e₀

/-- A word of chords of the zigzag: its chords join edges of the zigzag. -/
def IsZigWord (e₀ : Fin c) (z : List (Fin (c + 2) × Fin (c + 2))) : Prop :=
  ∀ q ∈ z, InZig e₀ q.1 ∧ InZig e₀ q.2

/-- A word of chords below the zigzag: its chords meet the zigzag only in its lower end edge,
the edge `e₀` if `e₀` is ascending and the edge `e₀ + 2` if not. -/
def IsBelowWord (up : Fin c → Bool) (e₀ : Fin c) (v : List (Fin (c + 2) × Fin (c + 2))) : Prop :=
  ∀ q ∈ v, ∀ k, (k = q.1 ∨ k = q.2) → InZig e₀ k → (k : ℕ) = if up e₀ then (e₀ : ℕ) else e₀ + 2

/-- The ways to cut a word of `m` chords into three parts: the pairs `(i, k)` with
`i ≤ k ≤ m`, the first part having `i` chords and the second `k - i`. -/
def slabIndex (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter fun ik => ik.1 ≤ ik.2

end Invariance

end Kontsevich

end
