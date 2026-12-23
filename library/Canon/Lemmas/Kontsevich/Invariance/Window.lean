/-
Windows of parameters of a knot, the window of a birth of a pair of critical points, and the
insertion of a zigzag: the vocabulary of the geometry of a birth.
-/
import Canon.Lemmas.Kontsevich.Invariance.Defs

/-!
# Windows of a knot and the insertion of a zigzag

At a birth of a pair of critical points of the height the Kontsevich integral of a knot is
multiplied by a fixed series.  The proof compares the knot just after the birth with a model: a
knot that is straight near a point, into which a small zigzag of a fixed profile is inserted.
All the knots of the comparison coincide outside a window of parameters.  This file fixes the
vocabulary.

## Main definitions

* `Kontsevich.Invariance.IsWindowBase`: a window of parameters of a knot, far from the rest of
  the knot and with levels far from the critical levels outside.
* `Kontsevich.Invariance.IsWindowModif`: a knot that differs from a given one inside a window.
* `Kontsevich.Invariance.HasZigzagPattern`: the height has two critical points in the window,
  with the signs of a zigzag around them.
* `Kontsevich.Invariance.IsFoldWindow`: the window of a birth or death in a family of knots.
* `Kontsevich.Invariance.IsInsert`: a knot with a zigzag inserted at a parameter.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Kontsevich

namespace Invariance

/-- The knot `K₀` has a window of radius `r` around the parameter `s₀`: the points of the
parameters within `3 r / 4` of `s₀` are at distance at least `d` from the points of the
parameters outside the window, and the critical points of the height outside the window are at
levels at distance at least `η` from `c₀`. -/
structure IsWindowBase (K₀ : Knot3) (s₀ r d c₀ η : ℝ) : Prop where
  /-- The radius is positive. -/
  r_pos : 0 < r
  /-- The window is shorter than a period. -/
  r_lt : r < 1
  /-- The distance is positive. -/
  d_pos : 0 < d
  /-- The inner part of the window is far from the rest of the knot. -/
  sep : ∀ s, |s - s₀| ≤ 3 * r / 4 → ∀ t, (∀ k : ℤ, r ≤ |t + k * (2 * Real.pi) - s₀|) →
    d ≤ dist (K₀ 0 s) (K₀ 0 t)
  /-- The critical levels outside the window are far from `c₀`. -/
  level : ∀ t, (∀ k : ℤ, r < |t + k * (2 * Real.pi) - s₀|) → deriv (K₀.height 0) t = 0 →
    η ≤ |K₀.height 0 t - c₀|

/-- The knot `K` is a modification of the knot `K₀` inside its window: the two knots coincide
at the parameters at distance at least `3 r / 4` from `s₀`, `K` is a graph over the direction
`(ν₀, ν₁)` of the plane on the window, it stays within `κ` of `K₀`, and on the window its
heights are within `η` of `c₀`. -/
structure IsWindowModif (K₀ K : Knot3) (s₀ r ν₀ ν₁ κ c₀ η : ℝ) : Prop where
  /-- The two knots coincide outside the inner part of the window. -/
  eq_out : ∀ s, (∀ k : ℤ, 3 * r / 4 ≤ |s + k * (2 * Real.pi) - s₀|) → K 0 s = K₀ 0 s
  /-- On the window the knot is a graph over a direction of the plane. -/
  graph : ∀ s, |s - s₀| ≤ r →
    0 < deriv (fun x => K 0 x 0) s * ν₀ + deriv (fun x => K 0 x 1) s * ν₁
  /-- The knot stays near `K₀`. -/
  close : ∀ s, dist (K 0 s) (K₀ 0 s) < κ
  /-- The heights of the window are near `c₀`. -/
  level : ∀ s, |s - s₀| ≤ r → |K.height 0 s - c₀| < η

/-- The height of the knot `K` has the pattern of a zigzag on the window of radius `r` around
`s₀`: its derivative vanishes at `x₁ < x₂`, has the sign of `β` before `x₁` and after `x₂`, and
the opposite sign between them. -/
def HasZigzagPattern (K : Knot3) (s₀ r β x₁ x₂ : ℝ) : Prop :=
  s₀ - r < x₁ ∧ x₁ < x₂ ∧ x₂ < s₀ + r ∧
    deriv (K.height 0) x₁ = 0 ∧ deriv (K.height 0) x₂ = 0 ∧
    (∀ s, s₀ - r ≤ s → s < x₁ → 0 < β * deriv (K.height 0) s) ∧
    (∀ s, x₁ < s → s < x₂ → β * deriv (K.height 0) s < 0) ∧
    (∀ s, x₂ < s → s ≤ s₀ + r → 0 < β * deriv (K.height 0) s)

/-- The window of a birth or death of the family `F` at the time `e` and the parameter `s₀`:
the radius `r` of the window, the radius `ρ` of the times, the direction `(ν₀, ν₁)` of the
plane, the distance `d`, the lower bound `c` and the width `η` of the levels. -/
structure IsFoldWindow (F : ℝ → Knot3) (e s₀ r ρ ν₀ ν₁ d c η : ℝ) : Prop where
  /-- The radius is positive. -/
  r_pos : 0 < r
  /-- The window is shorter than a period. -/
  r_lt : r < 1
  /-- The radius of the times is positive. -/
  ρ_pos : 0 < ρ
  /-- The distance is positive. -/
  d_pos : 0 < d
  /-- The lower bound is positive. -/
  c_pos : 0 < c
  /-- The width of the levels is positive. -/
  η_pos : 0 < η
  /-- The derivative of the height on the collar. -/
  collar : ∀ w, |w - e| ≤ ρ → ∀ s, r / 2 ≤ |s - s₀| → |s - s₀| ≤ r →
    c ≤ iteratedDeriv 3 ((F e).height 0) s₀ * deriv ((F w).height 0) s
  /-- The zigzag on the side of the pair. -/
  pair : ∀ w, |w - e| ≤ ρ → (w - e) * birthSign F e s₀ < 0 →
    ∃ x₁ x₂, HasZigzagPattern (F w) s₀ r (iteratedDeriv 3 ((F e).height 0) s₀) x₁ x₂
  /-- No critical point in the window on the other side. -/
  nopair : ∀ w, |w - e| ≤ ρ → 0 < (w - e) * birthSign F e s₀ → ∀ s, |s - s₀| ≤ r →
    0 < iteratedDeriv 3 ((F e).height 0) s₀ * deriv ((F w).height 0) s
  /-- The critical points of the window tend to `s₀`. -/
  shrink : ∀ δ > 0, ∃ ρ' > 0, ∀ w, |w - e| ≤ ρ' → ∀ s, |s - s₀| ≤ r →
    deriv ((F w).height 0) s = 0 → |s - s₀| < δ
  /-- The knots are graphs over the direction on the window. -/
  graph : ∀ w, |w - e| ≤ ρ → ∀ s, |s - s₀| ≤ r →
    c ≤ deriv (fun x => F w 0 x 0) s * ν₀ + deriv (fun x => F w 0 x 1) s * ν₁
  /-- The inner part of the window is far from the rest of the knot. -/
  sep : ∀ w, |w - e| ≤ ρ → ∀ s, |s - s₀| ≤ 3 * r / 4 → ∀ t,
    (∀ k : ℤ, r ≤ |t + k * (2 * Real.pi) - s₀|) → d ≤ dist (F w 0 s) (F w 0 t)
  /-- The heights of the window are near the level of the birth. -/
  level_in : ∀ w, |w - e| ≤ ρ → ∀ s, |s - s₀| ≤ r →
    |(F w).height 0 s - (F e).height 0 s₀| < η / 2
  /-- The critical levels outside the window are far from the level of the birth. -/
  level_out : ∀ w, |w - e| ≤ ρ → ∀ t, (∀ k : ℤ, r < |t + k * (2 * Real.pi) - s₀|) →
    deriv ((F w).height 0) t = 0 → η ≤ |(F w).height 0 t - (F e).height 0 s₀|

/-- The knot `K'` is the knot `K` with a zigzag of the profile `p` and the size `ε` inserted at
the parameter `s₁`: over a period around `s₁` the two knots have the same projection to the
plane, and the height of `K'` is that of `K` plus `ε V (p x - x)` at `x = (s - s₁) / ε`, where
`V` is the derivative of the height of `K` at `s₁`.  Where `K` is straight this replaces the
height `h (s₁) + ε V x` by `h (s₁) + ε V p (x)`. -/
def IsInsert (p : ℝ → ℝ) (K : Knot3) (s₁ ε : ℝ) (K' : Knot3) : Prop :=
  ∀ s, |s - s₁| ≤ Real.pi → K' 0 s 0 = K 0 s 0 ∧ K' 0 s 1 = K 0 s 1 ∧
    K' 0 s 2 = K 0 s 2 + ε * deriv (K.height 0) s₁ * (p ((s - s₁) / ε) - (s - s₁) / ε)

end Invariance

end Kontsevich

end
