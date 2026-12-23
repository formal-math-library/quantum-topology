/-
Windows of parameters of a component of a link, the window of a birth of a pair of critical
points, and the insertion of a zigzag: the vocabulary of the geometry of a birth on a link.
-/
import Canon.Lemmas.Kontsevich.Link.MorseStep
import Canon.Lemmas.Kontsevich.Invariance.Window

/-!
# Windows of a component of a link and the insertion of a zigzag

At a birth of a pair of critical points of the height on a component of a link, the Kontsevich
integral of the link is multiplied, on that component, by a fixed series.  The proof compares the
link just after the birth with a model, as for knots
(`Canon/Lemmas/Kontsevich/Invariance/Window.lean`): all the links of the comparison coincide
outside a window of parameters of the component `i`.  The vocabulary is that of knots, applied
to the knot `L.component i`, together with what has to be said about the other components: they
stay away from the window, and their critical levels stay away from the levels of the window.

## Main definitions

* `Kontsevich.LinkInvariance.IsWindowBase`: a window of parameters of a component of a link.
* `Kontsevich.LinkInvariance.IsWindowModif`: a link that differs from a given one inside a
  window of one component.
* `Kontsevich.LinkInvariance.IsFoldWindow`: the window of a birth or death in a family of links.
* `Kontsevich.LinkInvariance.IsInsert`: a link with a zigzag inserted at a parameter of a
  component.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Kontsevich

namespace LinkInvariance

variable {k : ℕ}

/-- The component `i` of the link `L₀` has a window of radius `r` around the parameter `s₀`: it
is a window of the knot `L₀.component i`, the points of the parameters within `3 r / 4` of `s₀`
are at distance at least `d` from the other components, and the critical points of the height on
the other components are at levels at distance at least `η` from `c₀`. -/
structure IsWindowBase (L₀ : Link3 k) (i : Fin k) (s₀ r d c₀ η : ℝ) : Prop where
  /-- The window is a window of the knot of the component. -/
  base : Invariance.IsWindowBase (L₀.component i) s₀ r d c₀ η
  /-- The inner part of the window is far from the other components. -/
  sep_other : ∀ s, |s - s₀| ≤ 3 * r / 4 → ∀ j, j ≠ i → ∀ t, d ≤ dist (L₀ i s) (L₀ j t)
  /-- The critical levels of the other components are far from `c₀`. -/
  level_other : ∀ j, j ≠ i → ∀ t, deriv (L₀.height j) t = 0 → η ≤ |L₀.height j t - c₀|

/-- The link `L` is a modification of the link `L₀` inside a window of its component `i`: the
knot `L.component i` is a modification of the knot `L₀.component i` inside the window, and the
other components of the two links are the same. -/
structure IsWindowModif (L₀ L : Link3 k) (i : Fin k) (s₀ r ν₀ ν₁ κ c₀ η : ℝ) : Prop where
  /-- The component is a modification inside the window. -/
  modif : Invariance.IsWindowModif (L₀.component i) (L.component i) s₀ r ν₀ ν₁ κ c₀ η
  /-- The other components are the same. -/
  eq_other : ∀ j, j ≠ i → ∀ s, L j s = L₀ j s

/-- The window of a birth or death of the family `F` of links at the time `e` and the parameter
`s₀` of the component `i`: the window of the birth of the family of knots of that component,
whose inner part stays at distance at least `d` from the other components, the critical levels
of the other components staying at distance at least `η` from the level of the birth. -/
structure IsFoldWindow (F : ℝ → Link3 k) (e : ℝ) (i : Fin k) (s₀ r ρ ν₀ ν₁ d c η : ℝ) : Prop where
  /-- The window is the window of the birth on the knots of the component. -/
  fold : Invariance.IsFoldWindow (fun u => (F u).component i) e s₀ r ρ ν₀ ν₁ d c η
  /-- The inner part of the window is far from the other components. -/
  sep_other : ∀ w, |w - e| ≤ ρ → ∀ s, |s - s₀| ≤ 3 * r / 4 → ∀ j, j ≠ i → ∀ t,
    d ≤ dist (F w i s) (F w j t)
  /-- The critical levels of the other components are far from the level of the birth. -/
  level_other : ∀ w, |w - e| ≤ ρ → ∀ j, j ≠ i → ∀ t, deriv ((F w).height j) t = 0 →
    η ≤ |(F w).height j t - (F e).height i s₀|

/-- The link `L'` is the link `L` with a zigzag of the profile `p` and the size `ε` inserted at
the parameter `s₁` of the component `i`: the knot `L'.component i` is the knot `L.component i`
with the zigzag inserted, and the other components of the two links are the same. -/
def IsInsert (p : ℝ → ℝ) (L : Link3 k) (i : Fin k) (s₁ ε : ℝ) (L' : Link3 k) : Prop :=
  Invariance.IsInsert p (L.component i) s₁ ε (L'.component i) ∧
    ∀ j, j ≠ i → ∀ s, L' j s = L j s

end LinkInvariance

end Kontsevich

end
