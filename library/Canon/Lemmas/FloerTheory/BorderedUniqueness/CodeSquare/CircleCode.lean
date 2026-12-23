/-
Bordered codes with whole circles and connected complements.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Basic

/-!
# Circle codes

A loop code with small faces need not square to zero: a component with two circles, four bigons
and two marked opposite ones has an arrow in both directions.  What rules this out is that the
circles of the code are whole and that the complement of each family of curves is connected, here
said on the code alone.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsCircleCode`: such codes.
-/

namespace FloerTheory.BorderedUniqueness

open HeegaardFloer BorderedFloer BorderedFloer.CodeGluing

variable {m g : ℕ}

/-- A loop code whose circles are whole and in which each family of curves has connected
complement: a function of the faces that is zero at the base point and jumps across no arc of one
family is zero. -/
structure IsCircleCode (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (low : Fin m → Fin g ⊕ Fin 2) (up : Fin m → Fin (g + 1))
    (P : Finset (Fin m × ZMod 4)) : Prop extends IsLoopCode p₀ edge low P where
  /-- An arc of a β-circle stays on it. -/
  up_edge : ∀ d, ¬IsAlphaEnd p₀ d → up (edge d).1 = up d.1
  /-- Going straight on reaches every crossing of a curve. -/
  exists_straight : ∀ d e, (IsAlphaEnd p₀ d ↔ IsAlphaEnd p₀ e) →
    (IsAlphaEnd p₀ d → alphaLabel p₀ low e = alphaLabel p₀ low d) →
    (¬IsAlphaEnd p₀ d → up e.1 = up d.1) →
    ∃ k : ℕ, ((fun x => ((edge x).1, (edge x).2 + 2))^[k] d).1 = e.1
  /-- The complement of the α-curves is connected. -/
  alpha_complement : ∀ f : Fin m × ZMod 4 → ℤ, (∀ d, f (faceNext edge d) = f d) →
    (∀ d ∈ P, f d = 0) → (∀ d, ¬IsAlphaEnd p₀ d → f (edge d) = f d) → f = 0
  /-- The complement of the β-circles is connected. -/
  beta_complement : ∀ f : Fin m × ZMod 4 → ℤ, (∀ d, f (faceNext edge d) = f d) →
    (∀ d ∈ P, f d = 0) → (∀ d, IsAlphaEnd p₀ d → f (edge d) = f d) → f = 0

end FloerTheory.BorderedUniqueness
