/-
Ends of spaces of classes of maps that are numbered by a real number.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Slices

/-!
# Numbered ends

The classes of maps near a configuration are numbered by a real number that grows towards it.  For
each large number there is one class, and along an arc the number changes with a velocity that is not
zero.  So the classes are an end of the space, and the sign of the velocity is its direction.

## Main definitions

* `KnotContact.IsNumberedEnd S A κ N G u σ`: the classes of the maps in `A` near the configuration
  `N` are those of the maps `u R`.
-/

open Set Filter Topology UpperHalfPlane

noncomputable section

namespace KnotContact

/-- The classes of the maps in `A` near the configuration `N` are those of the maps `u R`.  A map `v`
within `ε` of the configuration has the number `R` if `G ε v R` holds. -/
structure IsNumberedEnd (S : Subgroup ℝˣ) (A : Set HalfMap) (κ : HalfMap → (ℍ → Phase) → ℤ)
    (N : ℝ → Set (MapModuli S A)) (G : ℝ → HalfMap → ℝ → Prop) (u : ℝ → HalfMap) (σ : ℤ) : Prop where
  /-- The direction is a sign. -/
  eq_one_or : σ = 1 ∨ σ = -1
  /-- The map `u R` has the number `R`. -/
  eventually_number : ∀ ε > 0, ∀ᶠ R in atTop, u R ∈ A ∧ G ε (u R) R
  /-- All maps with the number `R` are in its class. -/
  isMoved : ∀ᶠ ε in 𝓝[>] 0, ∀ v ∈ A, ∀ R, G ε v R → HalfMap.IsMoved S (u R) v
  /-- Maps near the configuration have large numbers. -/
  exists_number : ∀ ε > 0, ∃ ε' > 0, ∀ v : A, MapModuli.mk S v ∈ N ε' → ∃ R > ε⁻¹, G ε v R
  /-- Maps with numbers are near the configuration. -/
  mem : ∀ ε > 0, ∃ ε' > 0, ∀ (v : A) (R : ℝ), G ε' v R → MapModuli.mk S v ∈ N ε
  /-- Along arcs that cross the symmetries the number is smooth, and its velocity is not zero. -/
  exists_velocity : ∀ᶠ ε in 𝓝[>] 0, ∀ (γ : ℝ → HalfMap) (t₀ R : ℝ), IsSmoothArcAt γ t₀ →
    (∀ᶠ t in 𝓝 t₀, γ t ∈ A) → IsCrossing S (γ t₀) (arcVelocity γ t₀) → G ε (γ t₀) R →
      ∃ (r : ℝ → ℝ) (r' : ℝ), r t₀ = R ∧ HasStrictDerivAt r r' t₀ ∧
        (∀ᶠ t in 𝓝 t₀, G ε (γ t) (r t)) ∧ 0 < (σ * κ (γ t₀) (arcVelocity γ t₀) : ℝ) * r'

end KnotContact

end
