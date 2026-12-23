/-
Transposition of morphisms between composites and the identity along an adjunction.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Morphisms between composites and the identity

For an adjunction `g ⊣ r` in a bicategory, morphisms between a composite with `g` and an identity
are morphisms between the other factor and `r`. These are the steps of a cyclic permutation of
composites.

## Main definitions

* `FusionFieldTheory.Extension.idHomCompEquiv`, `FusionFieldTheory.Extension.compHomIdEquiv`: the
  transpositions.
-/

namespace FusionFieldTheory.Extension

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {g : a ⟶ b} {r : b ⟶ a}

/-- Morphisms from the identity into `g ≫ h` are morphisms from the right adjoint of `g`. -/
def idHomCompEquiv (adj : g ⊣ r) (h : b ⟶ a) : (𝟙 a ⟶ g ≫ h) ≃ (r ⟶ h) :=
  adj.homEquiv₁.trans (Iso.homCongr (ρ_ r) (Iso.refl h))

/-- Morphisms from `h ≫ g` to the identity are morphisms into the right adjoint of `g`. -/
def compHomIdEquiv (adj : g ⊣ r) (h : b ⟶ a) : (h ≫ g ⟶ 𝟙 b) ≃ (h ⟶ r) :=
  adj.homEquiv₂.trans (Iso.homCongr (Iso.refl h) (λ_ r))

end FusionFieldTheory.Extension
