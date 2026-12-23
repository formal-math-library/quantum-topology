import Canon.CategoryTheory.Bicategory.Linear.Basic
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

/-!
# Sums and multiples of modifications

Modifications between strong transformations into a linear bicategory form vector spaces, with
the operations componentwise.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HigherFusion

variable (k : Type w) [Field k] {M : Type u₁} [Bicategory.{w₁, v₁} M] {N : Type u₂}
  [Bicategory.{w₂, v₂} N] [∀ a b : N, Preadditive (a ⟶ b)] [∀ a b : N, Linear k (a ⟶ b)]
  [LocallyLinear k N]

include k in
/-- Left whiskering of zero. -/
theorem whiskerLeft_zero {a b c : N} (f : a ⟶ b) {g h : b ⟶ c} :
    f ◁ (0 : g ⟶ h) = 0 := by
  simpa using LocallyLinear.whiskerLeft_smul (k := k) f 0 (0 : g ⟶ h)

include k in
/-- Right whiskering of zero. -/
theorem zero_whiskerRight {a b c : N} {f g : a ⟶ b} (h : b ⟶ c) :
    (0 : f ⟶ g) ▷ h = 0 := by
  simpa using LocallyLinear.smul_whiskerRight (k := k) 0 (0 : f ⟶ g) h

variable {F G : M ⥤ᵖ N} {η θ : F ⟶ G}

include k in
/-- The zero family of 2-morphisms is a modification. -/
theorem naturality_zero {a b : M} (f : a ⟶ b) :
    F.map f ◁ (0 : η.app b ⟶ θ.app b) ≫ (θ.naturality f).hom =
      (η.naturality f).hom ≫ (0 : η.app a ⟶ θ.app a) ▷ G.map f := by
  rw [whiskerLeft_zero k, zero_whiskerRight k, Limits.zero_comp, Limits.comp_zero]

include k in
/-- The sum of two modifications is a modification. -/
theorem naturality_add (Γ Δ : η ⟶ θ) {a b : M} (f : a ⟶ b) :
    F.map f ◁ (Γ.as.app b + Δ.as.app b) ≫ (θ.naturality f).hom =
      (η.naturality f).hom ≫ (Γ.as.app a + Δ.as.app a) ▷ G.map f := by
  rw [LocallyLinear.whiskerLeft_add (k := k), LocallyLinear.add_whiskerRight (k := k),
    Preadditive.add_comp, Preadditive.comp_add, Γ.as.naturality f, Δ.as.naturality f]

/-- A multiple of a modification is a modification. -/
theorem naturality_smul (r : k) (Γ : η ⟶ θ) {a b : M} (f : a ⟶ b) :
    F.map f ◁ (r • Γ.as.app b) ≫ (θ.naturality f).hom =
      (η.naturality f).hom ≫ (r • Γ.as.app a) ▷ G.map f := by
  rw [LocallyLinear.whiskerLeft_smul, LocallyLinear.smul_whiskerRight, Linear.smul_comp,
    Linear.comp_smul, Γ.as.naturality f]

end HigherFusion
