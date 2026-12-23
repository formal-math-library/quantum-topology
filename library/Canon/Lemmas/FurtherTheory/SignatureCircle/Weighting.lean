/-
Weights of 2-cells and the laws of a balanced pseudomonoid.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Pseudomonoid

/-!
# Weights of 2-cells and the laws of a balanced pseudomonoid

Suppose some 2-cells of a symmetric monoidal bicategory have integer weights which add under the
two compositions and the tensor product, and the structure cells have weight zero.  Then the laws
of a balanced pseudomonoid force the weights of its cells: the pentagon holds three associators
on one side and two on the other, and so on.

## Main definitions

* `FurtherTheory.SignatureCircle.IsWeighting M Z`: `Z η n` says that the 2-cell `η` has a weight
  and that it is `n`.

## Main results

* `IsWeighting.eq_zero`: the associator, the braiding and the twist of a balanced pseudomonoid have
  weight zero, and its two unitors have one weight.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace FurtherTheory.SignatureCircle

variable {M : SymMonBicat.{w, v, u}}

/-- The invertible 2-cell `e` and its inverse have weight zero. -/
def IsWeightless (Z : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → ℤ → Prop) {a b : M.carrier}
    {f g : a ⟶ b} (e : f ≅ g) : Prop :=
  Z e.hom 0 ∧ Z e.inv 0

variable (M) in
/-- The relation `Z` is a *weighting* of the symmetric monoidal bicategory `M`: a 2-cell has at
most one weight, weights add under the vertical composition and the tensor product, whiskering
keeps them, and the structure cells have weight zero. -/
structure IsWeighting (Z : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → ℤ → Prop) : Prop where
  unique : ∀ {a b : M.carrier} {f g : a ⟶ b} {η : f ⟶ g} {m n : ℤ}, Z η m → Z η n → m = n
  id : ∀ {a b : M.carrier} (f : a ⟶ b), Z (𝟙 f) 0
  comp : ∀ {a b : M.carrier} {f g h : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ h} {m n : ℤ},
    Z η m → Z θ n → Z (η ≫ θ) (m + n)
  whiskerLeft : ∀ {a b c : M.carrier} (f : a ⟶ b) {g h : b ⟶ c} {η : g ⟶ h} {n : ℤ},
    Z η n → Z (f ◁ η) n
  whiskerRight : ∀ {a b c : M.carrier} {f g : a ⟶ b} {η : f ⟶ g} (h : b ⟶ c) {n : ℤ},
    Z η n → Z (η ▷ h) n
  tensor : ∀ {a a' b b' : M.carrier} {f f' : a ⟶ a'} {g g' : b ⟶ b'} {η : f ⟶ f'} {θ : g ⟶ g'}
    {m n : ℤ}, Z η m → Z θ n →
      Z (M.monoidal.tensor.map₂ (η ×ₘ θ : (f ×ₘ g) ⟶ (f' ×ₘ g'))) (m + n)
  associator : ∀ {a b c d : M.carrier} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d),
    IsWeightless Z (α_ f g h)
  leftUnitor : ∀ {a b : M.carrier} (f : a ⟶ b), IsWeightless Z (λ_ f)
  rightUnitor : ∀ {a b : M.carrier} (f : a ⟶ b), IsWeightless Z (ρ_ f)
  tensorId : ∀ a b : M.carrier, IsWeightless Z (M.monoidal.tensorIdIso a b)
  tensorComp : ∀ {a a' a'' b b' b'' : M.carrier} (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b')
    (g' : b' ⟶ b''), IsWeightless Z (M.monoidal.tensor.mapComp (f ×ₘ g) (f' ×ₘ g'))
  assocNat : ∀ {a a' b b' c c' : M.carrier} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c'),
    IsWeightless Z (M.monoidal.assocNat f g h)
  pentagonator : ∀ a b c d : M.carrier, IsWeightless Z (M.monoidal.pentagonator.app a b c d)
  middleUnitor : ∀ a b : M.carrier, IsWeightless Z (M.monoidal.twoUnitors.middleApp a b)
  braidingNat : ∀ {a a' b b' : M.carrier} (f : a ⟶ a') (g : b ⟶ b'),
    IsWeightless Z (M.symmetric.braiding.bNat f g)
  hexR : ∀ a b c : M.carrier, IsWeightless Z (M.symmetric.hexagonators.hexR a b c)
  fullTwist : ∀ a b : M.carrier, IsWeightless Z (M.symmetric.syllepsis.fullTwistIso a b)

namespace IsWeighting

variable {Z : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → ℤ → Prop}

/-- A weight may be written in another way. -/
private theorem cast {a b : M.carrier} {f g : a ⟶ b} {η : f ⟶ g} {m n : ℤ} (hη : Z η m)
    (e : m = n) : Z η n :=
  e ▸ hη

/-- **The laws force the weights.**  In a balanced pseudomonoid whose five cells have weights,
the associator, the braiding and the twist have weight zero and the two unitors have one weight:
the pentagon holds three associators on one side and two on the other, the triangle compares the
right unitor with the associator and the left unitor, the hexagon holds two associators and one
braiding on one side and one associator and two braidings on the other, and the balance equation
holds one twist on one side and two twists and two braidings on the other. -/
theorem eq_zero (h : IsWeighting M Z) (P : BalancedPseudomonoid M) {a l r b t : ℤ}
    (hα : Z P.assoc.hom a) (hl : Z P.leftUnit.hom l) (hr : Z P.rightUnit.hom r)
    (hβ : Z P.braid.hom b) (hθ : Z P.twist.hom t) : a = 0 ∧ b = 0 ∧ t = 0 ∧ l = r := by
  have eq : ∀ {a b : M.carrier} {f g : a ⟶ b} {η θ : f ⟶ g} {m n : ℤ}, η = θ → Z η m → Z θ n →
      m = n := fun e hη hθ => h.unique (e ▸ hη) hθ
  have h₁ := P.pentagon
  have h₂ := P.triangle
  have h₃ := P.hexagon
  have h₄ := P.balance
  unfold Pseudomonoid.PentagonLaw at h₁
  unfold Pseudomonoid.TriangleLaw at h₂
  unfold BalancedPseudomonoid.HexagonLaw at h₃
  unfold BalancedPseudomonoid.BalanceLaw at h₄
  simp only [TensorAssociator.tensorRightIso₂₃, TensorAssociator.tensorLeftIso₂₃,
    TensorAssociator.tensorInterchange₂, TensorAssociator.tensorCompLeft,
    TensorAssociator.tensorCompRight, TensorAssociator.tensorInterchange,
    TensorAssociator.tensorHomIso, Bicategory.tensorator, BalancedPseudomonoid.doubleBraid,
    bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_hom,
    Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerRightIso_inv] at h₁ h₂ h₃ h₄
  have key : 3 * a = 2 * a ∧ a + l = r ∧ 2 * a + b = a + 2 * b ∧ t = 2 * t + 2 * b := by
    refine ⟨eq h₁ ?_ ?_, eq h₂ ?_ ?_, eq h₃ ?_ ?_, eq h₄ ?_ ?_⟩ <;> clear h₁ h₂ h₃ h₄ eq
    all_goals
      apply cast
      repeat' first
        | assumption
        | exact h.id _
        | exact (h.associator _ _ _).1
        | exact (h.associator _ _ _).2
        | exact (h.leftUnitor _).1
        | exact (h.leftUnitor _).2
        | exact (h.rightUnitor _).1
        | exact (h.rightUnitor _).2
        | exact (h.tensorId _ _).1
        | exact (h.tensorId _ _).2
        | exact (h.tensorComp _ _ _ _).1
        | exact (h.tensorComp _ _ _ _).2
        | exact (h.assocNat _ _ _).1
        | exact (h.pentagonator _ _ _ _).1
        | exact (h.middleUnitor _ _).1
        | exact (h.braidingNat _ _).1
        | exact (h.hexR _ _ _).2
        | exact (h.fullTwist _ _).1
        | apply h.comp
        | apply h.whiskerLeft
        | apply h.whiskerRight
        | apply h.tensor
      omega
  omega

end IsWeighting

end FurtherTheory.SignatureCircle
