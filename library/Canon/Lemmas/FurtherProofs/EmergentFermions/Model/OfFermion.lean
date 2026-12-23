import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.LineAction
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# The lines of a fermion from the fermion

An object of a braided category is a fermion when its square is the unit and its braiding with
itself is the opposite of the identity. We construct its lines.

## Main definitions

* `FurtherProofs.EmergentFermions.FermionLines.ofFermion`: the lines.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [MonoidalCategory M]

/-- The unit and an object, indexed by bits. -/
def unitOr (ψ : M) : ZMod 2 → M
  | ⟨0, _⟩ => 𝟙_ M
  | ⟨1, _⟩ => ψ

/-- The products of the unit and an object whose square is the unit. -/
def unitOrMul {ψ : M} (d : ψ ⊗ ψ ≅ 𝟙_ M) : ∀ a b c : ZMod 2, a + b = c →
    (unitOr ψ a ⊗ unitOr ψ b ≅ unitOr ψ c)
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, _ => λ_ (𝟙_ M)
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, _ => λ_ ψ
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, _ => ρ_ ψ
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, _ => d

theorem unitOrMul_assoc {ψ : M} {d : ψ ⊗ ψ ≅ 𝟙_ M}
    (hd : d.hom ▷ ψ ≫ (λ_ ψ).hom = (α_ ψ ψ ψ).hom ≫ ψ ◁ d.hom ≫ (ρ_ ψ).hom) :
    ∀ (a b c ab bc abc : ZMod 2) (h₁ : a + b = ab) (h₂ : ab + c = abc) (h₃ : b + c = bc)
      (h₄ : a + bc = abc), (unitOrMul d a b ab h₁).hom ▷ unitOr ψ c ≫
        (unitOrMul d ab c abc h₂).hom = (α_ _ _ _).hom ≫ unitOr ψ a ◁ (unitOrMul d b c bc h₃).hom ≫
          (unitOrMul d a bc abc h₄).hom
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, _, _, _, _ => by
    dsimp only [unitOrMul, unitOr]
    monoidal
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, _, _, _, _ => by
    dsimp only [unitOrMul, unitOr]
    monoidal
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, _, _, _, _ => by
    dsimp only [unitOrMul, unitOr]
    monoidal
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, _, _, _, _ => by
    dsimp only [unitOrMul, unitOr]
    monoidal
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, _, _, _, _ => by
    dsimp only [unitOrMul, unitOr]
    monoidal
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, _, _, _, _ => by
    dsimp only [unitOrMul, unitOr]
    monoidal
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, _, _, _, _ => by
    dsimp only [unitOrMul, unitOr]
    monoidal
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, _, _, _, _ => hd

variable [BraidedCategory M] [Preadditive M] [Linear ℂ M] [MonoidalPreadditive M]
  [MonoidalLinear ℂ M]

theorem whiskerRight_eq_of_braiding {ψ : M} (d : ψ ⊗ ψ ≅ 𝟙_ M)
    (hβ : (β_ ψ ψ).hom = (-1 : ℂ) • 𝟙 (ψ ⊗ ψ)) :
    d.hom ▷ ψ ≫ (λ_ ψ).hom = (α_ ψ ψ ψ).hom ≫ ψ ◁ d.hom ≫ (ρ_ ψ).hom := by
  have h := BraidedCategory.braiding_naturality_right ψ d.hom
  rw [BraidedCategory.braiding_tensor_right_hom, hβ, braiding_tensorUnit_right] at h
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, id_whiskerRight,
    MonoidalCategory.whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, smul_smul,
    Category.id_comp, Iso.hom_inv_id, Category.assoc, neg_mul_neg, mul_one, one_smul] at h
  rw [← cancel_epi (α_ ψ ψ ψ).inv, Iso.inv_hom_id_assoc, ← cancel_mono (λ_ ψ).inv]
  simpa using h.symm

/-- The lines of an object whose square is the unit and whose braiding is the opposite of the
identity. -/
def FermionLines.ofFermion {ψ : M} (d : ψ ⊗ ψ ≅ 𝟙_ M)
    (hβ : (β_ ψ ψ).hom = (-1 : ℂ) • 𝟙 (ψ ⊗ ψ)) : FermionLines M where
  line := unitOr ψ
  unit := Iso.refl _
  mul := unitOrMul d _ _ _
  mul_assoc := unitOrMul_assoc (whiskerRight_eq_of_braiding d hβ) _ _ _ _ _ _
  unit_mul
    | ⟨0, _⟩ => by simp [unitOr, unitOrMul, unitors_equal]
    | ⟨1, _⟩ => by simp [unitOr, unitOrMul]
  mul_unit
    | ⟨0, _⟩ => by simp [unitOr, unitOrMul, unitors_equal]
    | ⟨1, _⟩ => by simp [unitOr, unitOrMul]
  braiding {a b c} h h' := match a, b, c, h, h' with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, _, _ => by
      change (β_ (𝟙_ M) (𝟙_ M)).hom ≫ (λ_ (𝟙_ M)).hom = sign 0 • (λ_ (𝟙_ M)).hom
      simp [← unitors_equal]
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, _, _ => by
      change (β_ (𝟙_ M) ψ).hom ≫ (ρ_ ψ).hom = sign 0 • (λ_ ψ).hom
      simp
    | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, _, _ => by
      change (β_ ψ (𝟙_ M)).hom ≫ (λ_ ψ).hom = sign 0 • (ρ_ ψ).hom
      simp
    | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, _, _ => by
      change (β_ ψ ψ).hom ≫ d.hom = sign 1 • d.hom
      rw [hβ, sign_one, Linear.smul_comp, Category.id_comp]

theorem FermionLines.ofFermion_square {ψ : M} (d : ψ ⊗ ψ ≅ 𝟙_ M)
    (hβ : (β_ ψ ψ).hom = (-1 : ℂ) • 𝟙 (ψ ⊗ ψ)) : (ofFermion d hβ).square = d :=
  Iso.ext (Category.comp_id d.hom)

end FurtherProofs.EmergentFermions
