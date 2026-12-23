/-
Isomorphisms of Frobenius objects which keep the product and the counit.
-/
import Canon.Lemmas.Frobenius.OpenClosed.Identities

/-!
# Homomorphisms of Frobenius objects from the pairing

The comultiplication of a Frobenius object is determined by the multiplication and the counit, so
an isomorphism which keeps these keeps it as well.

## Main results

* `OpenClosedTFT.StateSum.isComonHom_of_isMonHom`.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj

universe v u

namespace OpenClosedTFT.StateSum

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

/-- An isomorphism of Frobenius objects which keeps the product and the counit keeps the
coproduct. -/
theorem isComonHom_of_isMonHom {X Y : V} [FrobeniusObj X] [FrobeniusObj Y] (e : X ≅ Y)
    [IsMonHom e.hom] (hε : e.hom ≫ ε[Y] = ε[X]) : IsComonHom e.hom where
  hom_counit := hε
  hom_comul := by
    have hp : (e.hom ⊗ₘ e.hom) ≫ pairing Y = pairing X := by
      rw [pairing, pairing, ← IsMonHom.mul_hom_assoc, hε]
    have hp' : e.hom ▷ X ≫ Y ◁ e.hom ≫ pairing Y = pairing X := by
      rw [← hp, tensorHom_def]; simp
    -- the transported copairing cancels the pairing of `Y`
    let c := copairing X ≫ (e.hom ⊗ₘ e.hom)
    have hc : (c ▷ Y ⊗≫ Y ◁ pairing Y : 𝟙_ V ⊗ Y ⟶ Y ⊗ 𝟙_ V) = (λ_ Y).hom ≫ (ρ_ Y).inv := by
      calc _ = 𝟙_ V ◁ e.inv ⊗≫ copairing X ▷ X ⊗≫
            X ◁ (e.hom ▷ X ≫ Y ◁ e.hom ≫ pairing Y) ⊗≫ e.hom ▷ 𝟙_ V := by
            rw [← cancel_epi (𝟙_ V ◁ e.hom)]
            simp only [← whiskerLeft_comp_assoc, monoidalComp, Iso.hom_inv_id,
              whiskerLeft_id, Category.id_comp]
            calc _ = 𝟙 _ ⊗≫ ((copairing X ≫ (e.hom ⊗ₘ e.hom)) ▷ X ≫ (Y ⊗ Y) ◁ e.hom) ⊗≫
                  Y ◁ pairing Y ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
              _ = 𝟙 _ ⊗≫ copairing X ▷ X ⊗≫ e.hom ▷ ((X ⊗ X)) ⊗≫
                  Y ◁ (e.hom ▷ X ≫ Y ◁ e.hom ≫ pairing Y) ⊗≫ 𝟙 _ := by
                  rw [tensorHom_def]; monoidal
              _ = 𝟙 _ ⊗≫ copairing X ▷ X ⊗≫ (X ◁ (e.hom ▷ X ≫ Y ◁ e.hom ≫ pairing Y) ≫
                  e.hom ▷ 𝟙_ V) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
              _ = _ := by monoidal
        _ = 𝟙_ V ◁ e.inv ⊗≫ (copairing X ▷ X ⊗≫ X ◁ pairing X) ⊗≫ e.hom ▷ 𝟙_ V := by
            rw [hp']; monoidal
        _ = 𝟙 _ ⊗≫ (e.inv ≫ e.hom) ⊗≫ 𝟙 _ := by rw [zigzag_left]; monoidal
        _ = _ := by rw [e.inv_hom_id]; monoidal
    have hcop : c = copairing Y := by
      calc _ = 𝟙 _ ⊗≫ c ⊗≫ Y ◁ ((ρ_ Y).hom ≫ (λ_ Y).inv) ⊗≫ 𝟙 _ := by monoidal
        _ = 𝟙 _ ⊗≫ (c ▷ 𝟙_ V ≫ (Y ⊗ Y) ◁ copairing Y) ⊗≫ Y ◁ pairing Y ▷ Y ⊗≫ 𝟙 _ := by
            rw [← zigzag_right]; monoidal
        _ = 𝟙 _ ⊗≫ copairing Y ⊗≫ (c ▷ Y ⊗≫ Y ◁ pairing Y) ▷ Y ⊗≫ 𝟙 _ := by
            rw [← whisker_exchange]; monoidal
        _ = _ := by rw [hc]; monoidal
    rw [comul_eq_copairing_right Y, comul_eq_copairing_right X, ← hcop]
    calc _ = 𝟙 _ ⊗≫ (e.hom ▷ 𝟙_ V ≫ Y ◁ copairing X) ⊗≫
          (Y ◁ (e.hom ⊗ₘ e.hom) ⊗≫ μ[Y] ▷ Y) ⊗≫ 𝟙 _ := by simp only [c]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ copairing X ⊗≫ (e.hom ▷ (X ⊗ X) ≫ Y ◁ (e.hom ⊗ₘ e.hom)) ⊗≫
          μ[Y] ▷ Y ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
      _ = (ρ_ X).inv ≫ X ◁ copairing X ≫ (α_ X X X).inv ≫
          ((e.hom ⊗ₘ e.hom) ⊗ₘ e.hom) ≫ (μ[Y] ⊗ₘ 𝟙 Y) := by
          simp only [tensorHom_def]; monoidal
      _ = _ := by
          rw [tensorHom_comp_tensorHom, ← IsMonHom.mul_hom, Category.comp_id]
          simp only [Category.assoc]
          rw [← tensorHom_id μ[X] X, tensorHom_comp_tensorHom, Category.id_comp]

end OpenClosedTFT.StateSum
