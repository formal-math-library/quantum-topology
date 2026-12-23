/-
Endomorphisms of the bimonoid of a Hopf object.
-/
import Canon.Lemmas.Kuperberg.AntipodeUnit

/-!
# Endomorphisms of the bimonoid of a Hopf object

The square of the antipode and the coadjoint action of a character are endomorphisms of the
bimonoid.

## Main results

* `FurtherProofs.KuperbergFramed.isBimonHom_antipode_antipode`: the square of the antipode.
* `FurtherProofs.KuperbergFramed.isBimonHom_coadjointEnd`: the coadjoint action of a character.
-/

open CategoryTheory MonoidalCategory Kuperberg FieldTheoryResults.Kuperberg
open scoped MonObj ComonObj HopfObj

universe v u

namespace FurtherProofs.KuperbergFramed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {H : C}

section Bimonoids

variable [BimonObj H]

/-- Two endomorphisms of a bimonoid one after the other. -/
instance isBimonHom_comp (f g : H ⟶ H) [IsBimonHom f] [IsBimonHom g] : IsBimonHom (f ≫ g) where

/-- The identity of a bimonoid. -/
instance isBimonHom_id : IsBimonHom (𝟙 H) where

/-- The inverse of an automorphism of a bimonoid. -/
instance isBimonHom_inv (e : H ≅ H) [IsBimonHom e.hom] : IsBimonHom e.inv where

end Bimonoids

variable [HopfObj H]

/-- The square of the antipode is an endomorphism of the bimonoid. -/
theorem isBimonHom_antipode_antipode : IsBimonHom (𝒮[H] ≫ 𝒮[H]) where
  one_hom := by rw [HopfObj.one_antipode_assoc, HopfObj.one_antipode]
  mul_hom := by
    rw [reassoc_of% HopfObj.mul_antipode H, HopfObj.mul_antipode,
      ← BraidedCategory.braiding_naturality_assoc, SymmetricCategory.symmetry_assoc,
      tensorHom_comp_tensorHom_assoc]
  hom_counit := by rw [Category.assoc, HopfObj.antipode_counit, HopfObj.antipode_counit]
  hom_comul := by
    rw [Category.assoc, HopfObj.antipode_comul, reassoc_of% HopfObj.antipode_comul H,
      BraidedCategory.braiding_naturality_assoc, SymmetricCategory.symmetry_assoc,
      tensorHom_comp_tensorHom]

/-- The coadjoint endomorphism of a character and its inverse is an endomorphism of the
bimonoid. -/
theorem isBimonHom_coadjointEnd (f g : H ⟶ 𝟙_ C) [IsMonHom f] [IsMonHom g]
    (h : formMul g f = ε) (h' : formMul f g = ε) :
    IsBimonHom (show H ⟶ H from coadjointEnd f g) where
  toIsMonHom := by
    have := isMonHom_leftSlice f
    have := isMonHom_rightSlice g
    rw [coadjointEnd_eq]
    infer_instance
  toIsComonHom := by
    have h₂ : leftSlice g ≫ leftSlice f = 𝟙 H := by
      rw [leftSlice_comp_leftSlice, h, leftSlice_counit]
    rw [coadjointEnd_eq]
    refine ⟨?_, ?_⟩
    · rw [Category.assoc, leftSlice_comp_counit, rightSlice_comp_form, h']
    · have e : ((rightSlice g ≫ leftSlice f) ⊗ₘ (rightSlice g ≫ leftSlice f)) =
          rightSlice g ▷ H ≫ (leftSlice f ⊗ₘ (leftSlice f ≫ rightSlice g)) := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, rightSlice_comp_leftSlice]
      have e' : H ◁ leftSlice g ≫ (leftSlice f ⊗ₘ (leftSlice f ≫ rightSlice g)) =
          H ◁ rightSlice g ≫ leftSlice f ▷ H := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, reassoc_of% h₂,
          tensorHom_def']
      rw [e, comul_rightSlice_whiskerRight_assoc, e', Category.assoc, leftSlice_comp_comul,
        rightSlice_comp_comul_assoc]

omit [MonoidalCategory C] [SymmetricCategory C] [HopfObj H] in
/-- The integer powers of an automorphism. -/
theorem endZPow_unit [Preadditive C] {Y : C} (u : (End Y)ˣ) (n : ℤ) :
    endZPow (u : End Y) n = ((u ^ n : (End Y)ˣ) : End Y) := by
  cases n with
  | ofNat n => simp [endZPow]
  | negSucc n => simp [endZPow, zpow_negSucc, Ring.inverse_unit]

end FurtherProofs.KuperbergFramed
