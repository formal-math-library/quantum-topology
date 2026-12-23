import Canon.Lemmas.ModifiedTrace.Ribbon
import Canon.Lemmas.TensorCat.Premodular
import Canon.FurtherNotions.SurfaceGluing.Copairing

/-!
# The morphism dual to a pairing is determined by its composite with it

## Main results

* `FurtherNotions.SurfaceGluing.eq_copairing_iff_comp_pairing_eq_id`: for simple objects of a premodular
  category over an algebraically closed field, `copairing k θ e` is the one morphism whose composite
  with the pairing is the identity.
-/

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory
open ModifiedTrace (twistedCoevaluation)

namespace FurtherNotions.SurfaceGluing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {U U' : C}

/-- The coevaluation on the other side, followed by `e⁻¹` and the pairing, is the dimension. -/
theorem twistedCoevaluation_comp_inv_comp_pairing (θ : 𝟭 C ≅ 𝟭 C) (e : U ≅ U'ᘁ) :
    (twistedCoevaluation θ U' ≫ e.inv ▷ U') ≫ e.hom ▷ U' ≫ ε_ U' (U'ᘁ : C) =
      TensorCat.ribbonDim θ U' := by
  rw [Category.assoc, ← comp_whiskerRight_assoc, e.inv_hom_id, id_whiskerRight, Category.id_comp,
    TensorCat.ribbonDim, TensorCat.ribbonTrace_eq_braiding_comp_evaluation]
  simp [twistedCoevaluation]

/-- In a ribbon category the second leg of a morphism `𝟙 ⟶ U ⊗ U'` can be bent. -/
theorem exists_eq_twistedCoevaluation_comp {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
    (g : 𝟙_ C ⟶ U ⊗ U') : ∃ h : U'ᘁ ⟶ U, g = twistedCoevaluation θ U' ≫ h ▷ U' := by
  let _ := TensorCat.twistedPairing θ U'
  refine ⟨(λ_ _).inv ≫ (tensorRightHomEquiv (𝟙_ C) (U'ᘁ : C) U' U).symm g, ?_⟩
  conv_lhs => rw [← (tensorRightHomEquiv (𝟙_ C) (U'ᘁ : C) U' U).apply_symm_apply g]
  rw [ModifiedTrace.twistedCoevaluation_eq_coevaluation hθ]
  generalize (tensorRightHomEquiv (𝟙_ C) (U'ᘁ : C) U' U).symm g = f
  simp only [tensorRightHomEquiv, Equiv.coe_fn_mk, comp_whiskerRight]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1
  monoidal

variable {k : Type w} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- In a premodular category over an algebraically closed field, with `U'` simple, `λ̄` is the only
morphism with `λ ∘ λ̄ = 1`, where `λ : U ⊗ U' ⟶ 𝟙` is the pairing that `e : U ≅ U'ᘁ` gives. -/
theorem eq_copairing_iff_comp_pairing_eq_id (hθ : TensorCat.IsPremodular k θ) [Simple U']
    (e : U ≅ U'ᘁ) (g : 𝟙_ C ⟶ U ⊗ U') :
    g = copairing k θ e ↔ g ≫ e.hom ▷ U' ≫ ε_ U' (U'ᘁ : C) = 𝟙 (𝟙_ C) := by
  have := hθ.1
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) := TensorCat.IsFusion.unit_end
  have hd : TensorCat.ribbonScalarDim k θ U' • 𝟙 (𝟙_ C) = TensorCat.ribbonDim θ U' :=
    TensorCat.endScalar_smul_id_eq hu _
  refine ⟨?_, fun h => ?_⟩
  · rintro rfl
    rw [copairing, Linear.smul_comp, twistedCoevaluation_comp_inv_comp_pairing, ← hd, smul_smul,
      inv_mul_cancel₀ (TensorCat.ribbonScalarDim_ne_zero k θ U'), one_smul]
  obtain ⟨f, rfl⟩ := exists_eq_twistedCoevaluation_comp hθ.2 g
  have : Simple (U'ᘁ : C) := TensorCat.IsMultitensor.simple_of_exactPairing k U' (U'ᘁ : C)
  obtain ⟨a, ha⟩ := TensorCat.exists_smul_id_eq
    (TensorCat.IsLocallyFinite.bijective_algebraMap_end k (U'ᘁ : C)) (f ≫ e.hom)
  obtain rfl : f = a • e.inv := by
    rw [← Category.comp_id f, ← e.hom_inv_id, ← Category.assoc, ← ha, Linear.smul_comp,
      Category.id_comp]
  have hone : (a * TensorCat.ribbonScalarDim k θ U') • 𝟙 (𝟙_ C) = (1 : k) • 𝟙 (𝟙_ C) := by
    rw [mul_smul, hd, one_smul, ← h, ← twistedCoevaluation_comp_inv_comp_pairing θ e]
    simp
  have he : a = (TensorCat.ribbonScalarDim k θ U')⁻¹ := eq_inv_of_mul_eq_one_left
    (TensorCat.smul_id_injective k (TensorCat.id_ne_zero_of_bijective_algebraMap hu) hone)
  rw [copairing, ← he]
  simp

end FurtherNotions.SurfaceGluing

end
