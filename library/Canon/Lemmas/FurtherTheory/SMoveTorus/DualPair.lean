/-
The coevaluations of two dual simple objects on the other side.
-/
import Canon.Lemmas.FurtherTheory.LoopMapSMatrix
import Canon.Lemmas.TensorCat.SMatrixSymmetry

/-!
# Dual pairs on the other side

In a ribbon fusion category an identification of the dual of a simple object `i` with a simple
object `j` has a partner `i ≅ jᘁ` under which the evaluation of `j` on the other side is that of
`i`.  The pair then carries the coevaluation of `i` to the twisted and braided one of `j`.

* `FurtherTheory.SMoveTorus.exists_partner`: the partner.
* `FurtherTheory.SMoveTorus.coevaluation_partner`: the coevaluations.
-/

open CategoryTheory MonoidalCategory TensorCat

universe v u

namespace FurtherTheory.SMoveTorus

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] {θ : 𝟭 C ≅ 𝟭 C}

omit [BraidedCategory C] in
/-- The pairings of a simple object with its dual are the multiples of the evaluation. -/
theorem exists_smul_evaluation (X : C) [Simple X] (g : (Xᘁ : C) ⊗ X ⟶ 𝟙_ C) :
    ∃ c : ℂ, c • ε_ X Xᘁ = g := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  let E := tensorLeftHomEquiv X X (Xᘁ : C) (𝟙_ C)
  obtain ⟨c, hc⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end ℂ X)
    (E g ≫ (ρ_ X).hom)
  refine ⟨c, ?_⟩
  have hf : E g = c • (ρ_ X).inv := by
    rw [← cancel_mono (ρ_ X).hom, ← hc]
    simp
  rw [← E.symm_apply_apply g, hf]
  dsimp only [E, tensorLeftHomEquiv, Equiv.coe_fn_symm_mk]
  simp [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, unitors_equal]

/-- The closed evaluation on the other side is the dimension, which is not zero. -/
theorem coevaluation_rightEval (X : C) :
    η_ X Xᘁ ≫ rightEval θ X = ribbonScalarDim ℂ θ X • 𝟙 (𝟙_ C) :=
  (BordismPresentation.coevaluation_comp_rightEval θ X).trans
    (endScalar_smul_id_eq IsFusion.unit_end _).symm

/-- An identification of the dual of a simple object with a simple object has a partner. -/
theorem exists_partner (θ : 𝟭 C ≅ 𝟭 C) {i j : SimpleClass C} (s : (i.out)ᘁ ≅ j.out)
    (t : i.out ≅ (j.out)ᘁ) :
    ∃ t : i.out ≅ (j.out)ᘁ, (s.hom ⊗ₘ t.hom) ≫ rightEval θ j.out = ε_ i.out (i.out)ᘁ := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have hunit : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  obtain ⟨c, hc⟩ := exists_smul_evaluation i.out ((s.hom ⊗ₘ t.hom) ≫ rightEval θ j.out)
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h : rightEval θ j.out = 0 := by
      rw [zero_smul] at hc
      rw [← cancel_epi (s.hom ⊗ₘ t.hom), ← hc, Limits.comp_zero]
    have h' := coevaluation_rightEval (θ := θ) j.out
    rw [h, Limits.comp_zero] at h'
    exact smul_ne_zero (ribbonScalarDim_ne_zero ℂ θ j.out) (id_nonzero (𝟙_ C)) h'.symm
  refine ⟨⟨c⁻¹ • t.hom, c • t.inv, by simp [hc0], by simp [hc0]⟩, ?_⟩
  have e : (s.hom ⊗ₘ c⁻¹ • t.hom) = c⁻¹ • (s.hom ⊗ₘ t.hom) := by
    rw [MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
      ← MonoidalCategory.tensorHom_def]
  rw [e, Linear.smul_comp, ← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]

omit [RightRigidCategory C] [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] in
/-- The double braiding of two endomorphisms, letter by letter. -/
theorem braiding_braiding_tensorHom {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y) :
    (β_ X Y).hom ≫ (β_ Y X).hom ≫ (f ⊗ₘ g) =
      f ▷ Y ≫ (β_ X Y).hom ≫ g ▷ X ≫ (β_ Y X).hom := by
  rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalCategory.tensorHom_def'_assoc,
    BraidedCategory.braiding_naturality]

/-- Under such a pair the coevaluation is the twisted and braided one. -/
theorem coevaluation_partner (hθ : IsRibbon θ) {i j : SimpleClass C} (s : (i.out)ᘁ ≅ j.out)
    (t : i.out ≅ (j.out)ᘁ) (h : (s.hom ⊗ₘ t.hom) ≫ rightEval θ j.out = ε_ i.out (i.out)ᘁ) :
    η_ i.out (i.out)ᘁ ≫ (t.hom ⊗ₘ s.hom) =
      η_ j.out (j.out)ᘁ ≫ θ.hom.app j.out ▷ (j.out)ᘁ ≫ (β_ j.out (j.out)ᘁ).hom := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have hunit : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  have key : η_ i.out (i.out)ᘁ ≫ θ.hom.app i.out ▷ (i.out)ᘁ ≫ (β_ i.out (i.out)ᘁ).hom ≫
      (s.hom ⊗ₘ t.hom) = η_ j.out (j.out)ᘁ := by
    obtain ⟨c, hc⟩ := BordismPresentation.exists_smul_coevaluation ℂ j.out
      (η_ i.out (i.out)ᘁ ≫ θ.hom.app i.out ▷ (i.out)ᘁ ≫ (β_ i.out (i.out)ᘁ).hom ≫
        (s.hom ⊗ₘ t.hom))
    have h1 := congrArg (· ≫ rightEval θ j.out) hc
    have h2 : η_ i.out (i.out)ᘁ ≫ θ.hom.app i.out ▷ (i.out)ᘁ ≫ (β_ i.out (i.out)ᘁ).hom ≫
        ε_ i.out (i.out)ᘁ = ribbonScalarDim ℂ θ i.out • 𝟙 (𝟙_ C) := coevaluation_rightEval i.out
    simp only [Category.assoc, h, Linear.smul_comp, h2, coevaluation_rightEval, smul_smul] at h1
    have hij : SimpleClass.dual ℂ i = j :=
      SimpleClass.dual_eq_of_exactPairing_out ℂ i j ⟨exactPairingCongrRight (Y' := (i.out)ᘁ) s.symm⟩
    rw [← hij, hθ.ribbonScalarDim_dual_out ℂ i] at h1
    have h3 := mul_eq_right₀ (ribbonScalarDim_ne_zero ℂ θ i.out) |>.1
      (smul_left_injective ℂ (id_nonzero (𝟙_ C)) h1)
    rw [← hc, h3, one_smul]
  have hu : η_ i.out (i.out)ᘁ ≫ θ.hom.app (i.out ⊗ (i.out)ᘁ) = η_ i.out (i.out)ᘁ := by
    have h1 := θ.hom.naturality (η_ i.out (i.out)ᘁ)
    rw [hθ.1.app_unit] at h1
    simpa using h1
  have hn : (s.hom ⊗ₘ t.hom) ≫ θ.hom.app j.out ▷ (j.out)ᘁ =
      θ.hom.app (i.out)ᘁ ▷ i.out ≫ (s.hom ⊗ₘ t.hom) := by
    have h1 := θ.hom.naturality s.hom
    simp only [Functor.id_map, Functor.id_obj] at h1
    rw [MonoidalCategory.tensorHom_def', Category.assoc, ← comp_whiskerRight, h1,
      comp_whiskerRight, whisker_exchange_assoc]
  calc η_ i.out (i.out)ᘁ ≫ (t.hom ⊗ₘ s.hom)
      = (η_ i.out (i.out)ᘁ ≫ θ.hom.app (i.out ⊗ (i.out)ᘁ)) ≫ (t.hom ⊗ₘ s.hom) := by rw [hu]
    _ = _ := by
      rw [← key, hθ.1, braiding_braiding_tensorHom]
      simp only [Category.assoc]
      rw [reassoc_of% hn, BraidedCategory.braiding_naturality]

end FurtherTheory.SMoveTorus
