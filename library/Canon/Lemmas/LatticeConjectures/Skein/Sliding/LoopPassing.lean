/-
A strand passes through the Kirby loop of a premodular category.
-/
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.StringNet.LoopPassing
import Canon.Lemmas.TensorCat.PremodularTrace
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.Lemmas.TensorCat.TwistPivotalTrace

/-!
# A strand passes through the Kirby loop

In a premodular category the loop coloured by the simple objects, weighted by their dimensions,
may be passed through a strand: this is the loop passing of spherical fusion categories for the
pivotal structure of the twist, written with the braiding and the twist.

## Main results

* `LatticeConjectures.Skein.sum_smul_loop_left_eq_right`: the loop on the left of a strand and
  the loop on its right agree under every balanced family of bilinear maps.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat StringNet

namespace LatticeConjectures.Skein

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **A strand passes through the Kirby loop.** Let `Φ` be bilinear on the pairs of morphisms
`Z ⟶ Y₁ ⊗ Y₂`, `Y₁ ⊗ Y₂ ⟶ Z`, and let tensor products of morphisms move from one argument to the
other. Then the weighted loops on the left and on the right of `Z` have the same value. The loop
closes with the evaluation of the twist, the braiding and the evaluation. -/
theorem sum_smul_loop_left_eq_right (hC : IsPremodular k θ) [Fintype (SimpleClass C)] (Z : C)
    {N : Type*} [AddCommGroup N] [Module k N]
    (Φ : ∀ Y₁ Y₂ : C, (Z ⟶ Y₁ ⊗ Y₂) →ₗ[k] (Y₁ ⊗ Y₂ ⟶ Z) →ₗ[k] N)
    (hΦ : ∀ {Y₁ Y₂ Y₁' Y₂' : C} (g₁ : Y₁' ⟶ Y₁) (g₂ : Y₂' ⟶ Y₂) (ex : Z ⟶ Y₁' ⊗ Y₂')
      (co : Y₁ ⊗ Y₂ ⟶ Z), Φ Y₁ Y₂ (ex ≫ (g₁ ⊗ₘ g₂)) co = Φ Y₁' Y₂' ex ((g₁ ⊗ₘ g₂) ≫ co)) :
    ∑ i : SimpleClass C, ribbonScalarDim k θ i.out •
        Φ i.out (((i.out)ᘁ : C) ⊗ Z)
          ((λ_ Z).inv ≫ η_ i.out ((i.out)ᘁ : C) ▷ Z ≫ (α_ i.out ((i.out)ᘁ : C) Z).hom)
          ((α_ i.out ((i.out)ᘁ : C) Z).inv ≫
            (θ.hom.app i.out ▷ ((i.out)ᘁ : C) ≫ (β_ i.out ((i.out)ᘁ : C)).hom ≫
              ε_ i.out ((i.out)ᘁ : C)) ▷ Z ≫ (λ_ Z).hom) =
      ∑ j : SimpleClass C, ribbonScalarDim k θ j.out •
        Φ (Z ⊗ j.out) ((j.out)ᘁ : C)
          ((ρ_ Z).inv ≫ Z ◁ η_ j.out ((j.out)ᘁ : C) ≫ (α_ Z j.out ((j.out)ᘁ : C)).inv)
          ((α_ Z j.out ((j.out)ᘁ : C)).hom ≫
            Z ◁ (θ.hom.app j.out ▷ ((j.out)ᘁ : C) ≫ (β_ j.out ((j.out)ᘁ : C)).hom ≫
              ε_ j.out ((j.out)ᘁ : C)) ≫ (ρ_ Z).hom) := by
  obtain ⟨hF, hθ⟩ := hC
  let _ : RigidCategory C := BraidedCategory.rigidCategoryOfRightRigidCategory
  let _ : PivotalCategoryB C := twistPivotal θ hθ.1
  have : IsSpherical C := isSpherical_twistPivotal hθ
  have hd : ∀ X : C, PivotalCategoryB.scalarDim k X = ribbonScalarDim k θ X := fun X =>
    congrArg (endScalar k) (hθ.ribbonTrace_eq_leftTrace_twistPivotal (𝟙 X)).symm
  have he : ∀ X : C, pivotalEvaluation X =
      θ.hom.app X ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C) := fun X => by
    rw [← drinfeldMorphism_whiskerRight_comp_evaluation, ← Category.assoc, ← comp_whiskerRight]
    rfl
  have key := sum_scalarDim_smul_loopLeft_eq_sum_loopRight k hF Z Φ hΦ
  simp only [capLeft, cupLeft, capRight, cupRight, hd, he] at key
  exact key

end LatticeConjectures.Skein
