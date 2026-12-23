/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.CategoryTheory.Monoidal.FibreFunctor
import Canon.Lemmas.CategoryTheory.FibreFunctor.Elements
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.Tactic.FieldSimp
import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# An exchange known up to a twist of the first factor

Let the exchange of two factors be known on cohomology after an automorphism of the first one, such
as the comparison of its classes at one window with its cohomology. The same exchange with the unit
shows that each of these automorphisms is, up to a scalar, that of an automorphism of the object;
so it can be removed. The automorphisms may depend on the pair.

## Main results

* `LanglandsSatake.exists_endo_of_twisted_swap`: a twist comes from the category.
* `LanglandsSatake.exists_swap_of_twisted_swaps`: the exchange without the twists.
-/

universe w v u

open CategoryTheory MonoidalCategory
open CategoryTheory.FibreFunctor
open scoped TensorProduct

namespace LanglandsSatake

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (F : C ⥤ ModuleCat.{w} k) [F.Monoidal] [F.ReflectsIsomorphisms]

/-- **A twist comes from the category**: if the exchange with the unit is known after the twists
`θ` of `A` and `θ₁` of the unit, then up to a scalar `θ` is inverse to the image of an
automorphism of `A`. -/
theorem exists_endo_of_twisted_swap {A : C} (θ : F.obj A ≃ₗ[k] F.obj A)
    (θ₁ : F.obj (𝟙_ C) ≃ₗ[k] F.obj (𝟙_ C)) (s : A ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ A)
    (hs : ∀ x y, (F.map s).hom (tensorImage F A (𝟙_ C) (θ x) y) =
      tensorImage F (𝟙_ C) A (θ₁ y) x) :
    ∃ c : k, c ≠ 0 ∧ ∃ φ : A ≅ A, ∀ x, (F.map φ.hom).hom (θ x) = c • x := by
  obtain ⟨c, hc⟩ : ∃ c : k, θ₁ (unitVector F) = c • unitVector F :=
    ⟨_, eq_smul_unitVector F _⟩
  have he : unitVector F ≠ 0 := fun h => one_ne_zero (α := k)
    ((η_unitVector F).symm.trans ((congrArg _ h).trans (map_zero _)))
  have hc0 : c ≠ 0 := fun h => he (θ₁.map_eq_zero_iff.1 (hc.trans (by rw [h, zero_smul])))
  let φ := (ρ_ A).inv ≫ s ≫ (λ_ A).hom
  have hφ : ∀ x, (F.map φ).hom (θ x) = c • x := fun x => by
    simp only [φ, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, map_rightUnitor_inv]
    rw [hs, hc, map_smul, LinearMap.smul_apply, map_smul, map_leftUnitor_tensorImage]
  have hb : Function.Bijective (F.map φ).hom := by
    have h : ((F.map φ).hom : F.obj A → F.obj A) = fun z => c • θ.symm z :=
      funext fun z => by simpa using hφ (θ.symm z)
    exact h ▸ ((LinearEquiv.smulOfUnit (Units.mk0 c hc0)).bijective.comp θ.symm.bijective)
  have : IsIso (F.map φ) := (ConcreteCategory.isIso_iff_bijective _).2 hb
  have : IsIso φ := isIso_of_reflects_iso _ F
  exact ⟨c, hc0, asIso φ, hφ⟩

variable [Preadditive C] [Linear k C] [F.Linear k]

/-- **The exchange without the twists**: from the exchanges of `A`, `B` and of each with the unit,
all after twists, the exchange of `A` and `B` on cohomology. -/
theorem exists_swap_of_twisted_swaps {A B : C} (θA : F.obj A ≃ₗ[k] F.obj A)
    (θB : F.obj B ≃ₗ[k] F.obj B) (θ₁ θ₁' : F.obj (𝟙_ C) ≃ₗ[k] F.obj (𝟙_ C))
    (hA : ∃ s : A ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ A, ∀ x y, (F.map s).hom (tensorImage F A (𝟙_ C) (θA x) y) =
      tensorImage F (𝟙_ C) A (θ₁ y) x)
    (hB : ∃ s : B ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ B, ∀ x y, (F.map s).hom (tensorImage F B (𝟙_ C) (θB x) y) =
      tensorImage F (𝟙_ C) B (θ₁' y) x)
    (hAB : ∃ s : A ⊗ B ⟶ B ⊗ A, ∀ x y, (F.map s).hom (tensorImage F A B (θA x) y) =
      tensorImage F B A (θB y) x) :
    ∃ s : A ⊗ B ⟶ B ⊗ A, Functor.LaxMonoidal.μ F A B ≫ F.map s =
      (β_ (F.obj A) (F.obj B)).hom ≫ Functor.LaxMonoidal.μ F B A := by
  obtain ⟨sA, hsA⟩ := hA
  obtain ⟨sB, hsB⟩ := hB
  obtain ⟨c, hc, φ, hφ⟩ := exists_endo_of_twisted_swap F θA θ₁ sA hsA
  obtain ⟨d, hd, ψ, hψ⟩ := exists_endo_of_twisted_swap F θB θ₁' sB hsB
  obtain ⟨s, hs⟩ := hAB
  refine ⟨(c * d⁻¹) • (φ.inv ▷ B ≫ s ≫ ψ.hom ▷ A),
    ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_⟩
  change (F.map ((c * d⁻¹) • (φ.inv ▷ B ≫ s ≫ ψ.hom ▷ A))).hom (tensorImage F A B x y) =
    tensorImage F B A y x
  have hx : (F.map φ.inv).hom x = θA (c⁻¹ • x) := by
    conv_lhs => rw [← smul_inv_smul₀ hc x, ← hφ]
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((F.map_comp φ.hom φ.inv).symm.trans ((congrArg F.map φ.hom_inv_id).trans (F.map_id A))))
      _ :)
  simp only [F.map_smul, ModuleCat.hom_smul, LinearMap.smul_apply, Functor.map_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply, map_whiskerRight_tensorImage, hx, hs, hψ, map_smul,
    smul_smul]
  rw [show c * d⁻¹ * (c⁻¹ * d) = 1 by field_simp, one_smul]

end LanglandsSatake
