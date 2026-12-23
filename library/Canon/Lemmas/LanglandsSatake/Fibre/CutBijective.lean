/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# Bijectivity of the restriction to a cut

Let `A → G → C → A⟦1⟧` and `K → G' → C' → K⟦1⟧` be the triangles of localisation at a cut, with no
maps from `C` to `G'`, and let `η : A → G⟦1⟧` and `η' : K → G'⟦1⟧` be classes, as a logarithmic
class is, carried to each other up to sign by the maps `g : G → G'` over the maps `x : A → K`. The
class of the cut is `η` followed by the projection to `C⟦1⟧`. If restriction to the cut is
bijective on the maps from `A` to `K` and composing with the class of `A` is bijective, composing
with that of `K` is bijective.

## Main results

* `LanglandsSatake.bijective_comp_cut`
-/

open CategoryTheory Category Limits Pretriangulated

noncomputable section

namespace LanglandsSatake

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Restriction to a cut is bijective.** -/
theorem bijective_comp_cut {T T' : Triangle C} (hT : T ∈ distTriang C) (hT' : T' ∈ distTriang C)
    (η : T.obj₁ ⟶ T.obj₂⟦(1 : ℤ)⟧) (η' : T'.obj₁ ⟶ T'.obj₂⟦(1 : ℤ)⟧) (c : ℤˣ)
    (hη : ∀ x : T.obj₁ ⟶ T'.obj₁, ∃ g : T.obj₂ ⟶ T'.obj₂,
      T.mor₁ ≫ g = x ≫ T'.mor₁ ∧ x ≫ η' = c • (η ≫ g⟦(1 : ℤ)⟧' ))
    (hΓ : ∀ f : T.obj₃ ⟶ T'.obj₂, f = 0)
    (hres : Function.Bijective fun x : T.obj₁ ⟶ T'.obj₁ => T.mor₃ ≫ x⟦(1 : ℤ)⟧' )
    (hcut : Function.Bijective fun f : T.obj₃⟦(1 : ℤ)⟧ ⟶ T'.obj₃⟦(1 : ℤ)⟧ =>
      η ≫ T.mor₂⟦(1 : ℤ)⟧' ≫ f) :
    Function.Bijective fun x : T.obj₁ ⟶ T'.obj₁ => x ≫ η' ≫ T'.mor₂⟦(1 : ℤ)⟧' := by
  have huniq : Function.Injective fun γ : T.obj₃ ⟶ T'.obj₃ => γ ≫ T'.mor₃ := fun γ γ' h => by
    obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₃ T' hT' (γ - γ')
      (by rw [Preadditive.sub_comp]; exact sub_eq_zero.2 h)
    rwa [hΓ f, zero_comp, sub_eq_zero] at hf
  choose g hg hgη using hη
  choose γ hγ₂ hγ₃ using fun x : T.obj₁ ⟶ T'.obj₁ =>
    complete_distinguished_triangle_morphism T T' hT hT' x (g x) (hg x)
  have hγ : Function.Bijective γ := by
    refine ⟨fun x x' h => hres.1 ?_, fun f => ?_⟩
    · exact (hγ₃ x).trans ((congrArg (· ≫ T'.mor₃) h).trans (hγ₃ x').symm)
    · obtain ⟨x, hx⟩ := hres.2 (f ≫ T'.mor₃)
      exact ⟨x, huniq ((hγ₃ x).symm.trans hx)⟩
  have he : (fun x : T.obj₁ ⟶ T'.obj₁ => x ≫ η' ≫ T'.mor₂⟦(1 : ℤ)⟧' ) = (c • ·) ∘
      (fun f => η ≫ T.mor₂⟦(1 : ℤ)⟧' ≫ f) ∘ (shiftFunctor C (1 : ℤ)).map ∘ γ := funext fun x => by
    rw [← Category.assoc, hgη x, Units.smul_def, Preadditive.zsmul_comp, Category.assoc,
      ← Functor.map_comp, ← hγ₂ x, Functor.map_comp, ← Units.smul_def]
    rfl
  rw [he]
  exact (MulAction.bijective c).comp (hcut.comp
    (((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C (1 : ℤ))).homEquiv.bijective).comp hγ))

end LanglandsSatake

end
