import Mathlib.CategoryTheory.FiberedCategory.HomLift

/-!
# Universal arrows over maps of a base

For functors `P : C ⥤ D`, `P' : C' ⥤ D` and `R : C' ⥤ C` over `D`, an arrow `θ : x ⟶ R y` over
`φ` is universal over a map `ψ` out of the image of `y` when the arrows out of `x` to values of
`R` over `φ ≫ ψ` are those out of `y` over `ψ` composed with it.  Universal arrows compose.

## Main definitions and results

* `LanglandsSpectral.IsUniversalOver`
* `LanglandsSpectral.IsUniversalOver.comp`
* `LanglandsSpectral.IsUniversalOver.map_iff`
-/

namespace LanglandsSpectral

open CategoryTheory

variable {C C' C'' D : Type*} [Category* C] [Category* C'] [Category* C''] [Category* D]

/-- An arrow to a value of `R` is *universal over* `ψ` if every arrow over `φ ≫ ψ` to a value of
`R` is uniquely its composite with the value of an arrow over `ψ`. -/
def IsUniversalOver (P : C ⥤ D) (P' : C' ⥤ D) (R : C' ⥤ C) {a b c : D} (φ : a ⟶ b) (ψ : b ⟶ c)
    {x : C} {y : C'} (θ : x ⟶ R.obj y) : Prop :=
  ∀ ⦃W : C'⦄ (g : x ⟶ R.obj W), P.IsHomLift (φ ≫ ψ) g →
    ∃! f : y ⟶ W, P'.IsHomLift ψ f ∧ θ ≫ R.map f = g

variable {P : C ⥤ D} {P' : C' ⥤ D} {P'' : C'' ⥤ D} {R : C' ⥤ C} {T : C'' ⥤ C'}
  {a b c d : D} {φ : a ⟶ b} {ψ : b ⟶ c} {χ : c ⟶ d} {x : C} {y : C'} {z : C''}
  {θ : x ⟶ R.obj y} {η : y ⟶ T.obj z}

/-- **Universal arrows compose.** -/
theorem IsUniversalOver.comp (hθ : IsUniversalOver P P' R φ (ψ ≫ χ) θ)
    (hη : IsUniversalOver P' P'' T ψ χ η) (hψ : P'.IsHomLift ψ η) (hT : T ⋙ P' = P'') :
    IsUniversalOver P P'' (T ⋙ R) (φ ≫ ψ) χ (θ ≫ R.map η) := by
  subst hT
  intro W g hg
  rw [Category.assoc] at hg
  obtain ⟨f₁, ⟨hf₁, e₁⟩, huniq₁⟩ := hθ g hg
  obtain ⟨f, ⟨hf, e⟩, huniq⟩ := hη f₁ hf₁
  refine ⟨f, ⟨hf, ?_⟩, fun f' ⟨hf', e'⟩ => huniq f' ⟨hf', huniq₁ _ ⟨?_, ?_⟩⟩⟩
  · rw [Category.assoc, Functor.comp_map, ← R.map_comp, e, e₁]
  · have : P'.IsHomLift χ (T.map f') := by
      have := hf'
      subst_hom_lift (T ⋙ P') χ f'
      exact IsHomLift.map P' (T.map f')
    infer_instance
  · rw [R.map_comp, ← Category.assoc]
    exact e'

variable {C₁ : Type*} [Category* C₁] {P₁ : C₁ ⥤ D} {E : C₁ ⥤ C} {R₁ : C' ⥤ C₁} {x₁ : C₁}
  {θ₁ : x₁ ⟶ R₁.obj y}

/-- A fully faithful functor over the base keeps and reflects universality. -/
theorem IsUniversalOver.map_iff [E.Full] [E.Faithful] (hE : E ⋙ P = P₁) :
    IsUniversalOver P P' (R₁ ⋙ E) φ ψ (E.map θ₁) ↔ IsUniversalOver P₁ P' R₁ φ ψ θ₁ := by
  subst hE
  refine ⟨fun h W g hg => ?_, fun h W g hg => ?_⟩
  · have : P.IsHomLift (φ ≫ ψ) (E.map g) :=
      IsHomLift.of_fac P _ _ (IsHomLift.domain_eq (E ⋙ P) (φ ≫ ψ) g)
        (IsHomLift.codomain_eq (E ⋙ P) (φ ≫ ψ) g) (IsHomLift.fac (E ⋙ P) (φ ≫ ψ) g)
    obtain ⟨f, ⟨hf, e⟩, huniq⟩ := h (E.map g) this
    refine ⟨f, ⟨hf, E.map_injective ?_⟩, fun f' hf' => huniq f' ⟨hf'.1, ?_⟩⟩
    · rw [E.map_comp]
      exact e
    · rw [Functor.comp_map, ← E.map_comp, hf'.2]
  · obtain ⟨g, rfl⟩ := E.map_surjective g
    have : (E ⋙ P).IsHomLift (φ ≫ ψ) g :=
      IsHomLift.of_fac (E ⋙ P) _ _ (IsHomLift.domain_eq P (φ ≫ ψ) (E.map g))
        (IsHomLift.codomain_eq P (φ ≫ ψ) (E.map g)) (IsHomLift.fac P (φ ≫ ψ) (E.map g))
    obtain ⟨f, ⟨hf, e⟩, huniq⟩ := h g this
    refine ⟨f, ⟨hf, ?_⟩, fun f' hf' => huniq f' ⟨hf'.1, E.map_injective ?_⟩⟩
    · rw [Functor.comp_map, ← E.map_comp, e]
    · rw [E.map_comp]
      exact hf'.2

end LanglandsSpectral
