import Canon.Lemmas.GeometricCanonicalBasis.Mates
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Morphisms that are not killed by a composition, and base change
-/

namespace ComparisonTheorems.GeometricCanonicalBasis

open CategoryTheory Limits

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : B ⥤ B'} {R₂ : B' ⥤ B} {L₃ : A ⥤ A'} {R₃ : A' ⥤ A}
  {L₄ : A' ⥤ B'} {R₄ : B' ⥤ A'} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃) (adj₄ : L₄ ⊣ R₄)

/-- The mate of a square of right adjoints and its conjugate. -/
theorem homEquiv_conjugate_comp_map (σ : R₂ ⋙ R₁ ⟶ R₄ ⋙ R₃) {M : A} {N : B} (g : L₁.obj M ⟶ N) :
    adj₄.homEquiv _ _ (((conjugateEquiv (adj₁.comp adj₂) (adj₃.comp adj₄)).symm σ).app M ≫
      L₂.map g) = L₃.map (adj₁.homEquiv _ _ g) ≫ (mate adj₂ adj₃ σ).app N := by
  apply (adj₃.homEquiv _ _).injective
  have h₁ := unit_conjugateEquiv_symm (adj₁.comp adj₂) (adj₃.comp adj₄) σ M
  have h₂ := unit_app_comp_map_mate_app adj₂ adj₃ σ N
  have h₃ := σ.naturality (L₂.map g)
  have h₄ := congrArg R₁.map (adj₂.unit.naturality g)
  have h₅ := adj₃.unit.naturality (adj₁.unit.app M ≫ R₁.map g)
  simp only [Adjunction.homEquiv_unit, Functor.comp_obj, Functor.comp_map, Functor.map_comp,
    Functor.id_obj, Functor.id_map, Adjunction.comp_unit_app, Category.assoc] at *
  rw [← reassoc_of% h₁, ← h₃, ← reassoc_of% h₄, ← reassoc_of% h₅, h₂]

include adj₂ in
/-- Let `η : K ⟶ L₃ M` be a morphism such that no nonzero morphism `g : M ⟶ R₁ N` satisfies
`η ≫ L₃ g = 0`. If the base change map `L₃ (R₁ N) ⟶ R₄ (L₂ N)` is a monomorphism, then the morphism
`L₄ K ⟶ L₂ (L₁ M)` that `η` defines has the same property for morphisms `L₁ M ⟶ N`. -/
theorem eq_zero_of_conjugate_comp_map [HasZeroMorphisms A] [HasZeroMorphisms B]
    [HasZeroMorphisms A'] [HasZeroMorphisms B'] (σ : R₂ ⋙ R₁ ⟶ R₄ ⋙ R₃) {M : A} {N : B}
    [Mono ((mate adj₂ adj₃ σ).app N)] {K : A'} {η : K ⟶ L₃.obj M}
    (hη : ∀ g : M ⟶ R₁.obj N, η ≫ L₃.map g = 0 → g = 0) {g : L₁.obj M ⟶ N}
    (hg : L₄.map η ≫ ((conjugateEquiv (adj₁.comp adj₂) (adj₃.comp adj₄)).symm σ).app M ≫
      L₂.map g = 0) : g = 0 := by
  have := adj₁.isRightAdjoint
  have := adj₄.isRightAdjoint
  have h : adj₁.homEquiv _ _ g = 0 := hη _ <| by
    rw [← cancel_mono ((mate adj₂ adj₃ σ).app N), Category.assoc,
      ← homEquiv_conjugate_comp_map adj₁ adj₂ adj₃ adj₄, ← adj₄.homEquiv_naturality_left, hg,
      adj₄.homEquiv_unit, R₄.map_zero, comp_zero, zero_comp]
  refine (adj₁.homEquiv _ _).injective (h.trans ?_)
  rw [adj₁.homEquiv_unit, R₁.map_zero, comp_zero]

end ComparisonTheorems.GeometricCanonicalBasis
