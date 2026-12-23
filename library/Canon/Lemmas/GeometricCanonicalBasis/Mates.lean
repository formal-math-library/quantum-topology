import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Mates of composed squares

Let `L' ⊣ R'` and `L ⊣ R` be adjunctions. A natural transformation `R' ⋙ G ⟶ H ⋙ R` has a mate
`G ⋙ L ⟶ L' ⋙ H`. We compute the mates of squares that are composed of two squares, next to each
other and on top of each other.
-/

namespace ComparisonTheorems.GeometricCanonicalBasis

open CategoryTheory

variable {A A' A'' B B' B'' C C' : Type*} [Category* A] [Category* A'] [Category* A'']
  [Category* B] [Category* B'] [Category* B''] [Category* C] [Category* C']

/-- The mate `G ⋙ L ⟶ L' ⋙ H` of a transformation `R' ⋙ G ⟶ H ⋙ R`. -/
def mate {L' : A ⥤ A'} {R' : A' ⥤ A} {L : B ⥤ B'} {R : B' ⥤ B} (adj' : L' ⊣ R') (adj : L ⊣ R)
    {G : A ⥤ B} {H : A' ⥤ B'} (σ : R' ⋙ G ⟶ H ⋙ R) : G ⋙ L ⟶ L' ⋙ H :=
  (mateEquiv adj' adj).symm σ

/-- The mate of a transformation is determined by its composition with the unit. -/
theorem unit_app_comp_map_mate_app {L' : A ⥤ A'} {R' : A' ⥤ A} {L : B ⥤ B'} {R : B' ⥤ B}
    (adj' : L' ⊣ R') (adj : L ⊣ R) {G : A ⥤ B} {H : A' ⥤ B'} (σ : R' ⋙ G ⟶ H ⋙ R) (K : A) :
    adj.unit.app (G.obj K) ≫ R.map ((mate adj' adj σ).app K) =
      G.map (adj'.unit.app K) ≫ σ.app (L'.obj K) :=
  (unit_mateEquiv_symm adj' adj (.mk _ _ _ _ σ) K).symm

/-- The mate of two squares next to each other. -/
theorem mate_comp {L₁ : A ⥤ A'} {R₁ : A' ⥤ A} {L₂ : B ⥤ B'} {R₂ : B' ⥤ B} {L₃ : C ⥤ C'}
    {R₃ : C' ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃) {F : A ⥤ B} {G : B ⥤ C}
    {H : A ⥤ C} {F' : A' ⥤ B'} {G' : B' ⥤ C'} {H' : A' ⥤ C'} {c : F ⋙ G ⟶ H} {c' : F' ⋙ G' ⟶ H'}
    {σ : R₁ ⋙ F ⟶ F' ⋙ R₂} {τ : R₂ ⋙ G ⟶ G' ⋙ R₃} {ρ : R₁ ⋙ H ⟶ H' ⋙ R₃}
    (h : ∀ K, G.map (σ.app K) ≫ τ.app (F'.obj K) ≫ R₃.map (c'.app K) =
      c.app (R₁.obj K) ≫ ρ.app K) (K : A) :
    L₃.map (c.app K) ≫ (mate adj₁ adj₃ ρ).app K =
      (mate adj₂ adj₃ τ).app (F.obj K) ≫ G'.map ((mate adj₁ adj₂ σ).app K) ≫
        c'.app (L₁.obj K) := by
  apply (adj₃.homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit, Functor.map_comp]
  have h₁ := unit_app_comp_map_mate_app adj₁ adj₃ ρ K
  have h₂ := unit_app_comp_map_mate_app adj₂ adj₃ τ (F.obj K)
  have h₃ := congrArg G.map (unit_app_comp_map_mate_app adj₁ adj₂ σ K)
  have h₄ := adj₃.unit.naturality (c.app K)
  have h₅ := τ.naturality ((mate adj₁ adj₂ σ).app K)
  have h₆ := c.naturality (adj₁.unit.app K)
  have h₇ := h (L₁.obj K)
  simp only [Functor.comp_obj, Functor.comp_map, Functor.map_comp, Functor.id_obj,
    Functor.id_map] at *
  rw [← reassoc_of% h₄, h₁, reassoc_of% h₂, ← reassoc_of% h₅, reassoc_of% h₃, h₇, reassoc_of% h₆]

/-- The mate of two squares on top of each other. -/
theorem mate_trans {L₁ : A ⥤ A'} {R₁ : A' ⥤ A} {L₂ : A' ⥤ A''} {R₂ : A'' ⥤ A'} {L : A ⥤ A''}
    {R : A'' ⥤ A} {M₁ : B ⥤ B'} {S₁ : B' ⥤ B} {M₂ : B' ⥤ B''} {S₂ : B'' ⥤ B'} {M : B ⥤ B''}
    {S : B'' ⥤ B} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj : L ⊣ R) (adj₁' : M₁ ⊣ S₁)
    (adj₂' : M₂ ⊣ S₂) (adj' : M ⊣ S) {G : A ⥤ B} {G' : A' ⥤ B'} {G'' : A'' ⥤ B''}
    {c : R₂ ⋙ R₁ ⟶ R} {c' : S₂ ⋙ S₁ ⟶ S} {σ : R₁ ⋙ G ⟶ G' ⋙ S₁} {τ : R₂ ⋙ G' ⟶ G'' ⋙ S₂}
    {ρ : R ⋙ G ⟶ G'' ⋙ S}
    (h : ∀ K, σ.app (R₂.obj K) ≫ S₁.map (τ.app K) ≫ c'.app (G''.obj K) =
      G.map (c.app K) ≫ ρ.app K) (K : A) :
    (mate adj adj' ρ).app K ≫ G''.map (((conjugateEquiv (adj₁.comp adj₂) adj).symm c).app K) =
      ((conjugateEquiv (adj₁'.comp adj₂') adj').symm c').app (G.obj K) ≫
        M₂.map ((mate adj₁ adj₁' σ).app K) ≫ (mate adj₂ adj₂' τ).app (L₁.obj K) := by
  apply (adj'.homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit, Functor.map_comp]
  have h₁ := unit_app_comp_map_mate_app adj adj' ρ K
  have h₂ := unit_app_comp_map_mate_app adj₁ adj₁' σ K
  have h₃ := congrArg S₁.map (unit_app_comp_map_mate_app adj₂ adj₂' τ (L₁.obj K))
  have h₄ := congrArg G.map (unit_conjugateEquiv_symm (adj₁.comp adj₂) adj c K)
  have h₅ := unit_conjugateEquiv_symm (adj₁'.comp adj₂') adj' c' (G.obj K)
  have h₆ := ρ.naturality (((conjugateEquiv (adj₁.comp adj₂) adj).symm c).app K)
  have h₇ := c'.naturality
    (M₂.map ((mate adj₁ adj₁' σ).app K) ≫ (mate adj₂ adj₂' τ).app (L₁.obj K))
  have h₈ := congrArg S₁.map (adj₂'.unit.naturality ((mate adj₁ adj₁' σ).app K))
  have h₉ := σ.naturality (adj₂.unit.app (L₁.obj K))
  have h₀ := h (L₂.obj (L₁.obj K))
  simp only [Functor.comp_obj, Functor.comp_map, Functor.map_comp, Functor.id_obj,
    Functor.id_map, Adjunction.comp_unit_app, Category.assoc] at *
  rw [reassoc_of% h₁, ← h₆, ← reassoc_of% h₄, ← reassoc_of% h₅, ← h₇, ← reassoc_of% h₈,
    reassoc_of% h₂, reassoc_of% h₃, ← reassoc_of% h₉, h₀]

end ComparisonTheorems.GeometricCanonicalBasis
