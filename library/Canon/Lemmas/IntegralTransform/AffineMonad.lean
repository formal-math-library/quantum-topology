import Canon.Lemmas.CategoryTheory.Monoidal.ProjectionFormula

/-!
# The monad of a monoidal adjunction is tensoring with the direct image of the unit

Let `F ⊣ G` have a strong monoidal left adjoint. The maps `G 𝟙 ⊗ B ⟶ G (F B)` given by the
projection map commute with the units and multiplications, for the algebra structure of `G 𝟙`
as the image of the unit. So when the projection formula holds they identify the monad of the
adjunction with tensoring by that algebra: this is how sheaves on a scheme affine over a base
are modules over the direct image of the structure sheaf.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace IntegralTransform.AffineMonad

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal] {G : D ⥤ C} (adj : F ⊣ G)

/-- The comparison from tensoring with `G 𝟙` to the monad of the adjunction. -/
def comparison (B : C) : G.obj (𝟙_ D) ⊗ B ⟶ G.obj (F.obj B) :=
  adj.projectionMapRight (𝟙_ D) B ≫ G.map (λ_ (F.obj B)).hom

/-- The comparison in adjoint terms. -/
theorem comp_comparison {V B : C} (x : V ⟶ G.obj (𝟙_ D) ⊗ B) :
    x ≫ comparison adj B = adj.homEquiv _ _
      (F.map x ≫ δ F _ _ ≫ adj.counit.app (𝟙_ D) ▷ F.obj B ≫ (λ_ (F.obj B)).hom) := by
  rw [comparison, Adjunction.projectionMapRight, ← adj.homEquiv_naturality_right,
    ← adj.homEquiv_naturality_left]
  simp only [Category.assoc]

/-- The comparison is natural. -/
theorem comparison_naturality {B B' : C} (g : B ⟶ B') :
    G.obj (𝟙_ D) ◁ g ≫ comparison adj B' = comparison adj B ≫ G.map (F.map g) := by
  rw [comp_comparison, comparison, Adjunction.projectionMapRight,
    ← adj.homEquiv_naturality_right, ← adj.homEquiv_naturality_right]
  congr 1
  simp only [Category.assoc]
  dsimp only [Functor.id_obj, Functor.comp_obj]
  rw [← δ_natural_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]

variable [G.LaxMonoidal] [adj.IsMonoidal]

/-- The comparison carries the unit of the algebra `G 𝟙` to the unit of the adjunction. -/
theorem comparison_unit (B : C) :
    (λ_ B).inv ≫ ε G ▷ B ≫ comparison adj B = adj.unit.app B := by
  rw [← Category.assoc, comp_comparison, ← adj.homEquiv_id]
  congr 1
  have h : F.map (ε G) ≫ adj.counit.app (𝟙_ D) = η F := adj.map_ε_comp_counit_app_unit
  simp only [F.map_comp, Category.assoc]
  rw [← δ_natural_left_assoc, ← comp_whiskerRight_assoc, h]
  simp

/-- The comparison carries the multiplication of the algebra `G 𝟙` to that of the monad. -/
theorem comparison_mul (B : C) :
    G.obj (𝟙_ D) ◁ comparison adj B ≫ comparison adj (G.obj (F.obj B)) ≫
        G.map (adj.counit.app (F.obj B)) =
      (α_ _ _ _).inv ≫ (μ G (𝟙_ D) (𝟙_ D) ≫ G.map (λ_ (𝟙_ D)).hom) ▷ B ≫ comparison adj B := by
  rw [← Category.assoc (G.obj (𝟙_ D) ◁ _), comp_comparison, ← Category.assoc (α_ _ _ _).inv,
    comp_comparison, ← adj.homEquiv_naturality_right]
  congr 1
  have h₁ : F.map (comparison adj B) ≫ adj.counit.app (F.obj B) =
      δ F _ _ ≫ adj.counit.app (𝟙_ D) ▷ F.obj B ≫ (λ_ (F.obj B)).hom := by
    have h : comparison adj B = adj.homEquiv _ _
        (δ F _ _ ≫ adj.counit.app (𝟙_ D) ▷ F.obj B ≫ (λ_ (F.obj B)).hom) := by
      rw [comparison, Adjunction.projectionMapRight, ← adj.homEquiv_naturality_right,
        Category.assoc]
    rw [h]
    exact (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  have h₂ : F.map (μ G (𝟙_ D) (𝟙_ D) ≫ G.map (λ_ (𝟙_ D)).hom) ≫ adj.counit.app (𝟙_ D) =
      δ F _ _ ≫ (adj.counit.app (𝟙_ D) ⊗ₘ adj.counit.app (𝟙_ D)) ≫ (λ_ (𝟙_ D)).hom := by
    rw [F.map_comp, Category.assoc]
    refine (congrArg (F.map (μ G (𝟙_ D) (𝟙_ D)) ≫ ·) (adj.counit_naturality (λ_ (𝟙_ D)).hom)).trans ?_
    exact (reassoc_of% adj.map_μ_comp_counit_app_tensor (𝟙_ D) (𝟙_ D)) _
  simp only [F.map_comp, Category.assoc] at h₂ ⊢
  dsimp only [Functor.id_obj, Functor.comp_obj] at h₁ h₂ ⊢
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, ← δ_natural_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, h₁, ← δ_natural_left_assoc,
    ← comp_whiskerRight_assoc (F.map (μ G _ _ ≫ _))]
  simp only [F.map_comp, Category.assoc]
  rw [h₂, Functor.Monoidal.map_associator_inv]
  simp only [Category.assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    tensorHom_def', Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerRight_μ_δ_assoc]
  rw [whisker_exchange_assoc]
  monoidal

end IntegralTransform.AffineMonad
