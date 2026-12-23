import Canon.Lemmas.CategoryTheory.Monoidal.ProjectionFormula

/-!
# The projection formula with the dualisable factor on the right

For a strong monoidal functor `F : C ⥤ D` with right adjoint `G` the projection map
`G A ⊗ B ⟶ G (A ⊗ F B)` is invertible when `B` is the second member of an exact pairing. No
braiding is needed; this is the mirror image of `CategoryTheory.Adjunction.isIso_projectionMap`.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace IntegralTransform

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- Reassociating through a strong monoidal functor. -/
theorem map_reassociate (F : C ⥤ D) [F.Monoidal] (X Y Z : C) :
    δ F X Y ▷ F.obj Z ≫ (α_ _ _ _).hom ≫ F.obj X ◁ μ F Y Z =
      μ F (X ⊗ Y) Z ≫ F.map (α_ X Y Z).hom ≫ δ F X (Y ⊗ Z) := by
  rw [Functor.Monoidal.map_associator]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ,
    Category.comp_id]

variable {F : C ⥤ D} [F.Monoidal] {G : D ⥤ C} (adj : F ⊣ G)

/-- Composing with the projection map is, in adjoint terms, tensoring the counit with `F B`. -/
theorem comp_projectionMapRight {A : D} {B V : C} (x : V ⟶ G.obj A ⊗ B) :
    x ≫ adj.projectionMapRight A B =
      adj.homEquiv _ _ (F.map x ≫ δ F _ _ ≫ adj.counit.app A ▷ F.obj B) :=
  (adj.homEquiv_naturality_left x _).symm

/-- Projection formula for dualisable objects: the projection map is invertible when `B` is
the second member of an exact pairing. -/
theorem isIso_projectionMapRight (A : D) (B' B : C) [ExactPairing B' B] :
    IsIso (adj.projectionMapRight A B) := by
  let _ := Functor.Monoidal.mapExactPairing F B' B
  let e : ∀ V : C, (V ⟶ G.obj A ⊗ B) ≃ (V ⟶ G.obj (A ⊗ F.obj B)) := fun V =>
    (tensorRightHomEquiv V B' B _).symm.trans <| (adj.homEquiv _ _).symm.trans <|
      ((Functor.Monoidal.μIso F V B').symm.homFromEquiv).trans <|
      (tensorRightHomEquiv (F.obj V) (F.obj B') (F.obj B) A).trans (adj.homEquiv _ _)
  have he : ∀ V (x : V ⟶ G.obj A ⊗ B), e V x = x ≫ adj.projectionMapRight A B := by
    intro V x
    rw [comp_projectionMapRight]
    simp only [e, Equiv.trans_apply]
    congr 1
    apply (tensorRightHomEquiv (F.obj V) (F.obj B') (F.obj B) A).symm.injective
    rw [Equiv.symm_apply_apply]
    simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk, Iso.homFromEquiv_apply, Iso.symm_inv,
      Functor.Monoidal.μIso_hom, adj.homEquiv_counit]
    simp only [F.map_comp, comp_whiskerRight, Category.assoc]
    dsimp only [Functor.id_obj, Functor.comp_obj]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
      rightUnitor_naturality, ← μ_natural_left_assoc]
    congr 1
    change _ = δ F _ _ ▷ _ ≫ (α_ _ _ _).hom ≫
      F.obj _ ◁ (μ F B B' ≫ F.map (ε_ B' B) ≫ η F) ≫ (ρ_ _).hom ≫ _
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% map_reassociate F, δ_natural_right_assoc,
      Functor.Monoidal.map_rightUnitor]
    simp only [Category.assoc]
  obtain ⟨q, hq⟩ := (e _).surjective (𝟙 (G.obj (A ⊗ F.obj B)))
  rw [he] at hq
  exact ⟨q, (e (G.obj A ⊗ B)).injective (by rw [he, he, Category.assoc, hq]; simp), hq⟩

end IntegralTransform
