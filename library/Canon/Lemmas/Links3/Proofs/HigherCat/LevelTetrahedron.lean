/-
Tetrahedra of level diagrams are the tetrahedra of a bicategory.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.StringCells
import Canon.Published3.HigherCat.NerveTetrahedron

/-!
# Tetrahedra of level diagrams

The level diagrams of the model of the Morita 3-category, their morphisms and the icons between them
form a bicategory. The condition of that model on four triangles of level diagrams is the condition
of the nerve of this bicategory.

## Main results

* `Published3.Links.LevelTetrahedron.levelBicategory`: the bicategory of level diagrams.
* `Published3.Links.LevelTetrahedron.isTetrahedron_iff`: both notions of a tetrahedron agree.
-/

open CategoryTheory

namespace Published3.Links.LevelTetrahedron

open Canon Canon.LevelHom

variable {k : Type} [Field k] {m : ℕ} {P : Type} [Preorder P]

/-- The **bicategory of level diagrams**: its 2-morphisms are the icons, and composition is
associative and unital up to icons with identity components. -/
instance levelBicategory : Bicategory (LevelData k m P) where
  Hom := LevelHom
  id := LevelHom.id
  comp := LevelHom.comp
  whiskerLeft F _ _ η := hcomp (𝟙 F) η
  whiskerRight η G := hcomp η (𝟙 G)
  associator := assocIso
  leftUnitor := idCompIso
  rightUnitor := compIdIso
  whiskerLeft_id F G := hcomp_id F G
  whiskerLeft_comp F _ _ _ η θ := by rw [hcomp_comp, Category.comp_id]
  id_whiskerLeft {_ _ F G} η := by
    refine hom_ext_cell fun S i j h X ↦ ?_
    change Icon.cellApp η S h X ≫ ((G.hom S).app i j h).map (𝟙 _) =
      𝟙 _ ≫ Icon.cellApp η S h X ≫ 𝟙 _
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  comp_whiskerLeft F G H H' η := by
    refine hom_ext_cell fun S i j h X ↦ ?_
    change Icon.cellApp η S h _ ≫ ((H'.hom S).app i j h).map (𝟙 _) =
      𝟙 _ ≫ ((Icon.cellApp η S h _ ≫ ((H'.hom S).app i j h).map (𝟙 _)) ≫
        ((H'.hom S).app i j h).map (((G.hom S).app i j h).map (𝟙 _))) ≫ 𝟙 _
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  id_whiskerRight F G := hcomp_id F G
  comp_whiskerRight η θ G := by rw [hcomp_comp, Category.comp_id]
  whiskerRight_id η := by
    refine hom_ext_cell fun S i j h X ↦ ?_
    change 𝟙 _ ≫ Icon.cellApp η S h X = 𝟙 _ ≫ Icon.cellApp η S h X ≫ 𝟙 _
    rw [Category.comp_id]
  whiskerRight_comp η G H := by
    refine hom_ext_cell fun S i j h X ↦ ?_
    change 𝟙 _ ≫ ((H.hom S).app i j h).map (((G.hom S).app i j h).map (Icon.cellApp η S h X)) =
      𝟙 _ ≫ (𝟙 _ ≫ ((H.hom S).app i j h).map
        (𝟙 _ ≫ ((G.hom S).app i j h).map (Icon.cellApp η S h X))) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
  whisker_assoc F G G' η H := by
    refine hom_ext_cell fun S i j h X ↦ ?_
    change 𝟙 _ ≫ ((H.hom S).app i j h).map
        (Icon.cellApp η S h _ ≫ ((G'.hom S).app i j h).map (𝟙 _)) =
      𝟙 _ ≫ ((𝟙 _ ≫ ((H.hom S).app i j h).map (Icon.cellApp η S h _)) ≫
        ((H.hom S).app i j h).map (((G'.hom S).app i j h).map (𝟙 _))) ≫ 𝟙 _
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  whisker_exchange η θ := by
    rw [hcomp_comp, hcomp_comp, Category.comp_id, Category.id_comp, Category.comp_id,
      Category.id_comp]
  pentagon F G H K := by
    refine hom_ext_cell fun S i j h X ↦ ?_
    change (𝟙 _ ≫ ((K.hom S).app i j h).map (𝟙 _)) ≫ 𝟙 _ ≫ 𝟙 _ ≫
      ((K.hom S).app i j h).map (((H.hom S).app i j h).map (((G.hom S).app i j h).map (𝟙 _))) =
        𝟙 _ ≫ 𝟙 _
    simp only [CategoryTheory.Functor.map_id, Category.comp_id]
  triangle F G := by
    refine hom_ext_cell fun S i j h X ↦ ?_
    change 𝟙 _ ≫ 𝟙 _ ≫ ((G.hom S).app i j h).map (𝟙 _) = 𝟙 _ ≫ ((G.hom S).app i j h).map (𝟙 _)
    rw [Category.id_comp]

/-- Four triangles of level diagrams form a tetrahedron exactly when they bound a tetrahedron in the
nerve of the bicategory of level diagrams. -/
theorem isTetrahedron_iff {W : Fin 4 → LevelData k m P} {F : LevelHom (W 0) (W 1)}
    {G : LevelHom (W 1) (W 2)} {K : LevelHom (W 2) (W 3)} {H : LevelHom (W 0) (W 2)}
    {J : LevelHom (W 1) (W 3)} {M : LevelHom (W 0) (W 3)} (τ₃ : F.comp G ≅ H) (τ₁ : H.comp K ≅ M)
    (τ₂ : F.comp J ≅ M) (τ₀ : G.comp K ≅ J) :
    LevelString.IsTetrahedron τ₃ τ₁ τ₂ τ₀ ↔
      DuskinNerve.IsTetrahedron (B := LevelData k m P) (f₀₁ := F) (f₁₂ := G) (f₂₃ := K) (f₀₂ := H)
        (f₁₃ := J) (f₀₃ := M) τ₃.hom τ₀.hom τ₁.hom τ₂.hom := by
  have e : ∀ (S : Fin m → Bool) {i j : P} (h : i ≤ j) (X : ((W 0).collage S).Cell i j h),
      Icon.cellApp (hcomp τ₃.hom (𝟙 K) ≫ τ₁.hom) S h X =
          ((K.hom S).app i j h).map (Icon.cellApp τ₃.hom S h X) ≫ Icon.cellApp τ₁.hom S h X ∧
        Icon.cellApp ((assocIso F G K).hom ≫ hcomp (𝟙 F) τ₀.hom ≫ τ₂.hom) S h X =
          Icon.cellApp τ₀.hom S h (((F.hom S).app i j h).obj X) ≫ Icon.cellApp τ₂.hom S h X := by
    intro S i j h X
    constructor
    · change (𝟙 _ ≫ ((K.hom S).app i j h).map (Icon.cellApp τ₃.hom S h X)) ≫
        Icon.cellApp τ₁.hom S h X = _
      rw [Category.id_comp]
    · change 𝟙 _ ≫ (Icon.cellApp τ₀.hom S h _ ≫ ((J.hom S).app i j h).map (𝟙 _)) ≫
        Icon.cellApp τ₂.hom S h X = _
      rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  constructor
  · intro w
    exact hom_ext_cell fun S i j h X ↦ (e S h X).1.trans ((w S h X).trans (e S h X).2.symm)
  · intro w S i j h X
    exact (e S h X).1.symm.trans ((congrArg (Icon.cellApp · S h X) w).trans (e S h X).2)

end Published3.Links.LevelTetrahedron
