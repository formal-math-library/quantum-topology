import Canon.Lemmas.LatticeConjectures.Modular.Matching
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Words and cups under a monoidal functor

A monoidal functor that carries the objects of the points to given objects carries the object of
a word to that of the word, and the cups of a noncrossing matching to the cups of the images.

## Main definitions

* `LatticeConjectures.Modular.mapWordIso`: the object of a word under a monoidal functor.

## Main results

* `LatticeConjectures.Modular.IsCups.map_functor`: cups go to cups.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v v' u u'

noncomputable section

namespace LatticeConjectures.Modular

variable {α : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'}
  [Category.{v'} D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] {obj : α → C} {obj' : α → D}
  (e : ∀ a, F.obj (obj a) ≅ obj' a)

/-- The image of the object of a word is the word of the images. -/
def mapWordIso : ∀ l : List α, F.obj (wordObj obj l) ≅ wordObj obj' l
  | [] => (Functor.Monoidal.εIso F).symm
  | a :: l => (Functor.Monoidal.μIso F _ _).symm ≪≫ (e a ⊗ᵢ mapWordIso l)

/-- The image of a word with a first point is read point by point. -/
theorem mapWordIso_cons_hom (a : α) (l : List α) :
    (mapWordIso F e (a :: l)).hom =
      δ F (obj a) (wordObj obj l) ≫ ((e a).hom ⊗ₘ (mapWordIso F e l).hom) :=
  rfl

/-- Reading the images point by point respects concatenation. -/
theorem mapWordIso_append : ∀ l₁ l₂ : List α,
    F.map (appendIso obj l₁ l₂).inv ≫ (mapWordIso F e (l₁ ++ l₂)).hom =
      δ F _ _ ≫ ((mapWordIso F e l₁).hom ⊗ₘ (mapWordIso F e l₂).hom) ≫
        (appendIso obj' l₁ l₂).inv
  | [], l₂ => by
    rw [appendIso_nil_inv, appendIso_nil_inv, tensorHom_def_assoc]
    erw [leftUnitor_naturality]
    erw [Functor.Monoidal.map_leftUnitor, Category.assoc, Category.assoc]
    rfl
  | a :: l₁, l₂ => by
    change F.map _ ≫ (mapWordIso F e (a :: (l₁ ++ l₂))).hom = _
    rw [appendIso_cons_inv, appendIso_cons_inv, mapWordIso_cons_hom, mapWordIso_cons_hom,
      F.map_comp, Category.assoc, ← Functor.OplaxMonoidal.δ_natural_right_assoc,
      ← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, mapWordIso_append l₁ l₂,
      show (e a).hom ⊗ₘ δ F (wordObj obj l₁) (wordObj obj l₂) ≫
          ((mapWordIso F e l₁).hom ⊗ₘ (mapWordIso F e l₂).hom) ≫ (appendIso obj' l₁ l₂).inv =
        F.obj (obj a) ◁ δ F (wordObj obj l₁) (wordObj obj l₂) ≫
          ((e a).hom ⊗ₘ (mapWordIso F e l₁).hom ⊗ₘ (mapWordIso F e l₂).hom) ≫
            obj' a ◁ (appendIso obj' l₁ l₂).inv by
        rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
          tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
          Category.comp_id],
      Functor.Monoidal.map_associator]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc,
      ← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]
    rw [← associator_naturality_assoc, ← MonoidalCategory.tensorHom_id,
      tensorHom_comp_tensorHom_assoc, Category.id_comp]
    rfl

variable {σ : α → α} {cup : ∀ a, 𝟙_ C ⟶ obj a ⊗ obj (σ a)}
  {cup' : ∀ a, 𝟙_ D ⟶ obj' a ⊗ obj' (σ a)}

/-- A prefix goes to the prefix of the image. -/
theorem map_prefixWith {l₁ : List α} (f : 𝟙_ C ⟶ wordObj obj l₁) (l₂ : List α) :
    F.map (prefixWith f l₂) ≫ (mapWordIso F e (l₁ ++ l₂)).hom =
      (mapWordIso F e l₂).hom ≫
        prefixWith (ε F ≫ F.map f ≫ (mapWordIso F e l₁).hom) l₂ := by
  rw [prefixWith, prefixWith, F.map_comp, F.map_comp, Category.assoc, Category.assoc,
    mapWordIso_append, Functor.Monoidal.map_leftUnitor_inv, Category.assoc, Category.assoc,
    ← Functor.LaxMonoidal.μ_natural_left_assoc, Functor.Monoidal.μ_δ_assoc,
    leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  simp only [comp_whiskerRight, Category.assoc, tensorHom_def]

/-- The image of the cups of a noncrossing matching is the cups of the images. -/
theorem IsCups.map_functor (hcup : ∀ a, ε F ≫ F.map (cup a) ≫ δ F (obj a) (obj (σ a)) ≫
      ((e a).hom ⊗ₘ (e (σ a)).hom) = cup' a)
    {l : List α} {f : 𝟙_ C ⟶ wordObj obj l} (hf : IsCups σ cup l f) :
    IsCups σ cup' l (ε F ≫ F.map f ≫ (mapWordIso F e l).hom) := by
  induction hf with
  | nil =>
    rw [F.map_id, Category.id_comp]
    exact (Functor.Monoidal.ε_η F).symm ▸ IsCups.nil
  | arch a _ _ ihf ihg =>
    rename_i l₁ l₂ f g _ _
    have h : ε F ≫ F.map (archHom σ cup a f g) ≫
        (mapWordIso F e (a :: (l₁ ++ σ a :: l₂))).hom =
        archHom σ cup' a (ε F ≫ F.map f ≫ (mapWordIso F e l₁).hom)
          (ε F ≫ F.map g ≫ (mapWordIso F e l₂).hom) := by
      rw [archHom, archHom, mapWordIso_cons_hom, F.map_comp, Category.assoc,
        ← Functor.OplaxMonoidal.δ_natural_right_assoc, ← MonoidalCategory.id_tensorHom,
        tensorHom_comp_tensorHom, Category.id_comp, F.map_comp, F.map_comp, Category.assoc,
        Category.assoc, map_prefixWith, mapWordIso_cons_hom, Category.assoc,
        ← Functor.OplaxMonoidal.δ_natural_right_assoc, Functor.Monoidal.map_rightUnitor_inv,
        Category.assoc, Category.assoc, Functor.Monoidal.μ_δ_assoc, ← hcup a]
      simp only [Category.assoc, ← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]
      congr 4
      rw [rightUnitor_inv_naturality_assoc, ← MonoidalCategory.tensorHom_id,
        tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp]
    rw [h]
    exact IsCups.arch a ihf ihg

end LatticeConjectures.Modular
