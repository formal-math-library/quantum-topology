import Canon.Lemmas.TensorCat.CurriedMonoidal
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidal functors on a product category, up to a monoidal isomorphism

Let `e : F ≅ G` be a monoidal isomorphism of monoidal functors `C × D ⥤ E`. The comparison of
`F (m ⊗ b₁, n ⊗ b₂)` with `F (m, n) ⊗ G (b₁, b₂)` satisfies the laws of the right action in an
external product of identity bimodule categories.
-/

namespace Published2.ExternalProduct

open CategoryTheory MonoidalCategory TensorCat

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ v₃ u₁ u₂ u₃

section

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {P : Type u₃} [Category.{v₃} P]
  [MonoidalCategory P] {F G : A ⥤ P} [F.Monoidal] [G.Monoidal]

/-- A monoidal transformation of monoidal functors commutes with the comultiplications. -/
theorem δ_comp_tensorHom (τ : F ⟶ G) [τ.IsMonoidal] (X Y : A) :
    δ F X Y ≫ (τ.app X ⊗ₘ τ.app Y) = τ.app (X ⊗ Y) ≫ δ G X Y := by
  rw [← cancel_epi (μ F X Y), Functor.Monoidal.μ_δ_assoc, ← Category.assoc,
    NatTrans.IsMonoidal.tensor, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]

/-- A monoidal transformation of monoidal functors commutes with the counits. -/
theorem app_comp_η (τ : F ⟶ G) [τ.IsMonoidal] : τ.app (𝟙_ A) ≫ η G = η F := by
  rw [← cancel_epi (ε F), Functor.Monoidal.ε_η, ← Category.assoc, NatTrans.IsMonoidal.unit,
    Functor.Monoidal.ε_η]

/-- Naturality of the inverse associator in its second and third variables. -/
theorem associator_inv_comp_whisker (X : P) {Y Y' Z Z' : P} (f : Y ⟶ Y') (g : Z ⟶ Z') :
    (α_ X Y Z).inv ≫ ((X ⊗ Y) ◁ g) ≫ ((X ◁ f) ▷ Z') = (X ◁ (f ⊗ₘ g)) ≫ (α_ X Y' Z').inv := by
  simp [tensorHom_def']

/-- A tensor product of morphisms carries a commutative square in the second factor along. -/
theorem tensorHom_comp_whiskerLeft {X X' Y Y' Z Z' : P} (f : X ⟶ X') {g : Y ⟶ Y'} {h : Y' ⟶ Z'}
    {h' : Y ⟶ Z} {g' : Z ⟶ Z'} (w : g ≫ h = h' ≫ g') :
    (f ⊗ₘ g) ≫ (X' ◁ h) = (X ◁ h') ≫ (f ⊗ₘ g') := by
  rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, w,
    Category.id_comp, Category.comp_id]

end

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D] {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]
  {F G : C × D ⥤ E} [F.Monoidal] (e : F ≅ G)

/-- For an isomorphism `e : F ≅ G` of monoidal functors, the comparison of `F (m ⊗ b₁, n ⊗ b₂)` with
`F (m, n) ⊗ G (b₁, b₂)`. -/
def tensorIso (m : C) (n : D) (b₁ : C) (b₂ : D) :
    F.obj (m ⊗ b₁, n ⊗ b₂) ≅ F.obj (m, n) ⊗ G.obj (b₁, b₂) :=
  (Functor.Monoidal.μIso F (m, n) (b₁, b₂)).symm ≪≫ whiskerLeftIso (F.obj (m, n)) (e.app (b₁, b₂))

/-- Naturality of `tensorIso`. -/
theorem tensorIso_naturality {m m' b₁ b₁' : C} {n n' b₂ b₂' : D} (g : m ⟶ m') (h : n ⟶ n')
    (f₁ : b₁ ⟶ b₁') (f₂ : b₂ ⟶ b₂') :
    ((Functor.curry.obj F).map (g ⊗ₘ f₁)).app (n ⊗ b₂) ≫
        ((Functor.curry.obj F).obj (m' ⊗ b₁')).map (h ⊗ₘ f₂) ≫ (tensorIso e m' n' b₁' b₂').hom =
      (tensorIso e m n b₁ b₂).hom ≫
        ((((Functor.curry.obj F).map g).app n ≫ ((Functor.curry.obj F).obj m').map h) ⊗ₘ
          G.map (Prod.mkHom f₁ f₂)) := by
  have h1 := curry_δ_naturality_right F g h f₁ f₂
  simp only [Functor.Monoidal.μIso_inv] at h1
  simp only [tensorIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Iso.app_hom,
    Functor.Monoidal.μIso_inv, Category.assoc]
  rw [reassoc_of% h1]
  exact congrArg _ (tensorHom_comp_whiskerLeft _ (e.hom.naturality (Prod.mkHom f₁ f₂)))

/-- Associativity of `tensorIso`. -/
theorem tensorIso_associativity [G.Monoidal] [e.hom.IsMonoidal] (m b₁ b₁' : C) (n b₂ b₂' : D) :
    ((Functor.curry.obj F).map (α_ m b₁ b₁').inv).app (n ⊗ b₂ ⊗ b₂') ≫
        ((Functor.curry.obj F).obj ((m ⊗ b₁) ⊗ b₁')).map (α_ n b₂ b₂').inv ≫
          (tensorIso e (m ⊗ b₁) (n ⊗ b₂) b₁' b₂').hom ≫
            ((tensorIso e m n b₁ b₂).hom ▷ G.obj (b₁', b₂')) =
      (tensorIso e m n (b₁ ⊗ b₁') (b₂ ⊗ b₂')).hom ≫
        (F.obj (m, n) ◁ δ G (b₁, b₂) (b₁', b₂')) ≫
          (α_ (F.obj (m, n)) (G.obj (b₁, b₂)) (G.obj (b₁', b₂'))).inv := by
  have h1 := curry_δ_associativity_inv F m b₁ b₁' n b₂ b₂'
  simp only [Functor.Monoidal.μIso_inv] at h1
  simp only [tensorIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Iso.app_hom,
    Functor.Monoidal.μIso_inv, Category.assoc, comp_whiskerRight]
  have h2 := δ_comp_tensorHom e.hom (b₁, b₂) (b₁', b₂')
  rw [whisker_exchange_assoc, reassoc_of% h1, associator_inv_comp_whisker,
    ← MonoidalCategory.whiskerLeft_comp_assoc, h2, MonoidalCategory.whiskerLeft_comp_assoc]
  rfl

/-- The unit law of `tensorIso`. -/
theorem tensorIso_unitality [G.Monoidal] [e.hom.IsMonoidal] (m : C) (n : D) :
    (tensorIso e m n (𝟙_ C) (𝟙_ D)).hom ≫ (F.obj (m, n) ◁ η G) ≫ (ρ_ (F.obj (m, n))).hom =
      ((Functor.curry.obj F).map (ρ_ m).hom).app (n ⊗ 𝟙_ D) ≫
        ((Functor.curry.obj F).obj m).map (ρ_ n).hom := by
  have h1 := curry_δ_right_unitality F m n
  simp only [Functor.Monoidal.μIso_inv] at h1
  rw [← h1]
  simp only [tensorIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Iso.app_hom,
    Functor.Monoidal.μIso_inv, Category.assoc]
  rw [← app_comp_η e.hom, whiskerLeft_comp, Category.assoc]
  rfl

/-- The compatibility of `tensorIso` with the comultiplication of `F`. -/
theorem tensorIso_middle (a₁ m b₁ : C) (a₂ n b₂ : D) :
    ((Functor.curry.obj F).map (α_ a₁ m b₁).hom).app ((a₂ ⊗ n) ⊗ b₂) ≫
        ((Functor.curry.obj F).obj (a₁ ⊗ m ⊗ b₁)).map (α_ a₂ n b₂).hom ≫
          (Functor.Monoidal.μIso F (a₁, a₂) (m ⊗ b₁, n ⊗ b₂)).inv ≫
            (F.obj (a₁, a₂) ◁ (tensorIso e m n b₁ b₂).hom) =
      (tensorIso e (a₁ ⊗ m) (a₂ ⊗ n) b₁ b₂).hom ≫
        ((Functor.Monoidal.μIso F (a₁, a₂) (m, n)).inv ▷ G.obj (b₁, b₂)) ≫
          (α_ (F.obj (a₁, a₂)) (F.obj (m, n)) (G.obj (b₁, b₂))).hom := by
  have h1 := curry_δ_associativity F a₁ m b₁ a₂ n b₂
  simp only [Functor.Monoidal.μIso_inv] at h1
  simp only [tensorIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Iso.app_hom,
    Functor.Monoidal.μIso_inv, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% h1, ← associator_naturality_right, ← whisker_exchange_assoc]
  rfl

end Published2.ExternalProduct
