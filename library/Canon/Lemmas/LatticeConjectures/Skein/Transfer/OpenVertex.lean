import Canon.Lemmas.LatticeConjectures.Modular.MirrorVertex
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# A braided functor carries open vertices to open vertices

A braided functor `F` carries a sheeted pair to the pair of its images, the underlying object of
the image being the image of the underlying object by the tensorator of `F`. Along these
identifications it carries the half-braiding to the half-braiding, the open vertices to those of
the images of the word and of the caps, and the body of a mirrored vertex to that of the images of
the cups.

## Main definitions

* `LatticeConjectures.Skein.besideIso`: a sheeted object beside an object, under a functor.
* `LatticeConjectures.Skein.wordImage`, `capImage`, `cupImage`: the images of a word, of a cap
  and of a cup.
* `LatticeConjectures.Skein.vertexTailIso`, `vertexWordImage`: the image of the word of a vertex,
  read side by side.

## Main results

* `LatticeConjectures.Skein.map_half`: the half-braiding.
* `LatticeConjectures.Skein.map_openVertex`, `map_mirrorBody`: open vertices and the bodies of
  their mirror images.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace LatticeConjectures.Skein

open Modular

universe v v' u u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C'] (F : C ⥤ C')

section Monoidal

variable [F.Monoidal] {p q k L S R R' K₀ A K₁ B K₂ : C × C}

/-- The image of a sheeted object beside the image of an object is the image of the two. -/
def besideIso (p : C × C) (a : C) :
    (tensor C').obj ((F.prod F).obj p) ⊗ F.obj a ≅ F.obj ((tensor C).obj p ⊗ a) :=
  whiskerRightIso (Functor.Monoidal.μIso F p.1 p.2) _ ≪≫ Functor.Monoidal.μIso F _ a

/-- A sheeted object beside an object is natural in the object. -/
@[reassoc]
theorem besideIso_naturality (p : C × C) {a a' : C} (f : a ⟶ a') :
    (tensor C').obj ((F.prod F).obj p) ◁ F.map f ≫ (besideIso F p a').hom =
      (besideIso F p a).hom ≫ F.map ((tensor C).obj p ◁ f) := by
  simp only [besideIso, Iso.trans_hom, whiskerRightIso_hom, Functor.Monoidal.μIso_hom,
    Category.assoc]
  dsimp only [tensor_obj, Functor.prod_obj]
  rw [← μ_natural_right, whisker_exchange_assoc]

/-- The image of a word in the empty sheeted object. -/
def wordImage (n : 𝟙_ (C × C) ⟶ q) : 𝟙_ (C' × C') ⟶ (F.prod F).obj q :=
  ε (F.prod F) ≫ (F.prod F).map n

/-- The image of a cap. -/
def capImage (κ : (tensor C).obj k ⟶ 𝟙_ C) : (tensor C').obj ((F.prod F).obj k) ⟶ 𝟙_ C' :=
  μ F k.1 k.2 ≫ F.map κ ≫ η F

/-- The image of a cup. -/
def cupImage (γ : 𝟙_ C ⟶ (tensor C).obj k) : 𝟙_ C' ⟶ (tensor C').obj ((F.prod F).obj k) :=
  ε F ≫ F.map γ ≫ δ F k.1 k.2

/-- The five sides of a vertex after its root are read as one image. -/
def vertexTailIso (K₀ A K₁ B K₂ : C × C) :
    (F.prod F).obj K₀ ⊗ ((F.prod F).obj A ⊗ ((F.prod F).obj K₁ ⊗
        ((F.prod F).obj B ⊗ (F.prod F).obj K₂))) ≅
      (F.prod F).obj (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))) :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (Functor.Monoidal.μIso (F.prod F) B K₂) ≪≫
      Functor.Monoidal.μIso (F.prod F) K₁ (B ⊗ K₂)) ≪≫
    Functor.Monoidal.μIso (F.prod F) A (K₁ ⊗ (B ⊗ K₂))) ≪≫
  Functor.Monoidal.μIso (F.prod F) K₀ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))

/-- The image of the word of a vertex, read side by side. -/
def vertexWordImage (n : 𝟙_ (C × C) ⟶ R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂))))) :
    𝟙_ (C' × C') ⟶ (F.prod F).obj R ⊗ ((F.prod F).obj K₀ ⊗ ((F.prod F).obj A ⊗
      ((F.prod F).obj K₁ ⊗ ((F.prod F).obj B ⊗ (F.prod F).obj K₂)))) :=
  wordImage F n ≫ δ (F.prod F) R _ ≫ _ ◁ (vertexTailIso F K₀ A K₁ B K₂).inv

end Monoidal

variable [BraidedCategory C] [BraidedCategory C'] [F.Braided]
  {p q k L S R R' K₀ A K₁ B K₂ : C × C}

/-- Reading off a factor and reading the word together cancel. -/
theorem split_merge (p q : C × C) (a : C) : split p q a ≫ merge p q a = 𝟙 _ := by
  rw [split, merge, Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight,
    Functor.Monoidal.δ_μ, id_whiskerRight]

/-- Reading a word together and reading off its first factor cancel. -/
@[reassoc]
theorem merge_split (p q : C × C) (a : C) : merge p q a ≫ split p q a = 𝟙 _ := by
  rw [split, merge, Category.assoc, ← comp_whiskerRight_assoc, Functor.Monoidal.μ_δ,
    id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-- A passage and the backward passage cancel. -/
theorem passFirst_unpassFirst (p q : C × C) (a b : C) :
    passFirst p q a b ≫ unpassFirst p q a b = 𝟙 _ := by
  simp [passFirst, unpassFirst, split_merge]

/-- A backward passage and the passage cancel. -/
@[reassoc]
theorem unpassFirst_passFirst (p q : C × C) (a b : C) :
    unpassFirst p q a b ≫ passFirst p q a b = 𝟙 _ := by
  simp [passFirst, unpassFirst, merge_split_assoc]

/-- A braided functor carries the inverse braiding to the inverse braiding. -/
theorem map_braiding_inv (X Y : C) :
    F.map (β_ X Y).inv = δ F Y X ≫ (β_ (F.obj X) (F.obj Y)).inv ≫ μ F X Y := by
  rw [← cancel_epi (F.map (β_ X Y).hom), Iso.map_hom_inv_id, Functor.map_braiding]
  simp

/-- A braided functor carries the half-braiding to the half-braiding. -/
@[reassoc]
theorem map_half (p : C × C) (a : C) :
    (besideIso F p a).hom ≫ F.map (half p a).hom =
      (half ((F.prod F).obj p) (F.obj a)).hom ≫ F.obj a ◁ μ F p.1 p.2 ≫
        μ F a ((tensor C).obj p) := by
  simp only [half, besideIso, tensor_obj, Functor.prod_obj, Iso.trans_hom, whiskerLeftIso_hom,
    Iso.symm_hom, whiskerRightIso_hom, Functor.Monoidal.μIso_hom, F.map_comp,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight, Functor.map_braiding,
    map_braiding_inv, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    Functor.Monoidal.whiskerRight_μ_δ_assoc, Functor.Monoidal.whiskerLeft_μ_δ_assoc,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]

/-- A braided functor carries the inverse half-braiding to the inverse half-braiding. -/
theorem map_half_inv (p : C × C) (a : C) :
    F.obj a ◁ μ F p.1 p.2 ≫ μ F a ((tensor C).obj p) ≫ F.map (half p a).inv =
      (half ((F.prod F).obj p) (F.obj a)).inv ≫ (besideIso F p a).hom := by
  rw [Iso.eq_inv_comp, ← map_half_assoc, Iso.map_hom_inv_id, Category.comp_id]

/-- Creating the image of a word is the image of creating it. -/
theorem map_create (n : 𝟙_ (C × C) ⟶ q) (a : C) :
    create (wordImage F n) (F.obj a) ≫ (besideIso F q a).hom = F.map (create n a) := by
  have h : ε (tensor C') ≫ (ε F ⊗ₘ ε F) ≫ μ F (𝟙_ C) (𝟙_ C) = ε F ≫ F.map (ε (tensor C)) := by
    rw [tensor_ε, tensor_ε, Functor.Monoidal.map_leftUnitor_inv, leftUnitor_inv_naturality_assoc,
      tensorHom_def', Category.assoc]
    rfl
  have h' : (ε (tensor C') ≫ (tensor C').map (wordImage F n)) ≫ μ F q.1 q.2 =
      ε F ≫ F.map (ε (tensor C) ≫ (tensor C).map n) := by
    rw [F.map_comp, ← reassoc_of% h]
    change _ = ε (tensor C') ≫ (ε F ⊗ₘ ε F) ≫ μ F (𝟙_ C) (𝟙_ C) ≫ F.map (n.1 ⊗ₘ n.2)
    rw [← μ_natural, tensorHom_comp_tensorHom_assoc, Category.assoc]
    rfl
  simp only [create, besideIso, Iso.trans_hom, whiskerRightIso_hom, Functor.Monoidal.μIso_hom,
    Category.assoc]
  rw [← comp_whiskerRight_assoc, h', F.map_comp (λ_ a).inv, comp_whiskerRight_assoc,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_leftUnitor_inv]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rfl

/-- A braided functor commutes with reading off the first factor of a word. -/
@[reassoc]
theorem map_split (p q : C × C) (a : C) :
    (tensor C').map (μ (F.prod F) p q) ▷ F.obj a ≫ (besideIso F (p ⊗ q) a).hom ≫
        F.map (split p q a) =
      split ((F.prod F).obj p) ((F.prod F).obj q) (F.obj a) ≫
        (tensor C').obj ((F.prod F).obj p) ◁ (besideIso F q a).hom ≫
          (besideIso F p ((tensor C).obj q ⊗ a)).hom := by
  have h : (tensor C').map (μ (F.prod F) p q) ≫ μ F (p.1 ⊗ q.1) (p.2 ⊗ q.2) ≫
      F.map (δ (tensor C) p q) = δ (tensor C') ((F.prod F).obj p) ((F.prod F).obj q) ≫
        (μ F p.1 p.2 ⊗ₘ μ F q.1 q.2) ≫ μ F (p.1 ⊗ p.2) (q.1 ⊗ q.2) := by
    have h' := tensorμ_comp_μ_tensorHom_μ_comp_μ F p.1 p.2 q.1 q.2
    rw [← cancel_epi (μ (tensor C') ((F.prod F).obj p) ((F.prod F).obj q)),
      Functor.Monoidal.μ_δ_assoc]
    change tensorμ (F.obj p.1) (F.obj p.2) (F.obj q.1) (F.obj q.2) ≫
      (μ F p.1 q.1 ⊗ₘ μ F p.2 q.2) ≫ μ F (p.1 ⊗ q.1) (p.2 ⊗ q.2) ≫
        F.map (tensorδ p.1 p.2 q.1 q.2) = _
    rw [reassoc_of% h', ← F.map_comp, tensorμ_tensorδ, F.map_id, Category.comp_id]
  simp only [split, besideIso, Iso.trans_hom, whiskerRightIso_hom, Functor.Monoidal.μIso_hom,
    F.map_comp, Category.assoc]
  dsimp only [tensor_obj, Functor.prod_obj, prodMonoidal_tensorObj] at h ⊢
  rw [← μ_natural_left_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc,
    h]
  simp only [tensorHom_def, comp_whiskerRight, Category.assoc, Functor.Monoidal.map_associator,
    Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerRight_μ_δ_assoc,
    MonoidalCategory.whiskerLeft_comp]
  rw [associator_naturality_middle_assoc, associator_naturality_left_assoc,
    whisker_exchange_assoc, whisker_exchange_assoc]

/-- A braided functor commutes with capping the first factor. -/
@[reassoc]
theorem map_capFirst (κ : (tensor C).obj k ⟶ 𝟙_ C) (q : C × C) (a : C) :
    (tensor C').map (μ (F.prod F) k q) ▷ F.obj a ≫ (besideIso F (k ⊗ q) a).hom ≫
        F.map (capFirst κ q a) =
      capFirst (capImage F κ) ((F.prod F).obj q) (F.obj a) ≫ (besideIso F q a).hom := by
  rw [capFirst, F.map_comp, map_split_assoc, capFirst]
  simp only [besideIso, capImage, tensor_obj, Functor.prod_obj, Iso.trans_hom, whiskerRightIso_hom,
    Functor.Monoidal.μIso_hom, F.map_comp, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_leftUnitor, comp_whiskerRight, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, MonoidalCategory.whiskerLeft_comp]
  simp only [whisker_exchange_assoc, leftUnitor_naturality, leftUnitor_naturality_assoc]

/-- A braided functor commutes with capping the last factor. -/
theorem map_capLast (p : C × C) (κ : (tensor C).obj k ⟶ 𝟙_ C) (a : C) :
    (tensor C').map (μ (F.prod F) p k) ▷ F.obj a ≫ (besideIso F (p ⊗ k) a).hom ≫
        F.map (capLast p κ a) =
      capLast ((F.prod F).obj p) (capImage F κ) (F.obj a) ≫ (besideIso F p a).hom := by
  have h : (besideIso F k a).hom ≫ F.map ((half k a).hom ≫ a ◁ κ ≫ (ρ_ a).hom) =
      (half ((F.prod F).obj k) (F.obj a)).hom ≫ F.obj a ◁ capImage F κ ≫
        (ρ_ (F.obj a)).hom := by
    rw [F.map_comp, map_half_assoc]
    simp only [capImage, tensor_obj, F.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_rightUnitor, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Functor.Monoidal.μ_δ_assoc]
  rw [capLast, F.map_comp, map_split_assoc, ← besideIso_naturality,
    ← whiskerLeft_comp_assoc, h, capLast, Category.assoc]

/-- A braided functor commutes with the passage of the first of two objects. -/
@[reassoc]
theorem map_passFirst (p q : C × C) (a b : C) :
    (tensor C').map (μ (F.prod F) p q) ▷ (F.obj a ⊗ F.obj b) ≫
        (tensor C').obj ((F.prod F).obj (p ⊗ q)) ◁ μ F a b ≫
          (besideIso F (p ⊗ q) (a ⊗ b)).hom ≫ F.map (passFirst p q a b) =
      passFirst ((F.prod F).obj p) ((F.prod F).obj q) (F.obj a) (F.obj b) ≫
        ((besideIso F p a).hom ⊗ₘ (besideIso F q b).hom) ≫ μ F _ _ := by
  have h : (tensor C').obj ((F.prod F).obj q) ◁ μ F a b ≫ (besideIso F q (a ⊗ b)).hom ≫
      F.map ((α_ _ a b).inv ≫ (half q a).hom ▷ b ≫ (α_ a _ b).hom) =
        ((α_ _ _ _).inv ≫ (half ((F.prod F).obj q) (F.obj a)).hom ▷ F.obj b ≫ (α_ _ _ _).hom) ≫
          F.obj a ◁ (besideIso F q b).hom ≫ μ F a _ := by
    have hw := congrArg (· ▷ F.obj b) (map_half F q a)
    simp only [besideIso, tensor_obj, Functor.prod_obj, Iso.trans_hom, whiskerRightIso_hom,
      Functor.Monoidal.μIso_hom, comp_whiskerRight, Category.assoc] at hw
    simp only [besideIso, tensor_obj, Functor.prod_obj, Iso.trans_hom, whiskerRightIso_hom,
      Functor.Monoidal.μIso_hom, F.map_comp, Functor.Monoidal.map_associator,
      Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_whiskerRight, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, MonoidalCategory.whiskerLeft_comp]
    rw [whisker_exchange_assoc, Functor.Monoidal.whiskerLeft_μ_δ_assoc,
      associator_inv_naturality_left_assoc, reassoc_of% hw,
      Functor.Monoidal.whiskerRight_μ_δ_assoc, associator_naturality_middle_assoc]
  rw [← whisker_exchange_assoc, passFirst, F.map_comp, map_split_assoc, passFirst,
    F.map_comp, split_naturality_assoc]
  simp only [Category.assoc]
  rw [← besideIso_naturality_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
  rw [Category.assoc, h]
  simp only [besideIso, tensor_obj, Functor.prod_obj, Iso.trans_hom, whiskerRightIso_hom,
    Functor.Monoidal.μIso_hom, Functor.Monoidal.map_associator_inv, tensorHom_def,
    comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Functor.Monoidal.μ_δ_assoc]
  rw [whisker_exchange_assoc, Functor.Monoidal.whiskerLeft_μ_δ_assoc]
  simp only [associator_inv_naturality_left_assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc]

/-- A braided functor commutes with the body of an open vertex. -/
theorem map_vertexBody (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C)
    (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) (a b : C) :
    (tensor C').map (vertexTailIso F K₀ A K₁ B K₂).hom ▷ (F.obj a ⊗ F.obj b) ≫
        (tensor C').obj ((F.prod F).obj (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂))))) ◁ μ F a b ≫
          (besideIso F (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))) (a ⊗ b)).hom ≫
            F.map (vertexBody κ₀ A κ₁ B κ₂ a b) =
      vertexBody (capImage F κ₀) ((F.prod F).obj A) (capImage F κ₁) ((F.prod F).obj B)
          (capImage F κ₂) (F.obj a) (F.obj b) ≫
        ((besideIso F A a).hom ⊗ₘ (besideIso F B b).hom) ≫ μ F _ _ := by
  have h : ((tensor C').map ((F.prod F).obj K₁ ◁ μ (F.prod F) B K₂ ≫
        μ (F.prod F) K₁ (B ⊗ K₂)) ▷ F.obj b ≫ (besideIso F (K₁ ⊗ (B ⊗ K₂)) b).hom) ≫
          F.map (capFirst κ₁ _ b ≫ capLast B κ₂ b) =
      (capFirst (capImage F κ₁) _ (F.obj b) ≫
        capLast ((F.prod F).obj B) (capImage F κ₂) (F.obj b)) ≫ (besideIso F B b).hom := by
    rw [Category.assoc, F.map_comp, Functor.map_comp, comp_whiskerRight_assoc,
      map_capFirst_assoc, ← id_tensorHom ((F.prod F).obj K₁), capFirst_map_assoc,
      CategoryTheory.Functor.map_id,
      Category.id_comp, map_capLast, Category.assoc]
  rw [vertexBody, vertexBody, F.map_comp, F.map_comp, vertexTailIso, Iso.trans_hom,
    whiskerLeftIso_hom, Functor.Monoidal.μIso_hom, Functor.map_comp, comp_whiskerRight_assoc,
    ← whisker_exchange_assoc, map_capFirst_assoc, capFirst_naturality_assoc,
    ← id_tensorHom ((F.prod F).obj K₀), capFirst_map_assoc, CategoryTheory.Functor.map_id,
    Category.id_comp]
  simp only [Category.assoc, Iso.trans_hom, whiskerLeftIso_hom, Functor.Monoidal.μIso_hom]
  rw [Functor.map_comp, comp_whiskerRight_assoc, map_passFirst_assoc,
    ← id_tensorHom ((F.prod F).obj A), passFirst_map_assoc, CategoryTheory.Functor.map_id,
    id_whiskerRight, ← μ_natural_right, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    ← id_tensorHom (F.obj _), tensorHom_comp_tensorHom_assoc, Category.comp_id,
    h, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- A braided functor carries an open vertex to the open vertex of the images. -/
theorem map_openVertex (n : 𝟙_ (C × C) ⟶ R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))))
    (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C)
    (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) (a b : C) :
    μ F a b ≫ F.map (openVertex n κ₀ κ₁ κ₂ a b) =
      openVertex (vertexWordImage F n) (capImage F κ₀) (capImage F κ₁) (capImage F κ₂)
          (F.obj a) (F.obj b) ≫
        (tensor C').obj ((F.prod F).obj R) ◁
            (((besideIso F A a).hom ⊗ₘ (besideIso F B b).hom) ≫ μ F _ _) ≫
          (besideIso F R _).hom := by
  have hw : vertexWordImage F n ≫
      (_ ◁ (vertexTailIso F K₀ A K₁ B K₂).hom) ≫ μ (F.prod F) R _ = wordImage F n := by
    rw [vertexWordImage, Category.assoc, Category.assoc, ← whiskerLeft_comp_assoc,
      Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Functor.Monoidal.δ_μ, Category.comp_id]
  rw [openVertex, F.map_comp, F.map_comp, ← map_create, ← hw, create_map, Category.assoc,
    Functor.map_comp, comp_whiskerRight]
  simp only [Category.assoc]
  rw [map_split_assoc, create_naturality_assoc, whisker_exchange_assoc, split_naturality_assoc,
    ← id_tensorHom ((F.prod F).obj R), split_map_assoc, CategoryTheory.Functor.map_id,
    id_tensorHom, ← besideIso_naturality, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc, Category.assoc, Category.assoc, map_vertexBody, openVertex,
    Category.assoc, Category.assoc, ← whiskerLeft_comp_assoc]

/-- A braided functor commutes with reading a word together. -/
theorem map_merge (p q : C × C) (a : C) :
    (tensor C').obj ((F.prod F).obj p) ◁ (besideIso F q a).hom ≫
        (besideIso F p ((tensor C).obj q ⊗ a)).hom ≫ F.map (merge p q a) =
      merge ((F.prod F).obj p) ((F.prod F).obj q) (F.obj a) ≫
        (tensor C').map (μ (F.prod F) p q) ▷ F.obj a ≫ (besideIso F (p ⊗ q) a).hom := by
  conv_rhs => rw [← Category.comp_id ((besideIso F (p ⊗ q) a).hom), ← F.map_id, ← split_merge p q a,
    F.map_comp, map_split_assoc, merge_split_assoc]

/-- A braided functor commutes with creating a first factor. -/
theorem map_cupFirst (γ : 𝟙_ C ⟶ (tensor C).obj k) (q : C × C) (a : C) :
    (besideIso F q a).hom ≫ F.map (cupFirst γ q a) =
      cupFirst (cupImage F γ) ((F.prod F).obj q) (F.obj a) ≫
        (tensor C').map (μ (F.prod F) k q) ▷ F.obj a ≫ (besideIso F (k ⊗ q) a).hom := by
  rw [cupFirst, cupFirst, Category.assoc, Category.assoc, ← map_merge]
  simp only [besideIso, cupImage, tensor_obj, Functor.prod_obj, Iso.trans_hom,
    whiskerRightIso_hom, Functor.Monoidal.μIso_hom, F.map_comp,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_leftUnitor_inv,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    Functor.Monoidal.μ_δ_assoc]
  simp only [← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc,
    Functor.Monoidal.whiskerRight_δ_μ_assoc]

/-- A braided functor commutes with creating a last factor. -/
@[reassoc]
theorem map_cupLast (p : C × C) (γ : 𝟙_ C ⟶ (tensor C).obj k) (a : C) :
    (besideIso F p a).hom ≫ F.map (cupLast p γ a) =
      cupLast ((F.prod F).obj p) (cupImage F γ) (F.obj a) ≫
        (tensor C').map (μ (F.prod F) p k) ▷ F.obj a ≫ (besideIso F (p ⊗ k) a).hom := by
  have h : F.map ((ρ_ a).inv ≫ a ◁ γ ≫ (half k a).inv) =
      ((ρ_ (F.obj a)).inv ≫ F.obj a ◁ cupImage F γ ≫
        (half ((F.prod F).obj k) (F.obj a)).inv) ≫ (besideIso F k a).hom := by
    simp only [Category.assoc, ← map_half_inv]
    simp only [cupImage, tensor_obj, F.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_rightUnitor_inv, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerLeft_δ_μ_assoc]
  rw [cupLast, F.map_comp, cupLast, Category.assoc, ← map_merge, ← besideIso_naturality_assoc,
    h, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- A braided functor commutes with the backward passage of the first of two objects. -/
@[reassoc]
theorem map_unpassFirst (p q : C × C) (a b : C) :
    ((besideIso F p a).hom ⊗ₘ (besideIso F q b).hom) ≫ μ F _ _ ≫
        F.map (unpassFirst p q a b) =
      unpassFirst ((F.prod F).obj p) ((F.prod F).obj q) (F.obj a) (F.obj b) ≫
        (tensor C').map (μ (F.prod F) p q) ▷ (F.obj a ⊗ F.obj b) ≫
          (tensor C').obj ((F.prod F).obj (p ⊗ q)) ◁ μ F a b ≫
            (besideIso F (p ⊗ q) (a ⊗ b)).hom := by
  conv_rhs => rw [← Category.comp_id ((besideIso F (p ⊗ q) (a ⊗ b)).hom), ← F.map_id,
    ← passFirst_unpassFirst p q a b, F.map_comp, map_passFirst_assoc, unpassFirst_passFirst_assoc]

/-- Reading a word together commutes with a change of its last part. -/
theorem merge_map_right (p : C × C) {q q' : C × C} (h : q ⟶ q') (a : C) :
    (tensor C).obj p ◁ (tensor C).map h ▷ a ≫ merge p q' a =
      merge p q a ≫ (tensor C).map (p ◁ h) ▷ a := by
  rw [merge, merge, associator_inv_naturality_middle_assoc, ← comp_whiskerRight, μ_natural_right,
    comp_whiskerRight, Category.assoc]

/-- Reading a word together is natural in the object beside it. -/
theorem merge_naturality (p q : C × C) {a a' : C} (f : a ⟶ a') :
    (tensor C).obj p ◁ (tensor C).obj q ◁ f ≫ merge p q a' =
      merge p q a ≫ (tensor C).obj (p ⊗ q) ◁ f := by
  rw [merge, merge, associator_inv_naturality_right_assoc, whisker_exchange, Category.assoc]

/-- Creating a first factor commutes with a change of the word. -/
@[reassoc]
theorem cupFirst_map (γ : 𝟙_ C ⟶ (tensor C).obj k) {q q' : C × C} (h : q ⟶ q') (a : C) :
    (tensor C).map h ▷ a ≫ cupFirst γ q' a = cupFirst γ q a ≫ (tensor C).map (k ◁ h) ▷ a := by
  rw [cupFirst, cupFirst, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    merge_map_right]
  simp only [Category.assoc]

/-- Creating a first factor is natural in the object beside the word. -/
@[reassoc]
theorem cupFirst_naturality (γ : 𝟙_ C ⟶ (tensor C).obj k) (q : C × C) {a a' : C} (f : a ⟶ a') :
    (tensor C).obj q ◁ f ≫ cupFirst γ q a' = cupFirst γ q a ≫ (tensor C).obj (k ⊗ q) ◁ f := by
  rw [cupFirst, cupFirst, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    merge_naturality]
  simp only [Category.assoc]

/-- The backward passage commutes with a change of the last part of the word. -/
@[reassoc]
theorem unpassFirst_map (p : C × C) {q q' : C × C} (h : q ⟶ q') (a b : C) :
    ((tensor C).obj p ⊗ a) ◁ (tensor C).map h ▷ b ≫ unpassFirst p q' a b =
      unpassFirst p q a b ≫ (tensor C).map (p ◁ h) ▷ (a ⊗ b) := by
  conv_rhs => rw [← Category.comp_id ((tensor C).map (p ◁ h) ▷ (a ⊗ b)),
    ← passFirst_unpassFirst p q' a b, ← id_tensorHom p, passFirst_map_assoc,
    unpassFirst_passFirst_assoc, CategoryTheory.Functor.map_id, id_whiskerRight, id_tensorHom]

/-- A braided functor commutes with the body of a mirrored vertex. -/
@[reassoc]
theorem map_mirrorBody (γ₀ : 𝟙_ C ⟶ (tensor C).obj K₀) (γ₁ : 𝟙_ C ⟶ (tensor C).obj K₁)
    (γ₂ : 𝟙_ C ⟶ (tensor C).obj K₂) (a b : C) :
    ((besideIso F A a).hom ⊗ₘ (besideIso F B b).hom) ≫ μ F _ _ ≫
        F.map (mirrorBody γ₀ A γ₁ B γ₂ a b) =
      mirrorBody (cupImage F γ₀) ((F.prod F).obj A) (cupImage F γ₁) ((F.prod F).obj B)
          (cupImage F γ₂) (F.obj a) (F.obj b) ≫
        (tensor C').map (vertexTailIso F K₀ A K₁ B K₂).hom ▷ (F.obj a ⊗ F.obj b) ≫
          (tensor C').obj ((F.prod F).obj (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂))))) ◁ μ F a b ≫
            (besideIso F (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))) (a ⊗ b)).hom := by
  have h : (besideIso F B b).hom ≫ F.map (cupLast B γ₂ b ≫ cupFirst γ₁ _ b) =
      (cupLast ((F.prod F).obj B) (cupImage F γ₂) (F.obj b) ≫
          cupFirst (cupImage F γ₁) _ (F.obj b) ≫
            (tensor C').map ((F.prod F).obj K₁ ◁ μ (F.prod F) B K₂ ≫
              μ (F.prod F) K₁ (B ⊗ K₂)) ▷ F.obj b) ≫
        (besideIso F (K₁ ⊗ (B ⊗ K₂)) b).hom := by
    rw [F.map_comp, map_cupLast_assoc, map_cupFirst, cupFirst_map_assoc,
      Functor.map_comp, comp_whiskerRight]
    simp only [Category.assoc]
  rw [mirrorBody, F.map_comp, F.map_comp, ← μ_natural_right_assoc,
    ← id_tensorHom (F.obj _), tensorHom_comp_tensorHom_assoc, Category.comp_id, h,
    ← Category.id_comp (besideIso F A a).hom, ← tensorHom_comp_tensorHom_assoc, id_tensorHom,
    map_unpassFirst_assoc, map_cupFirst, cupFirst_naturality_assoc, whisker_exchange_assoc,
    cupFirst_map_assoc, mirrorBody, vertexTailIso]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.trans_hom, whiskerLeftIso_hom,
    Functor.Monoidal.μIso_hom]
  rw [unpassFirst_map_assoc, cupFirst_map_assoc]
  simp only [Functor.map_comp, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]

end LatticeConjectures.Skein
