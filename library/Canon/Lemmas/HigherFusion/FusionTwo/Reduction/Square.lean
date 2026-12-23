/-
Squares of endomorphisms with augmentations in a bicategory.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Augmented endomorphisms and compatible squares

An object with an endomorphism `t` and an augmentation `ε : t ⟶ 𝟙` is carried along a 1-morphism
`F` with a square `σ : F ≫ t' ≅ t ≫ F` when the two ways of killing `t'` after `F` agree. This
condition passes to composites, retracts and adjoints.

## Main definitions and results

* `HigherFusion.Reduction.Compat`: the condition.
* `HigherFusion.Reduction.pasteSquare`: the square of a composite.
* `HigherFusion.Reduction.IsNatural`: a 2-morphism between 1-morphisms with squares.
* `HigherFusion.Reduction.Compat.rightAdjoint`, `HigherFusion.Reduction.Compat.leftAdjoint`:
  adjoints of compatible 1-morphisms are compatible.
-/

universe w v u

open CategoryTheory Bicategory

namespace HigherFusion.Reduction

variable {D : Type u} [Bicategory.{w, v} D]

/-- The 1-morphism `F` with the square `σ` carries the augmentation of `tX` to that of `tY`. -/
def Compat {X Y : D} {tX : X ⟶ X} {tY : Y ⟶ Y} (εX : tX ⟶ 𝟙 X) (εY : tY ⟶ 𝟙 Y) {F : X ⟶ Y}
    (σ : F ≫ tY ≅ tX ≫ F) : Prop :=
  F ◁ εY ≫ (ρ_ F).hom = σ.hom ≫ εX ▷ F ≫ (λ_ F).hom

/-- The square of a composite. -/
def pasteSquare {X Y Z : D} {tX : X ⟶ X} {tY : Y ⟶ Y} {tZ : Z ⟶ Z} {F : X ⟶ Y} {G : Y ⟶ Z}
    (σ : F ≫ tY ≅ tX ≫ F) (τ : G ≫ tZ ≅ tY ≫ G) : (F ≫ G) ≫ tZ ≅ tX ≫ F ≫ G :=
  α_ F G tZ ≪≫ whiskerLeftIso F τ ≪≫ (α_ F tY G).symm ≪≫ whiskerRightIso σ G ≪≫ α_ tX F G

/-- The square of an identity 1-morphism. -/
def idSquare {X : D} (t : X ⟶ X) : 𝟙 X ≫ t ≅ t ≫ 𝟙 X :=
  λ_ t ≪≫ (ρ_ t).symm

/-- A 2-morphism commuting with the squares of its source and target. -/
def IsNatural {X Y : D} {tX : X ⟶ X} {tY : Y ⟶ Y} {F F' : X ⟶ Y} (σ : F ≫ tY ≅ tX ≫ F)
    (σ' : F' ≫ tY ≅ tX ≫ F') (η : F ⟶ F') : Prop :=
  η ▷ tY ≫ σ'.hom = σ.hom ≫ tX ◁ η

variable {X Y Z : D} {tX : X ⟶ X} {tY : Y ⟶ Y} {tZ : Z ⟶ Z}
  {εX : tX ⟶ 𝟙 X} {εY : tY ⟶ 𝟙 Y} {εZ : tZ ⟶ 𝟙 Z}

/-- Identity 1-morphisms are compatible. -/
theorem compat_id : Compat εX εX (idSquare tX) := by
  unfold Compat idSquare
  simp [unitors_equal]

/-- Composites of compatible 1-morphisms are compatible. -/
theorem Compat.comp {F : X ⟶ Y} {G : Y ⟶ Z} {σ : F ≫ tY ≅ tX ≫ F} {τ : G ≫ tZ ≅ tY ≫ G}
    (hF : Compat εX εY σ) (hG : Compat εY εZ τ) : Compat εX εZ (pasteSquare σ τ) := by
  unfold Compat pasteSquare at *
  calc (F ≫ G) ◁ εZ ≫ (ρ_ (F ≫ G)).hom
      = 𝟙 _ ⊗≫ F ◁ (G ◁ εZ ≫ (ρ_ G).hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ F ◁ τ.hom ⊗≫ (F ◁ εY ≫ (ρ_ F).hom) ▷ G ⊗≫ 𝟙 _ := by rw [hG]; bicategory
    _ = _ := by rw [hF]; simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
          Iso.symm_hom]; bicategory

/-- A natural 2-morphism transports the two sides of the condition. -/
theorem IsNatural.sides {F F' : X ⟶ Y} {σ : F ≫ tY ≅ tX ≫ F} {σ' : F' ≫ tY ≅ tX ≫ F'}
    {η : F ⟶ F'} (h : IsNatural σ σ' η) :
    (F ◁ εY ≫ (ρ_ F).hom) ≫ η = η ▷ tY ≫ F' ◁ εY ≫ (ρ_ F').hom ∧
      (σ.hom ≫ εX ▷ F ≫ (λ_ F).hom) ≫ η =
        η ▷ tY ≫ σ'.hom ≫ εX ▷ F' ≫ (λ_ F').hom := by
  constructor
  · rw [← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc]
  · rw [← Category.assoc (η ▷ tY), h]
    simp only [Category.assoc]
    rw [whisker_exchange_assoc, leftUnitor_naturality]

/-- A retract of a compatible 1-morphism is compatible. -/
theorem Compat.of_retract {F F' : X ⟶ Y} {σ : F ≫ tY ≅ tX ≫ F} {σ' : F' ≫ tY ≅ tX ≫ F'}
    (i : F ⟶ F') (p : F' ⟶ F) (hip : i ≫ p = 𝟙 F) (hi : IsNatural σ σ' i)
    (h : Compat εX εY σ') : Compat εX εY σ := by
  obtain ⟨h₁, h₂⟩ := hi.sides (εX := εX) (εY := εY)
  have := congrArg (· ≫ p) (h₁.trans ((congrArg (i ▷ tY ≫ ·) h).trans h₂.symm))
  unfold Compat
  simpa [Category.assoc, hip] using this

/-- An isomorphic 1-morphism with the corresponding square is compatible. -/
theorem Compat.of_iso {F F' : X ⟶ Y} {σ : F ≫ tY ≅ tX ≫ F} {σ' : F' ≫ tY ≅ tX ≫ F'}
    (e : F ≅ F') (he : IsNatural σ σ' e.hom) (h : Compat εX εY σ') : Compat εX εY σ :=
  h.of_retract e.hom e.inv e.hom_inv_id he

/-- An identity is natural. -/
theorem isNatural_id {F : X ⟶ Y} (σ : F ≫ tY ≅ tX ≫ F) : IsNatural σ σ (𝟙 F) := by
  simp [IsNatural]

/-- Composites of natural 2-morphisms are natural. -/
theorem IsNatural.comp {F F' F'' : X ⟶ Y} {σ : F ≫ tY ≅ tX ≫ F} {σ' : F' ≫ tY ≅ tX ≫ F'}
    {σ'' : F'' ≫ tY ≅ tX ≫ F''} {η : F ⟶ F'} {θ : F' ⟶ F''} (h : IsNatural σ σ' η)
    (h' : IsNatural σ' σ'' θ) : IsNatural σ σ'' (η ≫ θ) := by
  unfold IsNatural at *
  rw [comp_whiskerRight, Category.assoc, h', ← Category.assoc, h, Category.assoc,
    Bicategory.whiskerLeft_comp]

/-- The inverse of a natural isomorphism is natural. -/
theorem IsNatural.inv {F F' : X ⟶ Y} {σ : F ≫ tY ≅ tX ≫ F} {σ' : F' ≫ tY ≅ tX ≫ F'} {e : F ≅ F'}
    (h : IsNatural σ σ' e.hom) : IsNatural σ' σ e.inv := by
  unfold IsNatural at *
  rw [← cancel_epi (e.hom ▷ tY), hom_inv_whiskerRight_assoc, ← Category.assoc, h,
    Category.assoc, whiskerLeft_hom_inv, Category.comp_id]

/-- The right adjoint of a compatible 1-morphism is compatible. -/
theorem Compat.rightAdjoint {f : X ⟶ Y} {g : Y ⟶ X} {σ : f ≫ tY ≅ tX ≫ f}
    {τ : g ≫ tX ≅ tY ≫ g} (adj : Bicategory.Adjunction f g)
    (hε : IsNatural (pasteSquare τ σ) (idSquare tY) adj.counit) (hf : Compat εX εY σ) :
    Compat εY εX τ := by
  obtain ⟨h₁, h₂⟩ := hε.sides (εX := εY) (εY := εY)
  have e := h₁.trans ((congrArg (adj.counit ▷ tY ≫ ·) compat_id).trans h₂.symm)
  unfold Compat at hf ⊢
  simp only [pasteSquare, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom] at e
  have e₁ : 𝟙 ((g ≫ f) ≫ tY) ⊗≫ g ◁ σ.hom ⊗≫ (g ◁ εX ≫ (ρ_ g).hom) ▷ f ⊗≫ adj.counit =
      𝟙 ((g ≫ f) ≫ tY) ⊗≫ g ◁ σ.hom ⊗≫ (τ.hom ≫ εY ▷ g ≫ (λ_ g).hom) ▷ f ⊗≫ adj.counit := by
    calc _ = 𝟙 _ ⊗≫ g ◁ (σ.hom ≫ εX ▷ f ≫ (λ_ f).hom) ⊗≫ adj.counit := by bicategory
      _ = ((g ≫ f) ◁ εY ≫ (ρ_ (g ≫ f)).hom) ≫ adj.counit := by rw [← hf]; bicategory
      _ = _ := e.trans (by bicategory)
  have e₂ : ∀ z : g ≫ tX ⟶ g,
      z = 𝟙 _ ⊗≫ (g ≫ tX) ◁ adj.unit ⊗≫ z ▷ (f ≫ g) ⊗≫ adj.counit ▷ g ⊗≫ 𝟙 _ := by
    intro z
    symm
    calc _ = 𝟙 _ ⊗≫ ((g ≫ tX) ◁ adj.unit ≫ z ▷ (f ≫ g)) ⊗≫ adj.counit ▷ g ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ z ⊗≫ (rightZigzag adj.unit adj.counit) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
      _ = _ := by rw [adj.right_triangle]; bicategory
  have e₃ : (g ◁ εX ≫ (ρ_ g).hom) ▷ f ⊗≫ adj.counit =
      (τ.hom ≫ εY ▷ g ≫ (λ_ g).hom) ▷ f ⊗≫ adj.counit := by
    calc _ = 𝟙 ((g ≫ tX) ≫ f) ⊗≫ g ◁ (σ.inv ≫ σ.hom) ⊗≫
          (g ◁ εX ≫ (ρ_ g).hom) ▷ f ⊗≫ adj.counit := by
          rw [Iso.inv_hom_id]; bicategory
      _ = 𝟙 ((g ≫ tX) ≫ f) ⊗≫ g ◁ σ.inv ⊗≫ (𝟙 ((g ≫ f) ≫ tY) ⊗≫ g ◁ σ.hom ⊗≫
          (g ◁ εX ≫ (ρ_ g).hom) ▷ f ⊗≫ adj.counit) := by bicategory
      _ = 𝟙 ((g ≫ tX) ≫ f) ⊗≫ g ◁ (σ.inv ≫ σ.hom) ⊗≫
          (τ.hom ≫ εY ▷ g ≫ (λ_ g).hom) ▷ f ⊗≫ adj.counit := by rw [e₁]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  rw [e₂ (g ◁ εX ≫ (ρ_ g).hom), e₂ (τ.hom ≫ εY ▷ g ≫ (λ_ g).hom)]
  calc _ = 𝟙 _ ⊗≫ (g ≫ tX) ◁ adj.unit ⊗≫
        ((g ◁ εX ≫ (ρ_ g).hom) ▷ f ⊗≫ adj.counit) ▷ g ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [e₃]; bicategory

/-- The left adjoint of a compatible 1-morphism is compatible. -/
theorem Compat.leftAdjoint {f : X ⟶ Y} {g : Y ⟶ X} {σ : f ≫ tY ≅ tX ≫ f}
    {τ : g ≫ tX ≅ tY ≫ g} (adj : Bicategory.Adjunction f g)
    (hη : IsNatural (idSquare tX) (pasteSquare σ τ) adj.unit) (hg : Compat εY εX τ) :
    Compat εX εY σ := by
  obtain ⟨h₁, h₂⟩ := hη.sides (εX := εX) (εY := εX)
  have e := h₁.symm.trans ((congrArg (· ≫ adj.unit) compat_id).trans h₂)
  unfold Compat at hg ⊢
  unfold IsNatural at hη
  simp only [pasteSquare, idSquare, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom] at e hη
  have key : ∀ z : f ≫ tY ⟶ f,
      𝟙 _ ⊗≫ (adj.unit ▷ tX ⊗≫ f ◁ τ.hom ⊗≫ z ▷ g) ▷ f ⊗≫ f ◁ adj.counit ⊗≫ 𝟙 _ =
        σ.inv ≫ z := by
    intro z
    have hs : adj.unit ▷ tX ⊗≫ f ◁ τ.hom ⊗≫ 𝟙 ((f ≫ tY) ≫ g) =
        𝟙 (𝟙 X ≫ tX) ⊗≫ tX ◁ adj.unit ⊗≫ σ.inv ▷ g ⊗≫ 𝟙 _ := by
      calc _ = (adj.unit ▷ tX ≫ (α_ _ _ _).hom ≫ f ◁ τ.hom ≫ (α_ _ _ _).inv ≫ σ.hom ▷ g ≫
              (α_ _ _ _).hom) ⊗≫ σ.inv ▷ g ⊗≫ 𝟙 _ := by simp [bicategoricalComp]
        _ = _ := by rw [hη]; bicategory
    calc _ = 𝟙 _ ⊗≫ (adj.unit ▷ tX ⊗≫ f ◁ τ.hom ⊗≫ 𝟙 ((f ≫ tY) ≫ g)) ▷ f ⊗≫
          (z ▷ (g ≫ f) ≫ f ◁ adj.counit) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (tX ◁ adj.unit ⊗≫ σ.inv ▷ g) ▷ f ⊗≫
          ((f ≫ tY) ◁ adj.counit ≫ z ▷ 𝟙 Y) ⊗≫ 𝟙 _ := by
          rw [hs, ← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ tX ◁ (adj.unit ▷ f) ⊗≫
          (σ.inv ▷ (g ≫ f) ≫ (f ≫ tY) ◁ adj.counit) ⊗≫ z ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ tX ◁ (leftZigzag adj.unit adj.counit) ⊗≫ σ.inv ⊗≫ z ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
      _ = _ := by rw [adj.left_triangle]; bicategory
  have e₁ : adj.unit ▷ tX ⊗≫ f ◁ τ.hom ⊗≫ (f ◁ εY ≫ (ρ_ f).hom) ▷ g =
      adj.unit ▷ tX ⊗≫ f ◁ τ.hom ⊗≫ (σ.hom ≫ εX ▷ f ≫ (λ_ f).hom) ▷ g := by
    calc _ = adj.unit ▷ tX ⊗≫ f ◁ (τ.hom ≫ εY ▷ g ≫ (λ_ g).hom) ⊗≫ 𝟙 _ := by bicategory
      _ = adj.unit ▷ tX ≫ (f ≫ g) ◁ εX ≫ (ρ_ (f ≫ g)).hom := by rw [← hg]; bicategory
      _ = _ := e.trans (by bicategory)
  rw [← cancel_epi σ.inv, ← key (f ◁ εY ≫ (ρ_ f).hom),
    ← key (σ.hom ≫ εX ▷ f ≫ (λ_ f).hom), e₁]

end HigherFusion.Reduction
