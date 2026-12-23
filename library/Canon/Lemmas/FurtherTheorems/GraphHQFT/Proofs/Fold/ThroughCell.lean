/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Center.Mate
import Canon.Lemmas.TensorCat.GCentre.Crossing

/-!
# The way of a strand through a cell

At a coupon a strand passes the four triangles of a cell. It goes behind the cut of the cell, or,
what is the same, behind one side and in front of the other.

## Main definitions

* `FurtherTheorems.GraphHQFT.throughCell`, `FurtherTheorems.GraphHQFT.backThroughCell`: the way behind the
  cut.
* `FurtherTheorems.GraphHQFT.betweenSides`, `FurtherTheorems.GraphHQFT.backBetweenSides`: the way between
  the sides.

## Main results

* `FurtherTheorems.GraphHQFT.rightMate_throughCell`,
  `FurtherTheorems.GraphHQFT.rightMate_backThroughCell`: the mates.
* `FurtherTheorems.GraphHQFT.throughCell_eq`, `FurtherTheorems.GraphHQFT.backThroughCell_eq`: the ways are
  the same.
-/

open CategoryTheory MonoidalCategory CenterInduction Pivotal TensorCat TensorCat.Grading

universe w' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {v A d h B l c s V U : C}

/-- The way of a strand through a cell, from its place between `h` and `l` to that between `v` and
`s`. -/
def throughCell (x₀ : v ⟶ A ⊗ d) (x₁ : d ⟶ h ⊗ B) (y : h ⟶ l ⊗ V) (x₂ : A ⊗ l ⟶ c)
    (κ : c ⊗ V ⟶ U ⊗ c) (x₃ : c ⊗ B ⟶ s) : v ⟶ U ⊗ s :=
  x₀ ≫ A ◁ x₁ ≫ A ◁ y ▷ B ≫ (α_ A (l ⊗ V) B).inv ≫ (α_ A l V).inv ▷ B ≫ x₂ ▷ V ▷ B ≫ κ ▷ B ≫
    (α_ U c B).hom ≫ U ◁ x₃

/-- The way of a strand back through a cell. -/
def backThroughCell (x₃ : s ⟶ c ⊗ B) (κ : U ⊗ c ⟶ c ⊗ V) (x₂ : c ⟶ A ⊗ l) (y : l ⊗ V ⟶ h)
    (x₁ : h ⊗ B ⟶ d) (x₀ : A ⊗ d ⟶ v) : U ⊗ s ⟶ v :=
  U ◁ x₃ ≫ (α_ U c B).inv ≫ κ ▷ B ≫ x₂ ▷ V ▷ B ≫ (α_ A l V).hom ▷ B ≫ (α_ A (l ⊗ V) B).hom ≫
    A ◁ y ▷ B ≫ A ◁ x₁ ≫ x₀

/-- The way of a strand behind the side `A` and in front of the side `B`. -/
def betweenSides (x₀ : v ⟶ A ⊗ d) (x₁ : d ⟶ h ⊗ B) (y : h ⟶ V ⊗ l) (κ : A ⊗ V ⟶ U ⊗ A)
    (x₂ : A ⊗ l ⟶ c) (x₃ : c ⊗ B ⟶ s) : v ⟶ U ⊗ s :=
  x₀ ≫ A ◁ x₁ ≫ A ◁ y ▷ B ≫ (α_ A (V ⊗ l) B).inv ≫ (α_ A V l).inv ▷ B ≫ κ ▷ l ▷ B ≫
    (α_ U A l).hom ▷ B ≫ (α_ U (A ⊗ l) B).hom ≫ U ◁ (x₂ ▷ B ≫ x₃)

/-- The way of a strand back behind the side `A` and in front of the side `B`. -/
def backBetweenSides (x₃ : s ⟶ c ⊗ B) (x₂ : c ⟶ A ⊗ l) (κ : U ⊗ A ⟶ A ⊗ V) (y : V ⊗ l ⟶ h)
    (x₁ : h ⊗ B ⟶ d) (x₀ : A ⊗ d ⟶ v) : U ⊗ s ⟶ v :=
  U ◁ (x₃ ≫ x₂ ▷ B) ≫ (α_ U (A ⊗ l) B).inv ≫ (α_ U A l).inv ▷ B ≫ κ ▷ l ▷ B ≫
    (α_ A V l).hom ▷ B ≫ (α_ A (V ⊗ l) B).hom ≫ A ◁ y ▷ B ≫ A ◁ x₁ ≫ x₀

section Mate

/-- Two objects with the same right dual are related by a morphism with mate `𝟙`. -/
theorem exists_rightMate_eq_id (X Y Z : C) [ExactPairing X Z] [ExactPairing Y Z] :
    ∃ θ : X ⟶ Y, rightMate X Z Y Z θ = 𝟙 Z := by
  refine ⟨(λ_ X).inv ≫ η_ Y Z ▷ X ≫ (α_ Y Z X).hom ≫ Y ◁ ε_ X Z ≫ (ρ_ Y).hom,
    (eq_rightMate_of_evaluation _ _ _ _ _ _ ?_).symm⟩
  symm
  calc _ = 𝟙 _ ⊗≫ Z ◁ η_ Y Z ▷ X ⊗≫ ((Z ⊗ Y) ◁ ε_ X Z ≫ ε_ Y Z ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (Z ◁ η_ Y Z ⊗≫ ε_ Y Z ▷ Z) ▷ X ⊗≫ ε_ X Z := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

variable {v' A' d' h' B' l' c' s' V' U' : C} [ExactPairing v v'] [ExactPairing A A']
  [ExactPairing d d'] [ExactPairing h h'] [ExactPairing B B'] [ExactPairing l l']
  [ExactPairing c c'] [ExactPairing s s'] [ExactPairing V V'] [ExactPairing U U']

/-- The mate of the way of a strand through a cell. -/
theorem rightMate_throughCell (x₀ : v ⟶ A ⊗ d) (x₁ : d ⟶ h ⊗ B) (y : h ⟶ l ⊗ V) (x₂ : A ⊗ l ⟶ c)
    (κ : c ⊗ V ⟶ U ⊗ c) (x₃ : c ⊗ B ⟶ s) :
    rightMate v v' (U ⊗ s) (s' ⊗ U') (throughCell x₀ x₁ y x₂ κ x₃) =
      rightMate (c ⊗ B) (B' ⊗ c') s s' x₃ ▷ U' ≫ (α_ B' c' U').hom ≫
        B' ◁ (rightMate (c ⊗ V) (V' ⊗ c') (U ⊗ c) (c' ⊗ U') κ ≫
          V' ◁ rightMate (A ⊗ l) (l' ⊗ A') c c' x₂ ≫ (α_ V' l' A').inv ≫
          rightMate h h' (l ⊗ V) (V' ⊗ l') y ▷ A') ≫ (α_ B' h' A').inv ≫
        rightMate d d' (h ⊗ B) (B' ⊗ h') x₁ ▷ A' ≫ rightMate v v' (A ⊗ d) (d' ⊗ A') x₀ := by
  rw [throughCell, rightMate_comp (Y' := d' ⊗ A'), rightMate_comp (Y' := (B' ⊗ h') ⊗ A'),
    rightMate_comp (Y' := (B' ⊗ V' ⊗ l') ⊗ A'), rightMate_comp (Y' := B' ⊗ (V' ⊗ l') ⊗ A'),
    rightMate_comp (Y' := B' ⊗ V' ⊗ l' ⊗ A'), rightMate_comp (Y' := B' ⊗ V' ⊗ c'),
    rightMate_comp (Y' := B' ⊗ c' ⊗ U'), rightMate_comp (Y' := (B' ⊗ c') ⊗ U')]
  simp only [rightMate_whiskerRight, rightMate_whiskerLeft, rightMate_associator_inv,
    rightMate_associator_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_middle_assoc]

/-- The mate of the way of a strand back through a cell. -/
theorem rightMate_backThroughCell (x₃ : s ⟶ c ⊗ B) (κ : U ⊗ c ⟶ c ⊗ V) (x₂ : c ⟶ A ⊗ l)
    (y : l ⊗ V ⟶ h) (x₁ : h ⊗ B ⟶ d) (x₀ : A ⊗ d ⟶ v) :
    rightMate (U ⊗ s) (s' ⊗ U') v v' (backThroughCell x₃ κ x₂ y x₁ x₀) =
      rightMate (A ⊗ d) (d' ⊗ A') v v' x₀ ≫ rightMate (h ⊗ B) (B' ⊗ h') d d' x₁ ▷ A' ≫
        (α_ B' h' A').hom ≫ B' ◁ (rightMate (l ⊗ V) (V' ⊗ l') h h' y ▷ A' ≫ (α_ V' l' A').hom ≫
          V' ◁ rightMate c c' (A ⊗ l) (l' ⊗ A') x₂ ≫
          rightMate (U ⊗ c) (c' ⊗ U') (c ⊗ V) (V' ⊗ c') κ) ≫ (α_ B' c' U').inv ≫
        rightMate s s' (c ⊗ B) (B' ⊗ c') x₃ ▷ U' := by
  rw [backThroughCell, rightMate_comp (Y' := (B' ⊗ c') ⊗ U'), rightMate_comp (Y' := B' ⊗ c' ⊗ U'),
    rightMate_comp (Y' := B' ⊗ V' ⊗ c'), rightMate_comp (Y' := B' ⊗ V' ⊗ l' ⊗ A'),
    rightMate_comp (Y' := B' ⊗ (V' ⊗ l') ⊗ A'), rightMate_comp (Y' := (B' ⊗ V' ⊗ l') ⊗ A'),
    rightMate_comp (Y' := (B' ⊗ h') ⊗ A'), rightMate_comp (Y' := d' ⊗ A')]
  simp only [rightMate_whiskerRight, rightMate_whiskerLeft, rightMate_associator_inv,
    rightMate_associator_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_naturality_middle_assoc]

end Mate

section Crossing

variable {G : Type w'} [Group G] [Preadditive C] {γ : Grading G C} {g : G} {V : γ.GCentre}
  (cr : Crossing γ g V) (hA : γ.component g A) (hl : γ.component 1 l)
  (hc : γ.component g c) (hAl : γ.component g (A ⊗ l))

include hAl in
/-- The way behind the cut is that between the sides. -/
theorem throughCell_eq (x₀ : v ⟶ A ⊗ d) (x₁ : d ⟶ h ⊗ B) (y : h ⟶ l ⊗ V.1) (x₂ : A ⊗ l ⟶ c)
    (x₃ : c ⊗ B ⟶ s) : throughCell x₀ x₁ y x₂ (cr.e c hc).hom x₃ =
      betweenSides x₀ x₁ (y ≫ (V.2.β l hl).inv) (cr.e A hA).hom x₂ x₃ := by
  have h := cr.natural hAl hc x₂
  rw [cr.tensor_right A l hA hl hAl] at h
  have h₁ := congrArg (· ▷ B) h
  simp only [comp_whiskerRight, Category.assoc] at h₁
  rw [throughCell, betweenSides, reassoc_of% h₁]
  simp

include hAl in
/-- The way back behind the cut is that between the sides. -/
theorem backThroughCell_eq (x₃ : s ⟶ c ⊗ B) (x₂ : c ⟶ A ⊗ l) (y : l ⊗ V.1 ⟶ h) (x₁ : h ⊗ B ⟶ d)
    (x₀ : A ⊗ d ⟶ v) : backThroughCell x₃ (cr.e c hc).inv x₂ y x₁ x₀ =
      backBetweenSides x₃ x₂ (cr.e A hA).inv ((V.2.β l hl).hom ≫ y) x₁ x₀ := by
  have h₀ : (cr.e (A ⊗ l) hAl).inv = (α_ cr.pt.1 A l).inv ≫ (cr.e A hA).inv ▷ l ≫
      (α_ A V.1 l).hom ≫ A ◁ (V.2.β l hl).hom ≫ (α_ A l V.1).inv := by
    rw [← cancel_epi (cr.e (A ⊗ l) hAl).hom, Iso.hom_inv_id, cr.tensor_right A l hA hl hAl]
    simp
  have h := cr.inv_natural hc hAl x₂
  rw [h₀] at h
  have h₁ := congrArg (· ▷ B) h.symm
  simp only [comp_whiskerRight] at h₁
  rw [backThroughCell, backBetweenSides, reassoc_of% h₁]
  simp

end Crossing

end FurtherTheorems.GraphHQFT

end
