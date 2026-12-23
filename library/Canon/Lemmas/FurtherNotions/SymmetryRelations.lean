import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval
import Canon.Lemmas.FurtherNotions.ParagraphValues
import Canon.FurtherNotions.UnorientedPresentation

/-!
# The relations of the symmetry generators

Take values of the generators of the unoriented bordism bicategory in a symmetric monoidal
bicategory, with elbows `R : 1 → X ⊗ X` and `L : X ⊗ X → 1`. They satisfy the seven relations of the
symmetry generators exactly when each elbow is isomorphic to the elbow turned by the braiding of
`X ⊗ X`, this isomorphism applied twice is the syllepsis, and the isomorphisms of the two elbows
agree before a death. If the Morse relations hold too, the last condition says the same as their
agreement after a cosaddle.

## Main results

* `FurtherNotions.UnorientedBordism.forall_symmetryRelation_iff`: what the seven relations say.
* `FurtherNotions.UnorientedBordism.death_symmetry_iff_cosaddle_symmetry`: the symmetry generators of
  the two elbows agree before a death exactly when they agree after a cosaddle.
-/

open CategoryTheory CategoryTheory.Bicategory Bordism Bordism.BordTwo

universe w v u

namespace FurtherNotions

section Bicategory

variable {B : Type*} [Bicategory B] {a b : B}

/-- Let `l` be left adjoint to `r`, and let `σr` and `σl` absorb an endomorphism `h` into `r` and
into `l`. If they agree after the unit, they agree under the counit. -/
theorem counit_pasting_of_unit_pasting {l : b ⟶ a} {r : a ⟶ b} {h : b ⟶ b}
    (adj : Bicategory.Adjunction l r) (σr : r ≫ h ⟶ r) (σl : h ≫ l ⟶ l)
    (e : (λ_ h).inv ≫ adj.unit ▷ h ≫ (α_ l r h).hom ≫ l ◁ σr =
      (ρ_ h).inv ≫ h ◁ adj.unit ≫ (α_ h l r).inv ≫ σl ▷ r) :
    r ◁ σl ≫ adj.counit = (α_ r h l).inv ≫ σr ▷ l ≫ adj.counit := by
  rw [eq_mate_of_unit_pasting adj σr σl e]
  symm
  calc (α_ r h l).inv ≫ ((ρ_ (r ≫ h)).inv ≫ (r ≫ h) ◁ adj.unit ≫ (α_ (r ≫ h) l r).inv ≫
        ((α_ r h l).hom ≫ r ◁ σl ≫ adj.counit) ▷ r ≫ (λ_ r).hom) ▷ l ≫ adj.counit
      = 𝟙 _ ⊗≫ r ◁ h ◁ adj.unit ▷ l ⊗≫ r ◁ σl ▷ r ▷ l ⊗≫
          (adj.counit ▷ (r ≫ l) ≫ 𝟙 a ◁ adj.counit) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ r ◁ h ◁ adj.unit ▷ l ⊗≫ r ◁ (σl ▷ (r ≫ l) ≫ l ◁ adj.counit) ⊗≫
          adj.counit ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ r ◁ h ◁ leftZigzag adj.unit adj.counit ⊗≫ r ◁ σl ⊗≫ adj.counit ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, leftZigzag]; bicategory
    _ = _ := by rw [adj.left_triangle]; bicategory

/-- The pasting of two applications of `σ : r ≫ h ⟶ r` is that of the inverse of an isomorphism
`𝟙 ≅ h ≫ h` exactly when the two composites agree. -/
theorem square_pasting_iff_right {r : a ⟶ b} {h : b ⟶ b} (σ : r ≫ h ⟶ r) (s : 𝟙 b ≅ h ≫ h) :
    (σ ▷ h ≫ r ◁ 𝟙 h) ≫ σ =
        ((α_ r h h).symm.inv ≫ 𝟙 r ▷ (h ≫ h) ≫ r ◁ s.inv) ≫ (ρ_ r).hom ↔
      σ ▷ h ≫ σ = (α_ r h h).hom ≫ r ◁ s.inv ≫ (ρ_ r).hom := by
  simp

/-- The pasting of two applications of `σ : h ≫ l ⟶ l` is that of the inverse of an isomorphism
`𝟙 ≅ h ≫ h` exactly when the two composites agree. -/
theorem square_pasting_iff_left {h : a ⟶ a} {l : a ⟶ b} (σ : h ≫ l ⟶ l) (s : 𝟙 a ≅ h ≫ h) :
    (𝟙 h ▷ (h ≫ l) ≫ h ◁ σ) ≫ σ =
        ((α_ h h l).symm.hom ≫ s.inv ▷ l ≫ 𝟙 a ◁ 𝟙 l) ≫ (λ_ l).hom ↔
      h ◁ σ ≫ σ = (α_ h h l).inv ≫ s.inv ▷ l ≫ (λ_ l).hom := by
  simp

end Bicategory

namespace UnorientedBordism

variable {N : SymMonBicat.{w, v, u}} {o : PUnit.{2} → N.carrier}
  {m : ∀ {a b : FreeMonoidalCategory PUnit.{2}}, BordTwoGen₁ a b →
    (N.evalWord o a ⟶ N.evalWord o b)}
  (t : ∀ {a b : FreeMonoidalCategory PUnit.{2}} {f g : BinarySentence BordTwoGen₁ a b},
    Generator f g → (N.evalSentence o m f ⟶ N.evalSentence o m g))

/-- Values of the generators of the unoriented bordism bicategory, in any symmetric monoidal
bicategory, satisfy the seven relations of the symmetry generators if and only if

* for each elbow, the values of its two symmetry generators are inverse isomorphisms between the
  elbow and the elbow turned by the braiding of two points;
* for each elbow, this isomorphism applied twice is the syllepsis;
* the isomorphisms of the two elbows agree before a death. -/
theorem forall_symmetryRelation_iff :
    (∀ {a b : FreeMonoidalCategory PUnit.{2}} {f g : BinarySentence BordTwoGen₁ a b}
        (r s : Paragraph @Generator f g), SymmetryRelation r s →
          N.evalParagraph o m t r = N.evalParagraph o m t s) ↔
      (t .symmetryR ≫ t .symmetryRInv = 𝟙 _ ∧ t .symmetryRInv ≫ t .symmetryR = 𝟙 _) ∧
      (t .symmetryL ≫ t .symmetryLInv = 𝟙 _ ∧ t .symmetryLInv ≫ t .symmetryL = 𝟙 _) ∧
      (t .symmetryR ▷ N.evalSentence o m swap ≫ t .symmetryR =
        (α_ (m .left) (N.evalSentence o m swap) (N.evalSentence o m swap)).hom ≫
          m .left ◁ (N.symmetric.syllepsis.fullTwistIso (o ⟨⟩) (o ⟨⟩)).hom ≫ (ρ_ (m .left)).hom) ∧
      (N.evalSentence o m swap ◁ t .symmetryL ≫ t .symmetryL =
        (α_ (N.evalSentence o m swap) (N.evalSentence o m swap) (m .right)).inv ≫
          (N.symmetric.syllepsis.fullTwistIso (o ⟨⟩) (o ⟨⟩)).hom ▷ m .right ≫
            (λ_ (m .right)).hom) ∧
      m .left ◁ t .symmetryL ≫ t .death =
        (α_ (m .left) (N.evalSentence o m swap) (m .right)).inv ≫ t .symmetryR ▷ m .right ≫
          t .death := by
  have eR := square_pasting_iff_right (t .symmetryR)
    (N.symmetric.syllepsis.fullTwistIso (o ⟨⟩) (o ⟨⟩)).symm
  have eL := square_pasting_iff_left (t .symmetryL)
    (N.symmetric.syllepsis.fullTwistIso (o ⟨⟩) (o ⟨⟩)).symm
  constructor
  · intro h
    exact ⟨⟨h _ _ .symmetryRInvSymmetryR, h _ _ .symmetryRSymmetryRInv⟩,
      ⟨h _ _ .symmetryLInvSymmetryL, h _ _ .symmetryLSymmetryLInv⟩,
      eR.1 (h _ _ .squareR), eL.1 (h _ _ .squareL),
      (counit_pasting_iff _ _ _).1 (h _ _ .deathSymmetry)⟩
  · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅, h₆, h₇⟩ a b f g r s hrs
    cases hrs with
    | symmetryRSymmetryRInv => exact h₂
    | symmetryRInvSymmetryR => exact h₁
    | symmetryLSymmetryLInv => exact h₄
    | symmetryLInvSymmetryL => exact h₃
    | squareR => exact eR.2 h₅
    | squareL => exact eL.2 h₆
    | deathSymmetry => exact (counit_pasting_iff _ _ _).2 h₇

/-- If the values of the generators satisfy the Morse relations, the values of the symmetry
generators of the two elbows agree before a death exactly when they agree after a cosaddle. -/
theorem death_symmetry_iff_cosaddle_symmetry
    (h : ∀ {a b : FreeMonoidalCategory PUnit.{2}} {f g : BinarySentence BordTwoGen₁ a b}
      (r s : Paragraph @Generator f g), MorseCuspRelation r s →
        N.evalParagraph o m t r = N.evalParagraph o m t s) :
    m .left ◁ t .symmetryL ≫ t .death =
        (α_ (m .left) (N.evalSentence o m swap) (m .right)).inv ≫ t .symmetryR ▷ m .right ≫
          t .death ↔
      (λ_ (N.evalSentence o m swap)).inv ≫ t .cosaddle ▷ N.evalSentence o m swap ≫
          (α_ (m .right) (m .left) (N.evalSentence o m swap)).hom ≫ m .right ◁ t .symmetryR =
        (ρ_ (N.evalSentence o m swap)).inv ≫ N.evalSentence o m swap ◁ t .cosaddle ≫
          (α_ (N.evalSentence o m swap) (m .right) (m .left)).inv ≫ t .symmetryL ▷ m .left :=
  let adj : Bicategory.Adjunction (m .right) (m .left) :=
    { unit := t .cosaddle
      counit := t .death
      left_triangle := leftZigzag_eq_of_pasting _ _ (h _ _ .cosaddleDeath)
      right_triangle := rightZigzag_eq_of_pasting _ _ (h _ _ .deathCosaddle) }
  ⟨unit_pasting_of_counit_pasting adj _ _, counit_pasting_of_unit_pasting adj _ _⟩

end UnorientedBordism

end FurtherNotions
