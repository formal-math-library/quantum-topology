import Canon.Lemmas.FurtherTheory.SphereLinkValue.CutNumber
import Canon.Lemmas.FurtherTheory.SphereLinkValue.PairExchange

/-!
# The order of the pairs of ends

Two pairs of strands that pass each other act on the powers of the coend by the braiding, which
fixes the powers of a point.

## Main results

* `FurtherTheory.Carries.strands_tensor`, `FurtherTheory.Carries.split`,
  `FurtherTheory.Carries.cross`: passive pairs of strands.
* `FurtherTheory.exists_carries_swapAt`: the exchange of two neighbouring pairs.
-/

universe v u

open Lyubashenko CategoryTheory MonoidalCategory TangleB Autonomous TangleB.RibbonCat

namespace FurtherTheory

section Coherence

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- Passive factors on the left of a morphism. -/
theorem passive_coherence (P Q : D) {V W : D} (φ : V ⟶ W) :
    (P ◁ (Q ◁ (λ_ V).inv ≫ (α_ Q (𝟙_ D) V).inv) ≫ (α_ P (Q ⊗ 𝟙_ D) V).inv) ≫
      (𝟙 (P ⊗ Q ⊗ 𝟙_ D) ⊗ₘ φ) ≫
        (α_ P (Q ⊗ 𝟙_ D) W).hom ≫ P ◁ ((α_ Q (𝟙_ D) W).hom ≫ Q ◁ (λ_ W).hom) = P ◁ Q ◁ φ := by
  monoidal

theorem passive_comp {P Q V W F K L : D} {φ : V ⟶ W} {l : W ⟶ L} {l' : V ⟶ K} {G : K ⟶ L}
    (h : φ ≫ l = l' ≫ G) (j : P ⊗ Q ⟶ F) :
    P ◁ Q ◁ φ ≫ (α_ P Q W).inv ≫ (j ⊗ₘ l) = ((α_ P Q V).inv ≫ (j ⊗ₘ l')) ≫ F ◁ G := by
  rw [associator_inv_naturality_right_assoc, MonoidalCategory.tensorHom_def',
    MonoidalCategory.tensorHom_def', ← MonoidalCategory.whiskerLeft_comp_assoc, h,
    Category.assoc, Category.assoc, ← whisker_exchange]
  simp

/-- Passive factors on the right of a morphism from one pair to two pairs. -/
theorem split_coherence {P Q P' Q' R' S' F V W : D}
    {φ : P ⊗ Q ⊗ 𝟙_ D ⟶ P' ⊗ Q' ⊗ R' ⊗ S' ⊗ 𝟙_ D} {j : P ⊗ Q ⟶ F} {j₀ : P' ⊗ Q' ⟶ F}
    {j₁ : R' ⊗ S' ⟶ F} {H : F ⊗ 𝟙_ D ⟶ F ⊗ F ⊗ 𝟙_ D}
    (h : φ ≫ (α_ P' Q' _).inv ≫ (j₀ ⊗ₘ ((α_ R' S' _).inv ≫ (j₁ ⊗ₘ 𝟙 (𝟙_ D)))) =
      ((α_ P Q _).inv ≫ (j ⊗ₘ 𝟙 (𝟙_ D))) ≫ H) (l : V ⟶ W) :
    ((P ◁ (Q ◁ (λ_ V).inv ≫ (α_ Q (𝟙_ D) V).inv) ≫ (α_ P (Q ⊗ 𝟙_ D) V).inv) ≫
      (φ ⊗ₘ 𝟙 V) ≫ (α_ P' (Q' ⊗ R' ⊗ S' ⊗ 𝟙_ D) V).hom ≫
        P' ◁ ((α_ Q' (R' ⊗ S' ⊗ 𝟙_ D) V).hom ≫ Q' ◁ ((α_ R' (S' ⊗ 𝟙_ D) V).hom ≫
          R' ◁ ((α_ S' (𝟙_ D) V).hom ≫ S' ◁ (λ_ V).hom)))) ≫
      (α_ P' Q' (R' ⊗ S' ⊗ V)).inv ≫ (j₀ ⊗ₘ ((α_ R' S' V).inv ≫ (j₁ ⊗ₘ l))) =
    ((α_ P Q V).inv ≫ (j ⊗ₘ l)) ≫ (𝟙 _ ⊗≫ H ▷ W ⊗≫ 𝟙 _) := by
  calc _ = 𝟙 _ ⊗≫ (φ ≫ (α_ P' Q' _).inv ≫ (j₀ ⊗ₘ ((α_ R' S' _).inv ≫ (j₁ ⊗ₘ 𝟙 (𝟙_ D))))) ▷ V ⊗≫
        (F ⊗ F) ◁ l ⊗≫ 𝟙 _ := by
        simp only [MonoidalCategory.tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ j ▷ V ⊗≫ (H ▷ V ≫ (F ⊗ F ⊗ 𝟙_ D) ◁ l) ⊗≫ 𝟙 _ := by
        rw [h]
        simp only [MonoidalCategory.tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ (j ▷ V ≫ F ◁ l) ⊗≫ H ▷ W ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        simp only [MonoidalCategory.tensorHom_def]
        monoidal

/-- Passive factors on the right of a morphism between two pairs and two pairs. -/
theorem cross_coherence {P Q R S P' Q' R' S' F V W : D}
    {φ : P ⊗ Q ⊗ R ⊗ S ⊗ 𝟙_ D ⟶ P' ⊗ Q' ⊗ R' ⊗ S' ⊗ 𝟙_ D} {j : P ⊗ Q ⟶ F} {j' : R ⊗ S ⟶ F}
    {j₀ : P' ⊗ Q' ⟶ F} {j₁ : R' ⊗ S' ⟶ F} {H : F ⊗ F ⊗ 𝟙_ D ⟶ F ⊗ F ⊗ 𝟙_ D}
    (h : φ ≫ (α_ P' Q' _).inv ≫ (j₀ ⊗ₘ ((α_ R' S' _).inv ≫ (j₁ ⊗ₘ 𝟙 (𝟙_ D)))) =
      ((α_ P Q _).inv ≫ (j ⊗ₘ ((α_ R S _).inv ≫ (j' ⊗ₘ 𝟙 (𝟙_ D))))) ≫ H) (l : V ⟶ W) :
    ((P ◁ (Q ◁ (R ◁ (S ◁ (λ_ V).inv ≫ (α_ S (𝟙_ D) V).inv) ≫ (α_ R (S ⊗ 𝟙_ D) V).inv) ≫
        (α_ Q (R ⊗ S ⊗ 𝟙_ D) V).inv) ≫ (α_ P (Q ⊗ R ⊗ S ⊗ 𝟙_ D) V).inv) ≫
      (φ ⊗ₘ 𝟙 V) ≫ (α_ P' (Q' ⊗ R' ⊗ S' ⊗ 𝟙_ D) V).hom ≫
        P' ◁ ((α_ Q' (R' ⊗ S' ⊗ 𝟙_ D) V).hom ≫ Q' ◁ ((α_ R' (S' ⊗ 𝟙_ D) V).hom ≫
          R' ◁ ((α_ S' (𝟙_ D) V).hom ≫ S' ◁ (λ_ V).hom)))) ≫
      (α_ P' Q' (R' ⊗ S' ⊗ V)).inv ≫ (j₀ ⊗ₘ ((α_ R' S' V).inv ≫ (j₁ ⊗ₘ l))) =
    ((α_ P Q (R ⊗ S ⊗ V)).inv ≫ (j ⊗ₘ ((α_ R S V).inv ≫ (j' ⊗ₘ l)))) ≫
      (𝟙 _ ⊗≫ H ▷ W ⊗≫ 𝟙 _) := by
  calc _ = 𝟙 _ ⊗≫ (φ ≫ (α_ P' Q' _).inv ≫ (j₀ ⊗ₘ ((α_ R' S' _).inv ≫ (j₁ ⊗ₘ 𝟙 (𝟙_ D))))) ▷ V ⊗≫
        (F ⊗ F) ◁ l ⊗≫ 𝟙 _ := by
        simp only [MonoidalCategory.tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ j ▷ (R ⊗ S ⊗ V) ⊗≫ F ◁ j' ▷ V ⊗≫ (H ▷ V ≫ (F ⊗ F ⊗ 𝟙_ D) ◁ l) ⊗≫ 𝟙 _ := by
        rw [h]
        simp only [MonoidalCategory.tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ j ▷ (R ⊗ S ⊗ V) ⊗≫ F ◁ (j' ▷ V ≫ F ◁ l) ⊗≫ H ▷ W ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        simp only [MonoidalCategory.tensorHom_def]
        monoidal

end Coherence

section Carries

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

/-- A passive pair on the left. -/
theorem Carries.strands_tensor {a b : ℕ} {g : FramedHom (cutWord a) (cutWord b)}
    {G : BraidRep.tensorPow F a ⟶ BraidRep.tensorPow F b} (hG : Carries θ i g G) :
    Carries (a := a + 1) (b := b + 1) θ i
      (FramedHom.stacking.tensor (FramedHom.strands [false, true]) g) (F ◁ G) := by
  intro X
  obtain ⟨Y, φ, hφ, e⟩ := hG fun j => X j.succ
  have h := (FramedHom.hasValue_strands θ [((ᘁ(X 0) : C), false), ((ᘁ(X 0) : C), true)] rfl).tensor
    hφ
  refine ⟨Fin.cons (X 0) Y, _, h, ?_⟩
  rw [lineLegs_succ, lineLegs_succ]
  exact (congrArg (· ≫ _) (passive_coherence ((ᘁ(X 0) : C)ᘁ : C) (ᘁ(X 0) : C) φ)).trans
    (passive_comp e (endLeg i (X 0)))

omit [BraidedCategory C] in
theorem lineLegs_zero (X : Fin 0 → C) : lineLegs i 0 X = 𝟙 (𝟙_ C) := Category.id_comp _

/-- Passive pairs on the right of a tangle from one pair to two pairs. -/
theorem Carries.split {d : FramedHom (cutWord 1) (cutWord 2)}
    {H : F ⊗ 𝟙_ C ⟶ F ⊗ F ⊗ 𝟙_ C} (hd : Carries θ i d H) (m : ℕ) :
    Carries (a := m + 1) (b := m + 2) θ i
      (FramedHom.stacking.tensor d (FramedHom.strands (cutWord m)))
      (𝟙 (F ⊗ BraidRep.tensorPow F m) ⊗≫ H ▷ BraidRep.tensorPow F m ⊗≫
        𝟙 (F ⊗ F ⊗ BraidRep.tensorPow F m)) := by
  intro X
  obtain ⟨Y, φ, hφ, e⟩ := hd fun _ => X 0
  have h := hφ.tensor (FramedHom.hasValue_strands θ (cutColours m fun j => X j.succ)
    (cutColours_map_snd m _))
  refine ⟨Fin.cons (Y 0) (Fin.cons (Y 1) fun j => X j.succ), _, h, ?_⟩
  rw [lineLegs_succ, lineLegs_succ, lineLegs_succ]
  rw [lineLegs_succ, lineLegs_succ, lineLegs_succ, lineLegs_zero, lineLegs_zero] at e
  exact split_coherence e (lineLegs i m fun j => X j.succ)

/-- Passive pairs on the right of a tangle from two pairs to two pairs. -/
theorem Carries.cross {d : FramedHom (cutWord 2) (cutWord 2)}
    {H : F ⊗ F ⊗ 𝟙_ C ⟶ F ⊗ F ⊗ 𝟙_ C} (hd : Carries θ i d H) (m : ℕ) :
    Carries (a := m + 2) (b := m + 2) θ i
      (FramedHom.stacking.tensor d (FramedHom.strands (cutWord m)))
      (𝟙 (F ⊗ F ⊗ BraidRep.tensorPow F m) ⊗≫ H ▷ BraidRep.tensorPow F m ⊗≫
        𝟙 (F ⊗ F ⊗ BraidRep.tensorPow F m)) := by
  intro X
  obtain ⟨Y, φ, hφ, e⟩ := hd ![X 0, X 1]
  have h := hφ.tensor (FramedHom.hasValue_strands θ (cutColours m fun j => X j.succ.succ)
    (cutColours_map_snd m _))
  refine ⟨Fin.cons (Y 0) (Fin.cons (Y 1) fun j => X j.succ.succ), _, h, ?_⟩
  rw [lineLegs_succ, lineLegs_succ, lineLegs_succ, lineLegs_succ]
  rw [lineLegs_succ, lineLegs_succ, lineLegs_succ, lineLegs_succ, lineLegs_zero, lineLegs_zero] at e
  exact cross_coherence e (lineLegs i m fun j => X j.succ.succ)

omit [RigidCategory C] in
/-- The composite of the rules for a pair of strands that passes another strand. -/
theorem pass_coherence (P Q R : C) :
    ((P ◁ (λ_ (Q ⊗ R ⊗ 𝟙_ C)).inv ≫ (α_ P (𝟙_ C) (Q ⊗ R ⊗ 𝟙_ C)).inv) ≫
      (𝟙 (P ⊗ 𝟙_ C) ⊗ₘ (Q ◁ (ρ_ R).hom ≫ (β_ Q R).hom ≫ R ◁ (ρ_ Q).inv)) ≫
        (α_ P (𝟙_ C) (R ⊗ Q ⊗ 𝟙_ C)).hom ≫ P ◁ (λ_ (R ⊗ Q ⊗ 𝟙_ C)).hom) ≫
    (P ◁ (R ◁ (λ_ (Q ⊗ 𝟙_ C)).inv ≫ (α_ R (𝟙_ C) (Q ⊗ 𝟙_ C)).inv) ≫
        (α_ P (R ⊗ 𝟙_ C) (Q ⊗ 𝟙_ C)).inv) ≫
      ((P ◁ (ρ_ R).hom ≫ (β_ P R).hom ≫ R ◁ (ρ_ P).inv) ⊗ₘ 𝟙 (Q ⊗ 𝟙_ C)) ≫
        (α_ R (P ⊗ 𝟙_ C) (Q ⊗ 𝟙_ C)).hom ≫
          R ◁ ((α_ P (𝟙_ C) (Q ⊗ 𝟙_ C)).hom ≫ P ◁ (λ_ (Q ⊗ 𝟙_ C)).hom) =
    𝟙 (P ⊗ Q ⊗ R ⊗ 𝟙_ C) ⊗≫ (β_ (P ⊗ Q) R).hom ⊗≫ 𝟙 (R ⊗ P ⊗ Q ⊗ 𝟙_ C) := by
  rw [BraidedCategory.braiding_tensor_left_hom]
  monoidal

/-- The value of a pair of strands that passes another strand. -/
theorem hasValue_pairPass (θ : 𝟭 C ≅ 𝟭 C) (A A' B : C) (s : Bool) :
    FramedHom.HasValue θ (pairPass s) [(A, false), (A', true), (B, s)]
      [(B, s), (A, false), (A', true)]
      (𝟙 ((Aᘁ : C) ⊗ A' ⊗ signedObj (B, s) ⊗ 𝟙_ C) ⊗≫
        (β_ ((Aᘁ : C) ⊗ A') (signedObj (B, s))).hom ⊗≫
          𝟙 (signedObj (B, s) ⊗ (Aᘁ : C) ⊗ A' ⊗ 𝟙_ C)) := by
  have h₁ : FramedHom.HasValue θ (FramedHom.crossing true true s) [(A', true), (B, s)]
      [(B, s), (A', true)] _ := fun P hP => hP.2.1 true s A' B
  have h₂ : FramedHom.HasValue θ (FramedHom.crossing true false s) [(A, false), (B, s)]
      [(B, s), (A, false)] _ := fun P hP => hP.2.1 false s A B
  have h := ((FramedHom.hasValue_strands θ [(A, false)] rfl).tensor h₁).comp
    (h₂.tensor (FramedHom.hasValue_strands θ [(A', true)] rfl))
  exact (congrArg (FramedHom.HasValue θ (pairPass s) [(A, false), (A', true), (B, s)]
      [(B, s), (A, false), (A', true)]) (pass_coherence (Aᘁ : C) A' (signedObj (B, s)))).mp h

omit [RigidCategory C] in
/-- The composite of the rules for a pair of strands that passes another pair. -/
theorem cross_pairs_coherence (P Q R S : C) :
    ((P ◁ (Q ◁ (R ◁ (λ_ (S ⊗ 𝟙_ C)).inv ≫ (α_ R (𝟙_ C) (S ⊗ 𝟙_ C)).inv) ≫
          (α_ Q (R ⊗ 𝟙_ C) (S ⊗ 𝟙_ C)).inv) ≫ (α_ P (Q ⊗ R ⊗ 𝟙_ C) (S ⊗ 𝟙_ C)).inv) ≫
        ((𝟙 (P ⊗ Q ⊗ R ⊗ 𝟙_ C) ⊗≫ (β_ (P ⊗ Q) R).hom ⊗≫ 𝟙 (R ⊗ P ⊗ Q ⊗ 𝟙_ C)) ⊗ₘ
          𝟙 (S ⊗ 𝟙_ C)) ≫
        (α_ R (P ⊗ Q ⊗ 𝟙_ C) (S ⊗ 𝟙_ C)).hom ≫
          R ◁ ((α_ P (Q ⊗ 𝟙_ C) (S ⊗ 𝟙_ C)).hom ≫
            P ◁ ((α_ Q (𝟙_ C) (S ⊗ 𝟙_ C)).hom ≫ Q ◁ (λ_ (S ⊗ 𝟙_ C)).hom))) ≫
      (R ◁ (λ_ (P ⊗ Q ⊗ S ⊗ 𝟙_ C)).inv ≫ (α_ R (𝟙_ C) (P ⊗ Q ⊗ S ⊗ 𝟙_ C)).inv) ≫
        (𝟙 (R ⊗ 𝟙_ C) ⊗ₘ
          (𝟙 (P ⊗ Q ⊗ S ⊗ 𝟙_ C) ⊗≫ (β_ (P ⊗ Q) S).hom ⊗≫ 𝟙 (S ⊗ P ⊗ Q ⊗ 𝟙_ C))) ≫
        (α_ R (𝟙_ C) (S ⊗ P ⊗ Q ⊗ 𝟙_ C)).hom ≫ R ◁ (λ_ (S ⊗ P ⊗ Q ⊗ 𝟙_ C)).hom =
    𝟙 (P ⊗ Q ⊗ R ⊗ S ⊗ 𝟙_ C) ⊗≫ (β_ (P ⊗ Q) (R ⊗ S)).hom ⊗≫ 𝟙 (R ⊗ S ⊗ P ⊗ Q ⊗ 𝟙_ C) := by
  rw [BraidedCategory.braiding_tensor_right_hom]
  generalize (β_ (P ⊗ Q) R).hom = c
  generalize (β_ (P ⊗ Q) S).hom = d
  monoidal

/-- The value of a pair of strands that passes another pair. -/
theorem hasValue_pairCross (θ : 𝟭 C ≅ 𝟭 C) (A A' B B' : C) :
    FramedHom.HasValue θ pairCross [(A, false), (A', true), (B, false), (B', true)]
      [(B, false), (B', true), (A, false), (A', true)]
      (𝟙 ((Aᘁ : C) ⊗ A' ⊗ (Bᘁ : C) ⊗ B' ⊗ 𝟙_ C) ⊗≫
        (β_ ((Aᘁ : C) ⊗ A') ((Bᘁ : C) ⊗ B')).hom ⊗≫
          𝟙 ((Bᘁ : C) ⊗ B' ⊗ (Aᘁ : C) ⊗ A' ⊗ 𝟙_ C)) := by
  have h := ((hasValue_pairPass θ A A' B false).tensor
    (FramedHom.hasValue_strands θ [(B', true)] rfl)).comp
      ((FramedHom.hasValue_strands θ [(B, false)] rfl).tensor (hasValue_pairPass θ A A' B' true))
  exact (congrArg (FramedHom.HasValue θ pairCross [(A, false), (A', true), (B, false), (B', true)]
      [(B, false), (B', true), (A, false), (A', true)])
        (cross_pairs_coherence (Aᘁ : C) A' (Bᘁ : C) B')).mp h

omit [RigidCategory C] in
theorem cross_legs_coherence {P Q R S : C} (j : P ⊗ Q ⟶ F) (j' : R ⊗ S ⟶ F) :
    (𝟙 (P ⊗ Q ⊗ R ⊗ S ⊗ 𝟙_ C) ⊗≫ (β_ (P ⊗ Q) (R ⊗ S)).hom ⊗≫ 𝟙 (R ⊗ S ⊗ P ⊗ Q ⊗ 𝟙_ C)) ≫
        (α_ R S _).inv ≫ (j' ⊗ₘ ((α_ P Q _).inv ≫ (j ⊗ₘ 𝟙 (𝟙_ C)))) =
      ((α_ P Q _).inv ≫ (j ⊗ₘ ((α_ R S _).inv ≫ (j' ⊗ₘ 𝟙 (𝟙_ C))))) ≫
        F ◁ (ρ_ F).hom ≫ (β_ F F).hom ≫ F ◁ (ρ_ F).inv := by
  have h : (j ⊗ₘ j') ≫ (β_ F F).hom = (β_ (P ⊗ Q) (R ⊗ S)).hom ≫ (j' ⊗ₘ j) :=
    BraidedCategory.braiding_naturality j j'
  calc _ = 𝟙 _ ⊗≫ ((β_ (P ⊗ Q) (R ⊗ S)).hom ≫ (j' ⊗ₘ j)) ⊗≫ 𝟙 _ := by
        generalize (β_ (P ⊗ Q) (R ⊗ S)).hom = c
        simp only [MonoidalCategory.tensorHom_def]
        monoidal
    _ = _ := by
        rw [← h]
        generalize (β_ F F).hom = c
        simp only [MonoidalCategory.tensorHom_def]
        monoidal

/-- Two pairs that pass each other act on the powers of the coend by the braiding. -/
theorem carries_pairCross : Carries (a := 2) (b := 2) θ i pairCross
    (F ◁ (ρ_ F).hom ≫ (β_ F F).hom ≫ F ◁ (ρ_ F).inv : F ⊗ F ⊗ 𝟙_ C ⟶ F ⊗ F ⊗ 𝟙_ C) := by
  intro X
  refine ⟨![X 1, X 0], _, hasValue_pairCross θ (ᘁ(X 0) : C) (ᘁ(X 0) : C) (ᘁ(X 1) : C)
    (ᘁ(X 1) : C), ?_⟩
  rw [lineLegs_succ, lineLegs_succ, lineLegs_succ, lineLegs_succ, lineLegs_zero, lineLegs_zero]
  exact cross_legs_coherence (endLeg i (X 0)) (endLeg i (X 1))

omit [RigidCategory C] in
/-- Two points are fixed by the braiding. -/
theorem points_coherence (Λ : 𝟙_ C ⟶ F) {W : C} (p : 𝟙_ C ⟶ W) :
    ((λ_ (𝟙_ C)).inv ≫ (Λ ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (Λ ⊗ₘ p)))) ≫
      (𝟙 (F ⊗ F ⊗ W) ⊗≫ (F ◁ (ρ_ F).hom ≫ (β_ F F).hom ≫ F ◁ (ρ_ F).inv) ▷ W ⊗≫
        𝟙 (F ⊗ F ⊗ W)) = (λ_ (𝟙_ C)).inv ≫ (Λ ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (Λ ⊗ₘ p))) := by
  have h : (Λ ⊗ₘ Λ) ≫ (β_ F F).hom = Λ ⊗ₘ Λ := by
    rw [BraidedCategory.braiding_naturality, braiding_tensorUnit_left, unitors_equal,
      Iso.hom_inv_id, Category.id_comp]
  calc _ = 𝟙 _ ⊗≫ (𝟙_ C ⊗ 𝟙_ C) ◁ p ⊗≫ ((Λ ⊗ₘ Λ) ≫ (β_ F F).hom) ▷ W ⊗≫ 𝟙 _ := by
        generalize (β_ F F).hom = c
        simp only [MonoidalCategory.tensorHom_def']
        monoidal
    _ = _ := by
        rw [h]
        simp only [MonoidalCategory.tensorHom_def']
        monoidal

variable (θ i) in
/-- **The order of the pairs is not seen** by the power of a point. -/
theorem exists_carries_swapAt (Λ : 𝟙_ C ⟶ F) : ∀ {k m : ℕ}, k + 2 ≤ m →
    ∃ G : BraidRep.tensorPow F m ⟶ BraidRep.tensorPow F m,
      Carries θ i (swapAt k m) G ∧ powPoint Λ m ≫ G = powPoint Λ m
  | 0, m + 2, _ => ⟨_, carries_pairCross.cross m, points_coherence Λ (powPoint Λ m)⟩
  | k + 1, m + 1, h => by
    obtain ⟨G, hG, e⟩ := exists_carries_swapAt Λ (Nat.le_of_succ_le_succ h)
    refine ⟨_, hG.strands_tensor, ?_⟩
    have h' : (Λ ⊗ₘ powPoint Λ m) ≫ F ◁ G = Λ ⊗ₘ powPoint Λ m := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, e]
    exact (Category.assoc _ _ _).trans (congrArg ((λ_ (𝟙_ C)).inv ≫ ·) h')

end Carries

end FurtherTheory
