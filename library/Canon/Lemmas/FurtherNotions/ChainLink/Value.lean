import Canon.Lemmas.FurtherTheory.SphereLinkValue.PairAction
import Canon.Lemmas.FurtherTheory.SphereLinkValue.TurnedCapValue
import Canon.Lemmas.FurtherNotions.ChainLink.Tangle
import Canon.TensorCat.CoendSTransform

/-!
# The number of a chain link

A cap that is linked with the next strand acts on the powers of the coend by the twist, the
monodromy and the counit, that is by the twist and the S-transformation. So the number of a chain of
circles is obtained from the unit of the coend by applying these operators in turn.

## Main results

* `ChainLink.coendUnit_comp_sTransformMinus`: the S-transformation of the unit.
* `ChainLink.cutNumber_chain`: the number of a chain link.
-/

universe v u

open Lyubashenko CategoryTheory MonoidalCategory TangleB Autonomous TangleB.RibbonCat FurtherTheory
open TensorCat

namespace ChainLink

section Coherence

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- The composite of the rules for a cap that is linked with the next strand. -/
theorem step_coherence {P A Q B : D} {t : P ⟶ P} {t' : P ⊗ 𝟙_ D ⟶ P ⊗ 𝟙_ D}
    (h : t' ≫ (ρ_ P).hom = (ρ_ P).hom ≫ t) (c : A ⊗ Q ⟶ Q ⊗ A) (d : Q ⊗ A ⟶ A ⊗ Q)
    (e : P ⊗ A ⟶ 𝟙_ D) :
    ((P ◁ (λ_ _).inv ≫ (α_ P (𝟙_ D) _).inv) ≫
      (t' ⊗ₘ
        ((A ◁ (Q ◁ (λ_ (B ⊗ 𝟙_ D)).inv ≫ (α_ Q (𝟙_ D) (B ⊗ 𝟙_ D)).inv) ≫ (α_ A _ _).inv) ≫
          (((A ◁ (ρ_ Q).hom ≫ c ≫ Q ◁ (ρ_ A).inv) ≫ Q ◁ (ρ_ A).hom ≫ d ≫ A ◁ (ρ_ Q).inv) ⊗ₘ
            𝟙 (B ⊗ 𝟙_ D)) ≫
          (α_ A _ _).hom ≫ A ◁ ((α_ Q (𝟙_ D) (B ⊗ 𝟙_ D)).hom ≫ Q ◁ (λ_ (B ⊗ 𝟙_ D)).hom))) ≫
      (α_ P (𝟙_ D) _).hom ≫ P ◁ (λ_ _).hom) ≫
    (P ◁ (A ◁ (λ_ (Q ⊗ B ⊗ 𝟙_ D)).inv ≫ (α_ A (𝟙_ D) (Q ⊗ B ⊗ 𝟙_ D)).inv) ≫ (α_ P _ _).inv) ≫
      ((P ◁ (ρ_ A).hom ≫ e) ⊗ₘ 𝟙 (Q ⊗ B ⊗ 𝟙_ D)) ≫ (λ_ (Q ⊗ B ⊗ 𝟙_ D)).hom =
    𝟙 _ ⊗≫ t ▷ A ▷ (Q ⊗ B) ⊗≫ P ◁ ((c ≫ d) ▷ B) ⊗≫ e ▷ (Q ⊗ B) ⊗≫ 𝟙 _ := by
  obtain rfl : t' = (ρ_ P).hom ≫ t ≫ (ρ_ P).inv := by
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [MonoidalCategory.tensorHom_def]
  monoidal

/-- The value of a cap that is linked with the next strand, on the objects of two pairs of ends. -/
theorem step_legs {P A Q B F : D} {t : P ⟶ P} {M : A ⊗ Q ⟶ A ⊗ Q} {e : P ⊗ A ⟶ 𝟙_ D}
    {j : P ⊗ A ⟶ F} {j' : Q ⊗ B ⟶ F} {T : F ⟶ F} {Ω : F ⊗ F ⟶ F ⊗ F} {E : F ⟶ 𝟙_ D}
    (hT : j ≫ T = t ▷ A ≫ j) (hE : j ≫ E = e)
    (hΩ : (j ⊗ₘ j') ≫ Ω = (𝟙 _ ⊗≫ P ◁ (M ▷ B) ⊗≫ 𝟙 _) ≫ (j ⊗ₘ j')) :
    (𝟙 _ ⊗≫ t ▷ A ▷ (Q ⊗ B) ⊗≫ P ◁ (M ▷ B) ⊗≫ e ▷ (Q ⊗ B) ⊗≫ 𝟙 _) ≫
        (α_ Q B (𝟙_ D)).inv ≫ (j' ⊗ₘ 𝟙 (𝟙_ D)) =
      ((α_ P A _).inv ≫ (j ⊗ₘ ((α_ Q B _).inv ≫ (j' ⊗ₘ 𝟙 (𝟙_ D))))) ≫
        F ◁ (ρ_ F).hom ≫ (T ▷ F ≫ Ω ≫ E ▷ F ≫ (λ_ F).hom) ≫ (ρ_ F).inv := by
  subst hE
  have h : (j ⊗ₘ j') ≫ T ▷ F = t ▷ A ▷ (Q ⊗ B) ≫ (j ⊗ₘ j') := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, hT, Category.comp_id,
      MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, comp_whiskerRight,
      Category.assoc]
  calc _ = 𝟙 _ ⊗≫ (t ▷ A ▷ (Q ⊗ B) ≫ ((𝟙 _ ⊗≫ P ◁ (M ▷ B) ⊗≫ 𝟙 _) ≫ (j ⊗ₘ j')) ≫ E ▷ F) ⊗≫
          𝟙 _ := by
        have e : (j ⊗ₘ j') ≫ E ▷ F = j ▷ (Q ⊗ B) ≫ E ▷ (Q ⊗ B) ≫ 𝟙_ D ◁ j' := by
          rw [MonoidalCategory.tensorHom_def, Category.assoc, whisker_exchange]
        rw [Category.assoc, e, MonoidalCategory.tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ ((j ⊗ₘ j') ≫ T ▷ F ≫ Ω ≫ E ▷ F) ⊗≫ 𝟙 _ := by
        rw [← hΩ, reassoc_of% h, Category.assoc]
    _ = _ := by
        simp only [MonoidalCategory.tensorHom_def]
        monoidal

/-- A morphism of the two inner ones of four factors passes morphisms of the first factors of both
pairs, if it passes the second of them. -/
theorem slide_inner {P X A Q Y B : D} (r : P ⟶ X) (s : Q ⟶ Y) {M : A ⊗ Y ⟶ A ⊗ Y}
    {N : A ⊗ Q ⟶ A ⊗ Q} (h : A ◁ s ≫ M = N ≫ A ◁ s) :
    (r ▷ A ⊗ₘ s ▷ B) ≫ (𝟙 _ ⊗≫ X ◁ (M ▷ B) ⊗≫ 𝟙 _) =
      (𝟙 _ ⊗≫ P ◁ (N ▷ B) ⊗≫ 𝟙 _) ≫ (r ▷ A ⊗ₘ s ▷ B) := by
  calc _ = 𝟙 _ ⊗≫ r ▷ (A ⊗ Q ⊗ B) ⊗≫ X ◁ ((A ◁ s ≫ M) ▷ B) ⊗≫ 𝟙 _ := by
        rw [MonoidalCategory.tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ (r ▷ ((A ⊗ Q) ⊗ B) ≫ X ◁ (N ▷ B)) ⊗≫ X ◁ ((A ◁ s) ▷ B) ⊗≫ 𝟙 _ := by
        rw [h]
        monoidal
    _ = _ := by
        rw [← whisker_exchange, MonoidalCategory.tensorHom_def]
        monoidal

/-- Passive factors on the right of a morphism from two pairs to one pair. -/
theorem merge_coherence {P Q R S P' Q' F V W : D}
    {φ : P ⊗ Q ⊗ R ⊗ S ⊗ 𝟙_ D ⟶ P' ⊗ Q' ⊗ 𝟙_ D} {j : P ⊗ Q ⟶ F} {j' : R ⊗ S ⟶ F}
    {j₀ : P' ⊗ Q' ⟶ F} {H : F ⊗ F ⊗ 𝟙_ D ⟶ F ⊗ 𝟙_ D}
    (h : φ ≫ (α_ P' Q' _).inv ≫ (j₀ ⊗ₘ 𝟙 (𝟙_ D)) =
      ((α_ P Q _).inv ≫ (j ⊗ₘ ((α_ R S _).inv ≫ (j' ⊗ₘ 𝟙 (𝟙_ D))))) ≫ H) (l : V ⟶ W) :
    ((P ◁ (Q ◁ (R ◁ (S ◁ (λ_ V).inv ≫ (α_ S (𝟙_ D) V).inv) ≫ (α_ R (S ⊗ 𝟙_ D) V).inv) ≫
        (α_ Q (R ⊗ S ⊗ 𝟙_ D) V).inv) ≫ (α_ P (Q ⊗ R ⊗ S ⊗ 𝟙_ D) V).inv) ≫
      (φ ⊗ₘ 𝟙 V) ≫ (α_ P' (Q' ⊗ 𝟙_ D) V).hom ≫
        P' ◁ ((α_ Q' (𝟙_ D) V).hom ≫ Q' ◁ (λ_ V).hom)) ≫
      (α_ P' Q' V).inv ≫ (j₀ ⊗ₘ l) =
    ((α_ P Q (R ⊗ S ⊗ V)).inv ≫ (j ⊗ₘ ((α_ R S V).inv ≫ (j' ⊗ₘ l)))) ≫
      (𝟙 _ ⊗≫ H ▷ W ⊗≫ 𝟙 _) := by
  calc _ = 𝟙 _ ⊗≫ (φ ≫ (α_ P' Q' _).inv ≫ (j₀ ⊗ₘ 𝟙 (𝟙_ D))) ▷ V ⊗≫ F ◁ l ⊗≫ 𝟙 _ := by
        simp only [MonoidalCategory.tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ j ▷ (R ⊗ S ⊗ V) ⊗≫ F ◁ j' ▷ V ⊗≫ (H ▷ V ≫ (F ⊗ 𝟙_ D) ◁ l) ⊗≫ 𝟙 _ := by
        rw [h]
        simp only [MonoidalCategory.tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ j ▷ (R ⊗ S ⊗ V) ⊗≫ F ◁ (j' ▷ V ≫ F ◁ l) ⊗≫ H ▷ W ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        simp only [MonoidalCategory.tensorHom_def]
        monoidal

/-- The operator of a cap that is linked with the next strand, at points of the two factors. -/
theorem points_merge {F W : D} (v Λ : 𝟙_ D ⟶ F) (q : 𝟙_ D ⟶ W) (T : F ⟶ F) (Ω : F ⊗ F ⟶ F ⊗ F)
    (e : F ⟶ 𝟙_ D) :
    ((λ_ (𝟙_ D)).inv ≫ (v ⊗ₘ ((λ_ (𝟙_ D)).inv ≫ (Λ ⊗ₘ q)))) ≫
      (𝟙 (F ⊗ F ⊗ W) ⊗≫ (F ◁ (ρ_ F).hom ≫ (T ▷ F ≫ Ω ≫ e ▷ F ≫ (λ_ F).hom) ≫ (ρ_ F).inv) ▷ W ⊗≫
        𝟙 (F ⊗ W)) =
      (λ_ (𝟙_ D)).inv ≫ (((v ≫ T) ≫ (ρ_ F).inv ≫ F ◁ Λ ≫ Ω ≫ e ▷ F ≫ (λ_ F).hom) ⊗ₘ q) := by
  simp only [MonoidalCategory.tensorHom_def']
  calc _ = 𝟙 _ ⊗≫ q ⊗≫ (𝟙_ D ◁ Λ ≫ (v ≫ T) ▷ F) ▷ W ⊗≫ Ω ▷ W ⊗≫ e ▷ F ▷ W ⊗≫ 𝟙 _ := by
        monoidal
    _ = _ := by
        rw [whisker_exchange]
        monoidal

end Coherence

section Value

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

/-- The monodromy of the coend, on the objects of two pairs of ends. -/
theorem endLeg_comp_monodromy {Ω : F ⊗ F ⟶ F ⊗ F} (hΩ : IsCoendMonodromy (𝟭 C) F i Ω)
    (X Y : C) : (endLeg i X ⊗ₘ endLeg i Y) ≫ Ω =
      (𝟙 _ ⊗≫ ((ᘁX : C)ᘁ : C) ◁ (((β_ (ᘁX : C) ((ᘁY : C)ᘁ : C)).hom ≫
        (β_ ((ᘁY : C)ᘁ : C) (ᘁX : C)).hom) ▷ (ᘁY : C)) ⊗≫ 𝟙 _) ≫
          (endLeg i X ⊗ₘ endLeg i Y) := by
  have h : (i X ⊗ₘ i Y) ≫ Ω = (𝟙 _ ⊗≫ X ◁ (((β_ (ᘁX : C) Y).hom ≫ (β_ Y (ᘁX : C)).hom) ▷
      (ᘁY : C)) ⊗≫ 𝟙 _) ≫ (i X ⊗ₘ i Y) := by
    refine (hΩ.2.2 X Y).trans (congrArg (· ≫ _) ?_)
    refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
    generalize (β_ (ᘁX : C) Y).hom ≫ (β_ Y (ᘁX : C)).hom = M
    dsimp only [Functor.id_map]
    monoidal
  have nat : (ᘁX : C) ◁ (leftDualIso Y).inv ≫ (β_ (ᘁX : C) Y).hom ≫ (β_ Y (ᘁX : C)).hom =
      ((β_ (ᘁX : C) ((ᘁY : C)ᘁ : C)).hom ≫ (β_ ((ᘁY : C)ᘁ : C) (ᘁX : C)).hom) ≫
        (ᘁX : C) ◁ (leftDualIso Y).inv := by
    simp
  rw [endLeg, endLeg, ← tensorHom_comp_tensorHom, Category.assoc, h, ← Category.assoc,
    slide_inner _ _ nat, Category.assoc]

variable [Preadditive C] [MonoidalPreadditive C] {φ : Aut (𝟭 C)} (hφ : IsRibbon φ)

include hφ in
/-- The value of a cap that is linked with the next strand. -/
theorem hasValue_step (a : ℤ) (A B : C) {t : (Aᘁ : C) ⟶ (Aᘁ : C)}
    (ht : (φ ^ a).hom.app (Aᘁ : C) = t) :
    FramedHom.HasValue φ (step a) [(A, false), (A, true), (B, false), (B, true)]
      [(B, false), (B, true)] (𝟙 ((Aᘁ : C) ⊗ A ⊗ (Bᘁ : C) ⊗ B ⊗ 𝟙_ C) ⊗≫
        t ▷ A ▷ ((Bᘁ : C) ⊗ B) ⊗≫
        (Aᘁ : C) ◁ (((β_ A (Bᘁ : C)).hom ≫ (β_ (Bᘁ : C) A).hom) ▷ B) ⊗≫
          ε_ A (Aᘁ : C) ▷ ((Bᘁ : C) ⊗ B) ⊗≫ 𝟙 ((Bᘁ : C) ⊗ B ⊗ 𝟙_ C)) := by
  subst ht
  have h₁ : FramedHom.HasValue φ (FramedHom.crossing true true false) [(A, true), (B, false)]
      [(B, false), (A, true)] _ := fun P hP => hP.2.1 true false A B
  have h₂ : FramedHom.HasValue φ (FramedHom.crossing true false true) [(B, false), (A, true)]
      [(A, true), (B, false)] _ := fun P hP => hP.2.1 false true B A
  have hcap : FramedHom.HasValue φ (FramedHom.cap true) [(A, false), (A, true)] [] _ :=
    fun P hP => hP.2.2.2.2.2.1 A
  have h := ((hasValue_real_twistAut_zpow hφ a A).tensor
    ((h₁.comp h₂).tensor (FramedHom.hasValue_strands φ [(B, true)] rfl))).comp
      (hcap.tensor (FramedHom.hasValue_strands φ [(B, false), (B, true)] rfl))
  exact (congrArg (FramedHom.HasValue φ (v := cutWord 2) (w := cutWord 1) (step a)
    [(A, false), (A, true), (B, false), (B, true)] [(B, false), (B, true)])
      (step_coherence ((φ ^ a).hom.naturality (ρ_ (Aᘁ : C)).hom).symm
        (β_ A (Bᘁ : C)).hom (β_ (Bᘁ : C) A).hom (ε_ A (Aᘁ : C)))).mp h

variable {hF : IsDualCoend (𝟭 C) F i} {Ω : F ⊗ F ⟶ F ⊗ F}
  (hΩ : IsCoendMonodromy (𝟭 C) F i Ω) {e : F ⟶ 𝟙_ C}
  (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X)

omit [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- A twist of the coend, on the objects of a pair of ends. -/
theorem endLeg_comp_twist {ψ : 𝟭 C ≅ 𝟭 C} {T : F ⟶ F} (hT : IsCoendTwist ψ hF T)
    (X : C) : endLeg i X ≫ T = ψ.hom.app ((ᘁX : C)ᘁ : C) ▷ (ᘁX : C) ≫ endLeg i X := by
  have nat : (leftDualIso X).inv ≫ ψ.hom.app X = ψ.hom.app ((ᘁX : C)ᘁ : C) ≫ (leftDualIso X).inv :=
    ψ.hom.naturality (leftDualIso X).inv
  rw [endLeg, Category.assoc, hT X, ← comp_whiskerRight_assoc, nat, comp_whiskerRight_assoc]

omit [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] in
include he in
/-- The counit of the coend, on the objects of a pair of ends. -/
theorem endLeg_comp_counit (X : C) : endLeg i X ≫ e = ε_ (ᘁX : C) ((ᘁX : C)ᘁ : C) := by
  have h : (leftDualIso X).hom ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) ((ᘁX : C)ᘁ : C) = ε_ (ᘁX : C) X :=
    rightDualIso_comp_evaluation _ _
  rw [endLeg, Category.assoc, he, ← h, inv_hom_whiskerRight_assoc]

include hφ hΩ he in
/-- A cap that is linked with the next strand acts on the powers of the coend by the twist, the
monodromy and the counit. -/
theorem carries_step (a : ℤ) {T : F ⟶ F} (hT : IsCoendTwist (φ ^ a) hF T) :
    Carries (a := 2) (b := 1) φ i (step a)
      (F ◁ (ρ_ F).hom ≫ (T ▷ F ≫ Ω ≫ e ▷ F ≫ (λ_ F).hom) ≫ (ρ_ F).inv :
        F ⊗ F ⊗ 𝟙_ C ⟶ F ⊗ 𝟙_ C) := by
  intro X
  refine ⟨fun _ => X 1, _, hasValue_step hφ a (ᘁ(X 0) : C) (ᘁ(X 1) : C) rfl, ?_⟩
  rw [lineLegs_succ, lineLegs_succ, lineLegs_succ, lineLegs_zero, lineLegs_zero]
  exact step_legs (endLeg_comp_twist hT (X 0)) (endLeg_comp_counit he (X 0))
    (endLeg_comp_monodromy hΩ (X 0) (X 1))

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Passive pairs on the right of a tangle from two pairs to one pair. -/
theorem carries_merge {d : FramedHom (cutWord 2) (cutWord 1)} {H : F ⊗ F ⊗ 𝟙_ C ⟶ F ⊗ 𝟙_ C}
    {θ : 𝟭 C ≅ 𝟭 C} (hd : Carries θ i d H) (m : ℕ) :
    Carries (a := m + 2) (b := m + 1) θ i
      (FramedHom.stacking.tensor d (FramedHom.strands (cutWord m)))
      (𝟙 (F ⊗ F ⊗ BraidRep.tensorPow F m) ⊗≫ H ▷ BraidRep.tensorPow F m ⊗≫
        𝟙 (F ⊗ BraidRep.tensorPow F m)) := by
  intro X
  obtain ⟨Y, ψ, hψ, e⟩ := hd ![X 0, X 1]
  have h := hψ.tensor (FramedHom.hasValue_strands θ (cutColours m fun j => X j.succ.succ)
    (cutColours_map_snd m _))
  refine ⟨Fin.cons (Y 0) fun j => X j.succ.succ, _, h, ?_⟩
  rw [lineLegs_succ, lineLegs_succ, lineLegs_succ]
  rw [lineLegs_succ, lineLegs_succ, lineLegs_succ, lineLegs_zero, lineLegs_zero] at e
  exact merge_coherence e (lineLegs i m fun j => X j.succ.succ)

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The S-transformation of `Λ` carries the unit of the coend to `Λ`. -/
theorem coendUnit_comp_sTransformMinus {Ω : F ⊗ F ≅ F ⊗ F} (hε : IsCoendCounit (𝟭 C) F i e)
    (hΩ : IsCoendMonodromy (𝟭 C) F i Ω.hom) (Λ : 𝟙_ C ⟶ F) :
    coendUnit (𝟭 C) i ≫ sTransformMinus (𝟭 C) hε hΩ Λ = Λ := by
  let : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual (𝟙_ C)
  obtain ⟨p, hp⟩ : ∃ p : 𝟙_ C ⟶ (ᘁ(𝟙_ C) : C), p = η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (ρ_ _).hom :=
    ⟨_, rfl⟩
  have hu : coendUnit (𝟭 C) i = (p ≫ (λ_ _).inv) ≫ i (𝟙_ C) := by simp [coendUnit, hp]
  have hue : coendUnit (𝟭 C) i ≫ e = 𝟙 _ := by
    have he : i (𝟙_ C) ≫ e = ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) := by simpa using hε.2 (𝟙_ C)
    calc coendUnit (𝟭 C) i ≫ e = (p ≫ (λ_ _).inv) ≫ ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) := by
          rw [hu, Category.assoc, he]
      _ = (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (α_ _ _ _).inv ≫
            ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ▷ 𝟙_ C) ≫ (λ_ _).hom := by
          simp only [hp, unitors_equal]; monoidal
      _ = 𝟙 _ := by rw [ExactPairing.coevaluation_evaluation]; simp
  have key : coendUnit (𝟭 C) i ▷ F ≫ Ω.hom = coendUnit (𝟭 C) i ▷ F := by
    rw [← cancel_epi (λ_ F).inv]
    refine hε.1.hom_ext fun M => ?_
    change i M ≫ (λ_ F).inv ≫ _ = i M ≫ (λ_ F).inv ≫ _
    have h : i M ≫ (λ_ F).inv ≫ coendUnit (𝟭 C) i ▷ F =
        (λ_ _).inv ≫ (p ≫ (λ_ _).inv) ▷ (M ⊗ (ᘁM : C)) ≫ (i (𝟙_ C) ⊗ₘ i M) := by
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange, hu, MonoidalCategory.tensorHom_def,
        comp_whiskerRight, Category.assoc]
    have nat : p ▷ M ≫ (β_ (ᘁ(𝟙_ C) : C) M).hom ≫ (β_ M (ᘁ(𝟙_ C) : C)).hom = p ▷ M := by
      simp
    have h' : (p ≫ (λ_ _).inv) ▷ (M ⊗ (ᘁM : C)) ≫ (i (𝟙_ C) ⊗ₘ i M) ≫ Ω.hom =
        (p ≫ (λ_ _).inv) ▷ (M ⊗ (ᘁM : C)) ≫ (i (𝟙_ C) ⊗ₘ i M) := by
      rw [hΩ.2.2, ← Category.assoc]
      congr 1
      simp only [onTensor, Functor.id_map, Functor.id_obj, Functor.LaxMonoidal.id_μ,
        Functor.OplaxMonoidal.id_δ, Category.id_comp, Category.comp_id]
      generalize (β_ (ᘁ(𝟙_ C) : C) M).hom ≫ (β_ M (ᘁ(𝟙_ C) : C)).hom = N at nat ⊢
      calc _ = 𝟙 _ ⊗≫ (p ▷ M ≫ N) ▷ (ᘁM : C) ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [nat]; monoidal
    rw [← Category.assoc (λ_ F).inv, ← Category.assoc (i M), h]
    simp only [Category.assoc]
    rw [h']
  rw [sTransformMinus, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, reassoc_of% key,
    ← comp_whiskerRight_assoc, hue]
  simp [unitors_equal]

include hφ in
/-- A cap that is linked with the next strand acts on points of the powers of the coend by the twist
and the S-transformation. -/
theorem exists_carries_step {Ω : F ⊗ F ≅ F ⊗ F} (hε : IsCoendCounit (𝟭 C) F i e)
    (hΩ : IsCoendMonodromy (𝟭 C) F i Ω.hom) {a : ℤ} {T : F ⟶ F}
    (hT : IsCoendTwist (φ ^ a) hε.1 T) (Λ : 𝟙_ C ⟶ F) (m : ℕ) :
    ∃ G : BraidRep.tensorPow F (m + 2) ⟶ BraidRep.tensorPow F (m + 1),
      Carries (a := m + 2) (b := m + 1) φ i
        (FramedHom.stacking.tensor (step a) (FramedHom.strands (cutWord m))) G ∧
      ∀ v : 𝟙_ C ⟶ F, ((λ_ (𝟙_ C)).inv ≫ (v ⊗ₘ powPoint Λ (m + 1))) ≫ G =
        (λ_ (𝟙_ C)).inv ≫
          (((v ≫ T) ≫ sTransformMinus (𝟭 C) hε hΩ Λ) ⊗ₘ powPoint Λ m) :=
  ⟨_, carries_merge (carries_step hφ hΩ (fun X => (hε.2 X).trans (Category.comp_id _)) a hT) m,
    fun v => points_merge v Λ (powPoint Λ m) T Ω.hom e⟩

/-- The morphism induced by a chain, at a point of the first pair and `Λ` at the others. -/
theorem exists_comp_chain {Ω : F ⊗ F ≅ F ⊗ F} (hε : IsCoendCounit (𝟭 C) F i e)
    (hΩ : IsCoendMonodromy (𝟭 C) F i Ω.hom) {T : Aut F}
    (hT : IsCoendTwist φ hε.1 T.hom) (Λ : 𝟙_ C ⟶ F) :
    ∀ (m : ℕ) (a : Fin (m + 1) → ℤ), ∃ Φ : BraidRep.tensorPow F (m + 1) ⟶ 𝟙_ C,
      (∀ X : Fin (m + 1) → C, lineLegs i (m + 1) X ≫ Φ =
        FramedHom.cval hφ (chain m a) (cutColours (m + 1) X) []) ∧
      ∀ u : 𝟙_ C ⟶ F, ((λ_ (𝟙_ C)).inv ≫
        ((u ≫ sTransformMinus (𝟭 C) hε hΩ Λ) ⊗ₘ powPoint Λ m)) ≫ Φ =
          (List.ofFn a).foldl
            (fun v l => v ≫ sTransformMinus (𝟭 C) hε hΩ Λ ≫ (T ^ l).hom) u ≫ e
  | 0, a => by
    have he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X := fun X => (hε.2 X).trans (Category.comp_id _)
    obtain ⟨Φ, hΦ, -⟩ := IsCut.existsUnique hφ hε.1 (noCircles_admits_turnedCap (a 0))
    refine ⟨Φ, hΦ, fun u => ?_⟩
    have h := (cutNumber_eq hφ hε.1 (noCircles_admits_turnedCap (a 0))
      (u ≫ sTransformMinus (𝟭 C) hε hΩ Λ) hΦ).symm.trans
        (cutNumber_turnedCap hφ hε.1 (a 0) (isCoendTwist_zpow hT (a 0)) he _)
    refine h.trans ?_
    simp
  | m + 1, a => by
    obtain ⟨Φ, hΦ, h⟩ := exists_comp_chain hε hΩ hT Λ m fun j => a j.succ
    obtain ⟨G, hG, hp⟩ := exists_carries_step hφ hε hΩ (isCoendTwist_zpow hT (a 0)) Λ m
    refine ⟨G ≫ Φ, fun X => ?_, fun u => ?_⟩
    · obtain ⟨Y, ψ, hψ, e'⟩ := hG X
      rw [← Category.assoc, ← e', Category.assoc, hΦ]
      obtain ⟨L, hL⟩ := exists_isCutTangle_chain m fun j => a j.succ
      exact (hψ.comp (FramedHom.hasValue_cval (vt := []) hφ (isCut_chain m _).1
        (hL.admits_cutColours Y) (cutColours_map_snd (m + 1) Y) rfl)).eq_cval hφ
          (isCut_chain (m + 1) a).1
    · rw [List.ofFn_succ, List.foldl_cons, ← Category.assoc u, ← h]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Φ) (hp _))

/-- **The number of a chain link**: with the framings `a₀, …, a_m` it is
`ε (T ^ a_m S ⋯ T ^ a₁ S T ^ a₀ S 1)`. -/
theorem cutNumber_chain {Ω : F ⊗ F ≅ F ⊗ F} (hε : IsCoendCounit (𝟭 C) F i e)
    (hΩ : IsCoendMonodromy (𝟭 C) F i Ω.hom) {T : Aut F}
    (hT : IsCoendTwist φ hε.1 T.hom) (Λ : 𝟙_ C ⟶ F) (m : ℕ) (a : Fin (m + 1) → ℤ) :
    cutNumber hφ i Λ (m + 1) (chain m a) =
      (List.ofFn a).foldl (fun v l => v ≫ sTransformMinus (𝟭 C) hε hΩ Λ ≫ (T ^ l).hom)
        (coendUnit (𝟭 C) i) ≫ e := by
  obtain ⟨Φ, hΦ, h⟩ := exists_comp_chain hφ hε hΩ hT Λ m a
  rw [cutNumber_eq hφ hε.1 (isCut_chain m a) Λ hΦ, ← h]
  exact congrArg (fun v => ((λ_ (𝟙_ C)).inv ≫ (v ⊗ₘ powPoint Λ m)) ≫ Φ)
    (coendUnit_comp_sTransformMinus hε hΩ Λ).symm

end Value

end ChainLink
