/-
Trades of a dotted unknot as one element of the handle.
-/
import Canon.Kirby.CobordismCategory
import Canon.Lemmas.Kirby.Handlebody.HandleRibbon
import Canon.Lemmas.Kirby.SignatureBoundary

/-!
# Factorisations of trades

In a diagram with a hole for one strand, the hole is fed through a new handle.  So a dotted unknot
around one strand, or an undotted circle around it, inside any diagram, becomes the integral
element, or the integral form on the first factor of the copairing, before one common morphism.
A dotted unknot or a circle around several strands reduces to those around one by slide and
cancellation, and two unknots of opposite framings are a traded cancelling pair.

## Main results

* `Kirby.HandlebodyCat.exists_ofDiagram_fill_trade`: both sides of a trade in any context.
* `Kirby.HandlebodyCat.exists_trade_framedUnknots`: two unknots of opposite framings.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory.ActionAlgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}
  [ExactPairing X X]

/-- An endomorphism of a self-dual object, fed through a copairing. -/
theorem eq_through_pair (f : X ⟶ X) :
    f = (ρ_ X).inv ≫ X ◁ (η_ X X ≫ f ▷ X) ≫ (β_ X (X ⊗ X)).hom ≫ (α_ X X X).hom ≫
      X ◁ ε_ X X ≫ (ρ_ X).hom := by
  rw [BraidedCategory.braiding_naturality_right_assoc, braiding_tensorUnit_right]
  symm
  calc _ = 𝟙 _ ⊗≫ η_ X X ▷ X ⊗≫ (f ▷ (X ⊗ X) ≫ X ◁ ε_ X X) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (η_ X X ▷ X ⊗≫ X ◁ ε_ X X) ⊗≫ f := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'']
        monoidal

/-- A closed action on the first factor of a copairing is the closed double crossing. -/
theorem copairing_closing_act {H A : C} (w : 𝟙_ C ⟶ H ⊗ H) (a : ∀ B : C, H ⊗ B ⟶ B)
    (hw : w ▷ (X ⊗ A) ≫ pairAct (a X) (a A) = (λ_ (X ⊗ A)).hom ≫ omega X A) :
    (w ≫ (LoopTurn.bend (a X) ≫ ε_ X X) ▷ H ≫ (λ_ H).hom) ▷ A ≫ a A =
      (λ_ A).hom ≫ LoopTurn.closing (omega A X) := by
  have hk : (β_ H X).hom ▷ A ≫ (α_ X H A).hom ≫ X ◁ a A ≫ (β_ A X).inv =
      (α_ H X A).hom ≫ H ◁ (β_ A X).inv ≫ (α_ H A X).inv ≫ a A ▷ X := by
    have h := BraidedCategory.braiding_naturality_left (a A) X
    rw [BraidedCategory.braiding_tensor_left_hom] at h
    rw [← cancel_mono (β_ A X).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h]
    simp
  have hP : pairAct (a X) (a A) ≫ (β_ A X).inv =
      (H ⊗ H) ◁ (β_ A X).inv ≫ (α_ H H (A ⊗ X)).hom ≫
        H ◁ ((α_ H A X).inv ≫ a A ▷ X) ≫ (α_ H A X).inv ≫
          (β_ A H).inv ▷ X ≫ (α_ A H X).hom ≫ A ◁ a X := by
    have hb : a X ▷ A ≫ (β_ A X).inv = (α_ H X A).hom ≫ H ◁ (β_ A X).inv ≫
        (α_ H A X).inv ≫ (β_ A H).inv ▷ X ≫ (α_ A H X).hom ≫ A ◁ a X := by
      rw [BraidedCategory.braiding_inv_naturality_left, BraidedCategory.braiding_tensor_right_inv]
      simp
    simp only [pairAct, tensorμ, tensorHom_def', Category.assoc, hb]
    calc _ = 𝟙 _ ⊗≫ H ◁ ((β_ H X).hom ▷ A ≫ (α_ X H A).hom ≫ X ◁ a A ≫
          (β_ A X).inv) ⊗≫ (β_ A H).inv ▷ X ⊗≫ A ◁ a X := by monoidal
      _ = _ := by
          rw [hk]
          monoidal
  have hG : (λ_ (A ⊗ X)).inv ≫ w ▷ (A ⊗ X) ≫ (α_ H H (A ⊗ X)).hom ≫
      H ◁ ((α_ H A X).inv ≫ a A ▷ X) ≫ (α_ H A X).inv ≫
        (β_ A H).inv ▷ X ≫ (α_ A H X).hom ≫ A ◁ a X = omega A X := by
    have h : w ▷ (A ⊗ X) ≫ (H ⊗ H) ◁ (β_ A X).hom ≫ pairAct (a X) (a A) ≫
        (β_ A X).inv = (λ_ (A ⊗ X)).hom ≫ omega A X := by
      rw [← whisker_exchange_assoc, reassoc_of% hw, ← leftUnitor_naturality_assoc]
      simp [omega]
    rw [hP, ← MonoidalCategory.whiskerLeft_comp_assoc _ (β_ A X).hom, Iso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
    rw [h, Iso.inv_hom_id_assoc]
  rw [← hG]
  simp only [LoopTurn.bend, LoopTurn.closing, LoopTurn.bendAt]
  have hcap : ∀ e : H ⟶ 𝟙_ C,
      e ▷ A ≫ (λ_ A).hom = (β_ A H).inv ≫ A ◁ e ≫ (ρ_ A).hom := fun e => by
    rw [← reassoc_of% (BraidedCategory.braiding_inv_naturality_left e A)]
    simp
  calc _ = 𝟙 _ ⊗≫ w ▷ A ⊗≫ H ◁ a A ≫
        ((((ρ_ H).inv ≫ H ◁ η_ X X ≫ (α_ H X X).inv ≫ a X ▷ X) ≫
          ε_ X X) ▷ A ≫ (λ_ A).hom) := by
        rw [whisker_exchange_assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ w ▷ A ⊗≫ H ◁ a A ⊗≫ (((β_ A H).inv ▷ 𝟙_ C ≫
          (A ⊗ H) ◁ η_ X X)) ⊗≫ A ◁ a X ▷ X ⊗≫ A ◁ ε_ X X ⊗≫
            𝟙 _ := by
        rw [hcap]
        monoidal
    _ = 𝟙 _ ⊗≫ w ▷ A ⊗≫ ((H ◁ a A) ▷ 𝟙_ C ≫
          (H ⊗ A) ◁ η_ X X) ⊗≫ (β_ A H).inv ▷ (X ⊗ X) ⊗≫
            A ◁ a X ▷ X ⊗≫ A ◁ ε_ X X ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (w ▷ A ▷ 𝟙_ C ≫ ((H ⊗ H) ⊗ A) ◁ η_ X X) ⊗≫
          H ◁ a A ▷ (X ⊗ X) ⊗≫ (β_ A H).inv ▷ (X ⊗ X) ⊗≫
            A ◁ a X ▷ X ⊗≫ A ◁ ε_ X X ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        monoidal

end CategoryTheory.ActionAlgebra

namespace Kirby

open KirbyDiagram KirbyTangleCat ActionAlgebra

attribute [local instance] strandPairing

/-- A hole of one strand is fed through a pair of strands. -/
theorem KirbyDiagram.Context.exists_homMk_fill {A B : ℕ} (T : Context 1 1 A B) :
    ∃ W : (KirbyTangleCat.mk A) ⊗ pair ⟶ ⟨B⟩, ∀ F : KirbyDiagram 1 1,
      homMk (T.fill F) =
        (ρ_ (KirbyTangleCat.mk A)).inv ≫ ⟨A⟩ ◁ (cupOne ≫ homMk F ▷ strand) ≫ W := by
  induction T with
  | hole =>
    refine ⟨(β_ strand pair).hom ≫ (α_ strand strand strand).hom ≫ strand ◁ ε_ strand strand ≫
      (ρ_ strand).hom, fun F => ?_⟩
    exact eq_through_pair (X := strand) (homMk F)
  | @compBelow A B D f T ih =>
    obtain ⟨W, hW⟩ := ih
    refine ⟨homMk f ▷ pair ≫ W, fun F => ?_⟩
    change homMk f ≫ homMk (T.fill F) = _
    rw [hW, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
  | @compAbove A B D T g ih =>
    obtain ⟨W, hW⟩ := ih
    refine ⟨W ≫ homMk g, fun F => ?_⟩
    change homMk (T.fill F) ≫ homMk g = _
    rw [hW]
    simp only [Category.assoc]
  | @tensorLeft A B A' B' f T ih =>
    obtain ⟨W, hW⟩ := ih
    refine ⟨(α_ (KirbyTangleCat.mk A) ⟨A'⟩ pair).hom ≫ (homMk f ⊗ₘ W), fun F => ?_⟩
    change (homMk f ⊗ₘ homMk (T.fill F)) =
      (ρ_ ((KirbyTangleCat.mk A) ⊗ ⟨A'⟩)).inv ≫ ((KirbyTangleCat.mk A) ⊗ ⟨A'⟩) ◁ _ ≫ _
    rw [hW, tensorHom_def', tensorHom_def']
    monoidal
  | @tensorRight A B A' B' T g ih =>
    obtain ⟨W, hW⟩ := ih
    refine ⟨(α_ (KirbyTangleCat.mk A) ⟨A'⟩ pair).hom ≫
      (KirbyTangleCat.mk A) ◁ (β_ (KirbyTangleCat.mk A') pair).hom ≫
        (α_ (KirbyTangleCat.mk A) pair ⟨A'⟩).inv ≫ (W ⊗ₘ homMk g), fun F => ?_⟩
    change (homMk (T.fill F) ⊗ₘ homMk g) =
      (ρ_ ((KirbyTangleCat.mk A) ⊗ ⟨A'⟩)).inv ≫ ((KirbyTangleCat.mk A) ⊗ ⟨A'⟩) ◁ _ ≫ _
    rw [hW, tensor_whiskerLeft, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, BraidedCategory.braiding_naturality_right,
      braiding_tensorUnit_right, tensorHom_def, tensorHom_def]
    monoidal

namespace KirbyTangleCat

/-- An undotted circle around a bundle. -/
def meridianAt (A : KirbyTangleCat) : A ⟶ A :=
  homMk (meridianCircle A.ends)

theorem meridianAt_eq (A : KirbyTangleCat) :
    (λ_ A).hom ≫ meridianAt A = cupOne ▷ A ≫ (α_ strand strand A).hom ≫
      strand ◁ ((β_ strand A).hom ≫ (β_ A strand).hom) ≫ (α_ strand strand A).inv ≫
        capOne ▷ A ≫ (λ_ A).hom := by
  rw [← cancel_epi (λ_ A).inv, Iso.inv_hom_id_assoc, meridianAt, meridianCircle]
  simp only [homMk_comp, homMk_strands, Category.assoc, KirbyTangleCat.associator_eq,
    KirbyTangleCat.leftUnitor_eq, eqToIso.hom, eqToIso.inv]
  rfl

/-- The two crossings of one strand with the parallels of a marked strand on its right. -/
theorem isArcFamily_doubleCrossing :
    IsArcFamily fun A => (α_ strand strand A).hom ≫
      strand ◁ ((β_ strand A).hom ≫ (β_ A strand).hom) ≫ (α_ strand strand A).inv := by
  intro j
  obtain ⟨T, hT⟩ := exists_markedStrand_cast (show 1 + j + 1 = 2 + j by omega)
    (show 1 + j + 1 = 2 + j by omega)
    ((MarkedStrand.passLeft (1 + j) 0 false).comp (MarkedStrand.passRight (1 + j) 0 true))
  obtain ⟨S, hS⟩ := exists_markedStrand_cast (show 1 + (1 + j) = 2 + j by omega)
    (show 1 + (j + 1) = 2 + j by omega)
    (MarkedStrand.side ((KirbyDiagram.id 1).tensor (crossing 1 j)) (KirbyDiagram.id 0))
  obtain ⟨U, hU⟩ := exists_markedStrand_cast (show 1 + (j + 1) = 2 + j by omega)
    (show 1 + (1 + j) = 2 + j by omega)
    (MarkedStrand.side ((KirbyDiagram.id 1).tensor (crossing j 1)) (KirbyDiagram.id 0))
  refine ⟨S.comp (T.comp U), fun k => ?_⟩
  let J : KirbyTangleCat := ⟨j⟩
  let K : KirbyTangleCat := ⟨k⟩
  have e : (β_ strand (J ⊗ K)).hom ≫ (β_ (J ⊗ K) strand).hom =
      (α_ strand J K).inv ≫ (β_ strand J).hom ▷ K ≫ (α_ J strand K).hom ≫
        J ◁ ((β_ strand K).hom ≫ (β_ K strand).hom) ≫ (α_ J strand K).inv ≫
          (β_ J strand).hom ▷ K ≫ (α_ strand J K).hom := by
    rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom]
    simp
  change HEq (homMk (S.realize k) ≫ homMk (T.realize k) ≫ homMk (U.realize k))
    ((α_ strand strand (J ⊗ K)).hom ≫
      strand ◁ ((β_ strand (J ⊗ K)).hom ≫ (β_ (J ⊗ K) strand).hom) ≫
        (α_ strand strand (J ⊗ K)).inv)
  have e₁ : HEq (homMk (S.realize k)) ((strand ◁ (β_ strand J).hom) ▷ K) := by
    refine (hS k).trans (heq_of_eq ?_)
    rw [homMk_side_realize]
    rfl
  have e₃ : HEq (homMk (U.realize k)) ((strand ◁ (β_ J strand).hom) ▷ K) := by
    refine (hU k).trans (heq_of_eq ?_)
    rw [homMk_side_realize]
    rfl
  have eL : HEq (homMk ((MarkedStrand.passLeft (1 + j) 0 false).realize k))
      ((strand ⊗ J) ◁ (β_ strand K).hom) := by
    rw [MarkedStrand.realize, homMk_comp, homMk_comp, homMk_strands, homMk_strands]
    refine (comp_eqToHom_heq _ _).trans ((eqToHom_comp_heq_iff _ _ _).mpr ?_)
    exact whiskerRight_unit_heq ((strand ⊗ J) ◁ (β_ strand K).hom)
  have eR : HEq (homMk ((MarkedStrand.passRight (1 + j) 0 true).realize k))
      ((strand ⊗ J) ◁ (β_ K strand).hom) := by
    rw [MarkedStrand.realize, homMk_comp, homMk_comp, homMk_strands, homMk_strands]
    refine (comp_eqToHom_heq _ _).trans ((eqToHom_comp_heq_iff _ _ _).mpr ?_)
    exact whiskerRight_unit_heq ((strand ⊗ J) ◁ (β_ K strand).hom)
  have e₂ : HEq (homMk (T.realize k))
      ((strand ⊗ J) ◁ (β_ strand K).hom ≫ (strand ⊗ J) ◁ (β_ K strand).hom) := by
    refine (hT k).trans ?_
    refine comp_heq_comp ?_ ?_ ?_ eL eR
    · exact congrArg mk (show 1 + j + 1 + k + 0 = 1 + j + (1 + k) by omega)
    · exact congrArg mk (show 1 + j + k + (0 + 1) = 1 + j + (k + 1) by omega)
    · exact congrArg mk (show 1 + j + 1 + k + 0 = 1 + j + (1 + k) by omega)
  rw [e]
  simp only [KirbyTangleCat.associator_eq, eqToIso.hom, eqToIso.inv,
    MonoidalCategory.whiskerLeft_comp, whiskerLeft_eqToHom, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc]
  refine HEq.trans ?_ ((eqToHom_comp_heq_iff _ _ _).mpr HEq.rfl).symm
  refine comp_heq_comp ?_ ?_ ?_ (e₁.trans (whisker_assoc_heq _ _ _)) ?_
  · exact congrArg mk (show 2 + j + k + 0 = 1 + (1 + j + k) by omega)
  · exact congrArg mk (show 2 + j + k + 0 = 1 + (j + 1 + k) by omega)
  · exact congrArg mk (show 2 + j + k + 0 = 1 + 1 + (j + k) by omega)
  refine HEq.trans ?_ ((eqToHom_comp_heq_iff _ _ _).mpr HEq.rfl).symm
  rw [← Category.assoc (strand ◁ J ◁ (β_ strand K).hom)]
  refine comp_heq_comp ?_ ?_ ?_ (e₂.trans ?_) ?_
  · exact congrArg mk (show 2 + j + k + 0 = 1 + (j + (1 + k)) by omega)
  · exact congrArg mk (show 2 + j + k + 0 = 1 + (j + (1 + k)) by omega)
  · exact congrArg mk (show 2 + j + k + 0 = 1 + 1 + (j + k) by omega)
  · exact comp_heq_comp (congrArg mk (show 1 + j + (1 + k) = 1 + (j + (1 + k)) by omega))
      (congrArg mk (show 1 + j + (k + 1) = 1 + (j + (k + 1)) by omega))
      (congrArg mk (show 1 + j + (1 + k) = 1 + (j + (1 + k)) by omega))
      (tensor_whiskerLeft_heq strand J _) (tensor_whiskerLeft_heq strand J _)
  refine HEq.trans ?_ ((eqToHom_comp_heq_iff _ _ _).mpr (comp_eqToHom_heq _ _)).symm
  exact e₃.trans (whisker_assoc_heq _ _ _)

theorem isActionFamily_meridianAt : IsActionFamily fun A => (λ_ A).hom ≫ meridianAt A :=
  (((isArcFamily_whiskerRight cupOne).comp (isArcFamily_doubleCrossing.comp
    (isArcFamily_whiskerRight capOne)))).congr fun A => by
      simp only [meridianAt_eq]
      simp

/-- The circle around a bundle is the closed strand with negative crossings. -/
theorem closing_omega (A : KirbyTangleCat) :
    LoopTurn.closing (omega A strand) = meridianAt A := by
  have h₁ : (λ_ A).inv ≫ cupOne ▷ A ≫ (α_ strand strand A).hom ≫ strand ◁ (β_ strand A).hom =
      (ρ_ A).inv ≫ A ◁ cupOne ≫ (α_ A strand strand).inv ≫ (β_ strand A).inv ▷ strand ≫
        (α_ strand A strand).hom := by
    have h := BraidedCategory.braiding_naturality_left cupOne A
    rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at h
    simp only [Category.assoc] at h
    rw [← cancel_mono ((α_ strand A strand).inv ≫ (β_ strand A).hom ▷ strand ≫
      (α_ A strand strand).hom)]
    simp only [Category.assoc]
    rw [h]
    simp
  have h₂ : strand ◁ (β_ A strand).hom ≫ (α_ strand strand A).inv ≫ capOne ▷ A ≫ (λ_ A).hom =
      (α_ strand A strand).inv ≫ (β_ A strand).inv ▷ strand ≫ (α_ A strand strand).hom ≫
        A ◁ capOne ≫ (ρ_ A).hom := by
    have h := BraidedCategory.braiding_naturality_right A capOne
    rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at h
    simp only [Category.assoc] at h
    rw [← cancel_epi ((α_ A strand strand).inv ≫ (β_ A strand).hom ▷ strand ≫
      (α_ strand A strand).hom)]
    simp only [Category.assoc]
    rw [← reassoc_of% h]
    simp
  rw [← cancel_epi (λ_ A).hom, meridianAt_eq, ← cancel_epi (λ_ A).inv, Iso.inv_hom_id_assoc,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, h₂, reassoc_of% h₁]
  simp only [LoopTurn.closing, LoopTurn.bendAt, omega, comp_whiskerRight, Category.assoc,
    show cupOne = η_ strand strand from rfl, show capOne = ε_ strand strand from rfl]
  simp

theorem bend_leftUnitor_comp (f : strand ⟶ strand) :
    LoopTurn.bend ((λ_ strand).hom ≫ f) = cupOne ≫ f ▷ strand := by
  simp only [LoopTurn.bend, show cupOne = η_ strand strand from rfl]
  monoidal

/-- A dotted unknot on a top arc is fixed by the bent action. -/
theorem bentRing_comp_proj :
    (cupOne ≫ homMk (KirbyDiagram.ring 1) ▷ strand) ≫ proj =
      cupOne ≫ homMk (KirbyDiagram.ring 1) ▷ strand := by
  have h := isActionFamily_ringAt.bend_comp_proj
  rw [bend_leftUnitor_comp] at h
  exact h

/-- A circle around a top arc is fixed by the bent action. -/
theorem bentMeridian_comp_proj :
    (cupOne ≫ homMk (meridianCircle 1) ▷ strand) ≫ proj =
      cupOne ≫ homMk (meridianCircle 1) ▷ strand := by
  have h := isActionFamily_meridianAt.bend_comp_proj
  rw [bend_leftUnitor_comp] at h
  exact h

end KirbyTangleCat

/-- A hole of any number of strands is fed by one with one strand. -/
theorem KirbyDiagram.Context.exists_fill_one (n : ℕ) : ∃ P : Context 1 1 n n,
    TwoDeformation (P.fill (KirbyDiagram.ring 1)) (KirbyDiagram.ring n) ∧
      TwoDeformation (P.fill (meridianCircle 1)) (meridianCircle n) := by
  obtain ⟨D, hD⟩ := homMk_surjective (action (KirbyTangleCat.mk n))
  let P : Context 1 1 n n := .compBelow (strands (Nat.zero_add n).symm)
    (.compAbove (.tensorRight (.compBelow KirbyDiagram.cup
      (.tensorRight .hole (KirbyDiagram.id 1))) (KirbyDiagram.id n)) D)
  have hP : ∀ F : KirbyDiagram 1 1, homMk (P.fill F) = (λ_ (KirbyTangleCat.mk n)).inv ≫
      LoopTurn.bend ((λ_ strand).hom ≫ homMk F) ▷ (KirbyTangleCat.mk n) ≫ action ⟨n⟩ := by
    intro F
    rw [bend_leftUnitor_comp, ← hD]
    change homMk (strands (Nat.zero_add n).symm) ≫
      (cupOne ≫ homMk F ▷ strand) ▷ (KirbyTangleCat.mk n) ≫ homMk D = _
    rw [homMk_strands, KirbyTangleCat.leftUnitor_eq, eqToIso.inv]
  refine ⟨P, Quotient.exact (s := deformationSetoid n n) ?_,
    Quotient.exact (s := deformationSetoid n n) ?_⟩
  · change homMk (P.fill (KirbyDiagram.ring 1)) = homMk (KirbyDiagram.ring n)
    rw [hP]
    erw [isActionFamily_ringAt.bend_action, Iso.inv_hom_id_assoc]
    rfl
  · change homMk (P.fill (meridianCircle 1)) = homMk (meridianCircle n)
    rw [hP]
    erw [isActionFamily_meridianAt.bend_action, Iso.inv_hom_id_assoc]
    rfl

namespace HandlebodyCat

/-- The element of the handle given by a top arc through a coupon on one strand. -/
def bentHandle (F : KirbyDiagram 1 1) : 𝟙_ HandlebodyCat ⟶ one :=
  ofDiagram (g := 0) (h := 1) (cup.comp (F.tensor (KirbyDiagram.id 1)))

theorem represents_bentHandle {F : KirbyDiagram 1 1}
    (h : (cupOne ≫ homMk F ▷ strand) ≫ proj = cupOne ≫ homMk F ▷ strand) :
    Represents (bentHandle F) (cupOne ≫ homMk F ▷ strand) := by
  refine represents_of_tangle _ ?_
  change idClass 0 ≫ homMk (cup.comp (F.tensor (KirbyDiagram.id 1))) ≫ idClass 1 = _
  rw [idClass_one]
  exact (Category.id_comp _).trans h

/-- A dotted unknot on a top arc is the integral element. -/
theorem bentHandle_ring : bentHandle (KirbyDiagram.ring 1) = cointegralHandle := by
  refine (represents_bentHandle bentRing_comp_proj).eq_of_tangle represents_cointegralHandle ?_
  have h := ringAt_turn_cup strand
  rw [nestedCup_strand] at h
  exact h

/-- A circle around a top arc is the integral form on the first factor of the copairing. -/
theorem bentHandle_meridianCircle :
    bentHandle (meridianCircle 1) = copairingHandle ≫ integralHandle ▷ one ≫ (λ_ one).hom := by
  refine Represents.ext_one (represents_bentHandle bentMeridian_comp_proj)
    (represents_copairingHandle.comp ((represents_integralHandle.whiskerRight pairs_one).comp
      (represents_leftUnitor pairs_one).1)) ?_
  have h := isActionFamily_meridianAt.bend_action strand
  rw [bend_leftUnitor_comp] at h
  refine h.trans ?_
  rw [← closing_omega]
  exact (copairing_closing_act copairingT action (copairingT_action strand strand)).symm

/-- In any context a diagram on one strand is an element of the handle before one morphism. -/
theorem exists_ofDiagram_fill {g h : ℕ} (T : Context 1 1 (2 * g) (2 * h)) :
    ∃ V : (HandlebodyCat.mk g) ⊗ one ⟶ ⟨h⟩, ∀ F : KirbyDiagram 1 1,
      (cupOne ≫ homMk F ▷ strand) ≫ proj = cupOne ≫ homMk F ▷ strand →
        ofDiagram (T.fill F) = (ρ_ (HandlebodyCat.mk g)).inv ≫ ⟨g⟩ ◁ bentHandle F ≫ V := by
  obtain ⟨W, hW⟩ := T.exists_homMk_fill
  have hg : pairs ((HandlebodyCat.mk g) ⊗ one) = (KirbyTangleCat.mk (2 * g)) ⊗ pair :=
    pairs_tensor rfl pairs_one
  obtain ⟨D, hD⟩ := homMk_surjective (eqToHom hg ≫ W)
  refine ⟨ofDiagram (g := g + 1) D, fun F hF => ?_⟩
  have hF' : Represents (⟨g⟩ ◁ bentHandle F)
      ((KirbyTangleCat.mk (2 * g)) ◁ (cupOne ≫ homMk F ▷ strand)) :=
    (represents_bentHandle hF).whiskerLeft rfl
  obtain ⟨_, _, e₁, -⟩ := hF'
  refine hom_ext ?_
  rw [tangle_comp, tangle_comp, e₁, HandlebodyCat.rightUnitor_eq, eqToIso.inv, tangle_eqToHom]
  change idClass g ≫ homMk (T.fill F) ≫ idClass h = (idClass g ≫ 𝟙 _) ≫
    (idClass g ≫ 𝟙 _ ≫ ((KirbyTangleCat.mk (2 * g)) ◁ (cupOne ≫ homMk F ▷ strand)) ≫
      eqToHom hg.symm) ≫ idClass (g + 1) ≫ homMk D ≫ idClass h
  have hi : idClass (g + 1) = eqToHom hg ≫ (idClass g ⊗ₘ proj) ≫ eqToHom hg.symm := by
    rw [← idClass_one, idClass_succ]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [hi, hD, hW]
  simp only [Category.assoc, eqToHom_refl, Category.id_comp, tensorHom_def]
  rw [← whisker_exchange_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc (KirbyTangleCat.mk (2 * g))
    (cupOne ≫ homMk F ▷ strand), hF, whisker_exchange_assoc, MonoidalCategory.whiskerRight_id]
  simp only [KirbyTangleCat.rightUnitor_eq, eqToIso.hom, eqToIso.inv]
  repeat erw [Category.id_comp]
  simp only [Category.assoc]
  repeat erw [Category.id_comp]
  erw [reassoc_of% (idClass_comp_idClass g)]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (idClass_comp_idClass g))).symm

/-- Both sides of a trade in any context: the integral element, and the integral form on the first
factor of the copairing, before one morphism. -/
theorem exists_ofDiagram_fill_trade (n : ℕ) {g h : ℕ} (T : Context n n (2 * g) (2 * h)) :
    ∃ V : (HandlebodyCat.mk g) ⊗ one ⟶ ⟨h⟩,
      ofDiagram (T.fill (KirbyDiagram.ring n)) =
          (ρ_ (HandlebodyCat.mk g)).inv ≫ ⟨g⟩ ◁ cointegralHandle ≫ V ∧
        ofDiagram (T.fill (meridianCircle n)) = (ρ_ (HandlebodyCat.mk g)).inv ≫
          ⟨g⟩ ◁ (copairingHandle ≫ integralHandle ▷ one ≫ (λ_ one).hom) ≫ V := by
  obtain ⟨P, h₁, h₂⟩ := Context.exists_fill_one n
  obtain ⟨V, hV⟩ := exists_ofDiagram_fill (T.trans P)
  have e : ∀ {F : KirbyDiagram 1 1} {G : KirbyDiagram n n}, TwoDeformation (P.fill F) G →
      ofDiagram (T.fill G) = ofDiagram ((T.trans P).fill F) := fun {F G} hd => by
    rw [Context.fill_trans]
    exact hom_ext (congrArg (fun t => idClass g ≫ t ≫ idClass h)
      (homMk_sound (T.fill_deformation hd).symm))
  exact ⟨V, by rw [e h₁, hV _ bentRing_comp_proj, bentHandle_ring],
    by rw [e h₂, hV _ bentMeridian_comp_proj, bentHandle_meridianCircle]⟩

theorem represents_framedUnknot (b : Bool) :
    Represents (unitHandle ≫ ribbonHandleSigned b ≫ integralHandle)
      (cupOne ≫ bundleTwist b strand ▷ strand ≫ capOne) := by
  have h := represents_unitHandle.comp
    ((represents_ribbonHandleSigned b).comp represents_integralHandle)
  rw [integralT, ← Category.assoc (ribbonTangle b), ribbonTangle_comp_proj, ribbonTangle,
    Category.assoc, ← Category.assoc cupOne, cupOne_comp_proj] at h
  exact h

/-- Two unknots of opposite framings are, after slides, a traded dotted unknot which a circle
meets once. -/
theorem exists_trade_framedUnknots : ∃ (n : ℕ) (P : Context n n 0 0),
    TwoDeformation ((framedUnknot true).tensor (framedUnknot false))
      (P.fill (meridianCircle n)) ∧ TwoDeformation (P.fill (KirbyDiagram.ring n))
        (KirbyDiagram.id 0) := by
  let P : Context 1 1 0 0 :=
    .compAbove (.compBelow KirbyDiagram.cup (.tensorRight .hole (KirbyDiagram.id 1)))
      (((bundleKink false 1).tensor (KirbyDiagram.id 1)).comp KirbyDiagram.cap)
  have hP : ∀ F : KirbyDiagram 1 1, homMk (P.fill F) =
      (cupOne ≫ homMk F ▷ strand) ≫ bundleTwist false strand ▷ strand ≫ capOne := fun F => rfl
  refine ⟨1, P, Quotient.exact (s := deformationSetoid 0 0) ?_,
    Quotient.exact (s := deformationSetoid 0 0) ?_⟩
  · change homMk ((framedUnknot true).tensor (framedUnknot false)) =
      homMk (P.fill (meridianCircle 1))
    have e : (unitHandle ≫ ribbonHandleSigned false ≫ integralHandle) ≫
        unitHandle ≫ ribbonHandleSigned true ≫ integralHandle =
          bentHandle (meridianCircle 1) ≫ ribbonHandleSigned false ≫ integralHandle := by
      have hv : ribbonHandleSigned true ≫ ribbonHandleSigned false = 𝟙 one :=
        ribbonHandleSigned_comp true
      rw [bentHandle_meridianCircle, copairingHandle]
      simp only [Category.assoc]
      rw [← reassoc_of% comulHandle_integral]
      refine congrArg (fun t => unitHandle ≫ ribbonHandleSigned false ≫ comulHandle ≫ t) ?_
      rw [tensorHom_def, Category.assoc, whisker_exchange_assoc, leftUnitor_naturality_assoc,
        reassoc_of% hv, ← rightUnitor_naturality_assoc (ribbonHandleSigned true),
        ← rightUnitor_naturality integralHandle, whisker_exchange_assoc,
        whisker_exchange_assoc]
      monoidal
    have h := Represents.tangle_eq
      ((represents_framedUnknot false).comp (represents_framedUnknot true))
      ((represents_bentHandle bentMeridian_comp_proj).comp
        ((represents_ribbonHandleSigned false).comp represents_integralHandle)) e
    rw [integralT, ← Category.assoc (ribbonTangle false), ribbonTangle_comp_proj, ribbonTangle,
      Category.assoc proj, ← Category.assoc (cupOne ≫ _) proj, bentMeridian_comp_proj] at h
    rw [hP, ← h]
    have hu : ∀ b, homMk (framedUnknot b) = cupOne ≫ bundleTwist b strand ▷ strand ≫ capOne :=
      fun b => Category.assoc cupOne (bundleTwist b strand ▷ strand) capOne
    rw [← tensorHom_homMk, hu, hu, tensorHom_def']
    erw [id_whiskerLeft, MonoidalCategory.whiskerRight_id]
    simp only [KirbyTangleCat.leftUnitor_eq, KirbyTangleCat.rightUnitor_eq, eqToIso.hom,
      eqToIso.inv]
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
  · change homMk (P.fill (KirbyDiagram.ring 1)) = homMk (KirbyDiagram.id 0)
    have hr : ringAt strand ≫ bundleTwist false strand =
        bundleTwist false strand ≫ ringAt strand :=
      (isRingNatural_bundleTwist false strand).ringAt_comm
    have hc := ringAt_turn_cup strand
    rw [nestedCup_strand] at hc
    rw [hP, show homMk (KirbyDiagram.ring 1) = ringAt strand from rfl, Category.assoc,
      reassoc_of% hc]
    have h := ringedClosure_eq (L := 𝟙_ KirbyTangleCat) (N := 𝟙_ KirbyTangleCat)
      (MarkedStrand.kink 0 0 false)
    have e₀ : homMk ((MarkedStrand.kink 0 0 false).realize 0) =
        𝟙 (𝟙_ KirbyTangleCat ⊗ 𝟙_ KirbyTangleCat) := by
      refine (homMk_sound (TwoDeformation.tensor_zero _)).trans ?_
      change 𝟙_ KirbyTangleCat ◁ bundleTwist false (𝟙_ KirbyTangleCat) = _
      rw [bundleTwist_unit, MonoidalCategory.whiskerLeft_id]
    have e₁ : arcOne (L := 𝟙_ KirbyTangleCat) (N := 𝟙_ KirbyTangleCat)
        (MarkedStrand.kink 0 0 false) = 𝟙_ KirbyTangleCat ◁ bundleTwist false strand :=
      homMk_sound (TwoDeformation.tensor_zero _)
    rw [e₀, e₁] at h
    refine Eq.trans ?_ (h.trans (by simp [homMk_id]; rfl))
    rw [show cupOne = η_ strand strand from rfl, show capOne = ε_ strand strand from rfl,
      tensorHom_def']
    monoidal

end HandlebodyCat

end Kirby
