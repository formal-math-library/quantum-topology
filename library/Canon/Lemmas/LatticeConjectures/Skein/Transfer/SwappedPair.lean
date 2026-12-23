/-
Caps and the cups of the other side.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.Turn
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.MirrorMate
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.DualKink
import Canon.Lemmas.TensorCat.ExactPairing

/-!
# Caps with the cups of the other side

In a ribbon category a cap `X' ⊗ X ⟶ 𝟙` of an exact pairing determines the cup `𝟙 ⟶ X' ⊗ X`: the
cup of the pairing crossed and twisted. Such swapped pairs are closed under nesting, sheets and
passages, and their cups carry a morphism to its mate for their caps.

## Main definitions

* `LatticeConjectures.Skein.IsSwappedPair`: a cap with the cup of the other side.
* `LatticeConjectures.Skein.besideCup`: the cup that goes with `besideEval`.
* `LatticeConjectures.Skein.evalTranspose`: a cap as a morphism to the dual.

## Main results

* `LatticeConjectures.Skein.IsSwappedPair.nest`, `LatticeConjectures.Skein.IsSwappedPair.sheet`,
  `LatticeConjectures.Skein.IsSwappedPair.beside`: closure.
* `LatticeConjectures.Skein.IsSwappedPair.cup_comp`: the cups carry a morphism to its mate.
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace LatticeConjectures.Skein

open Modular

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable [BraidedCategory C]

/-- The cup of a sheeted object beside an object. -/
def besideCup {q' q : C × C} (c : 𝟙_ (C × C) ⟶ q' ⊗ q) {a' a : C} (ca : 𝟙_ C ⟶ a' ⊗ a) :
    𝟙_ C ⟶ ((tensor C).obj q' ⊗ a') ⊗ ((tensor C).obj q ⊗ a) :=
  nestCups ca (mapCup (tensor C) c) ≫ (half q' a').inv ▷ _

/-- Two caps across the interchange are the caps nested, the left legs crossed. -/
theorem tensorμ_comp_caps {X' X Y' Y : C} (e : X' ⊗ X ⟶ 𝟙_ C) (e' : Y' ⊗ Y ⟶ 𝟙_ C) :
    tensorμ X' Y' X Y ≫ (e ⊗ₘ e') ≫ (λ_ (𝟙_ C)).hom =
      (β_ Y' X').inv ▷ (X ⊗ Y) ≫ nestEval e e' := by
  have h : Y' ◁ e =
      (α_ _ _ _).inv ≫ (β_ Y' X').hom ▷ X ≫ (α_ _ _ _).hom ≫
        X' ◁ (β_ Y' X).hom ≫ (α_ _ _ _).inv ≫ e ▷ Y' ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
    have hn := braiding_naturality_right Y' e
    rw [braiding_tensor_right_hom, braiding_tensorUnit_right] at hn
    rw [← cancel_mono ((ρ_ Y').hom ≫ (λ_ Y').inv)]
    simpa using hn
  rw [nestEval, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]
  calc
    _ = 𝟙 _ ⊗≫ X' ◁ (β_ Y' X).hom ▷ Y ⊗≫ e ▷ (Y' ⊗ Y) ⊗≫ e' := by
      rw [tensorμ, tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ Y' X').inv ≫ (β_ Y' X').hom) ▷ (X ⊗ Y) ⊗≫
        X' ◁ (β_ Y' X).hom ▷ Y ⊗≫ e ▷ (Y' ⊗ Y) ⊗≫ e' := by
      rw [Iso.inv_hom_id]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ Y' X').inv ▷ (X ⊗ Y) ⊗≫ (Y' ◁ e) ▷ Y ⊗≫ e' := by
      rw [h]; monoidal
    _ = _ := by monoidal

/-- Two cups across the interchange are the cups nested, the left legs crossed. -/
theorem cups_comp_tensorδ {X' X Y' Y : C} (c : 𝟙_ C ⟶ X' ⊗ X) (c' : 𝟙_ C ⟶ Y' ⊗ Y) :
    (λ_ (𝟙_ C)).inv ≫ (c ⊗ₘ c') ≫ tensorδ X' Y' X Y =
      nestCups c' c ≫ (β_ Y' X').hom ▷ (X ⊗ Y) := by
  have h : (λ_ Y').inv ≫ c ▷ Y' ≫ (α_ _ _ _).hom ≫ X' ◁ (β_ Y' X).inv ≫ (α_ _ _ _).inv =
      (ρ_ Y').inv ≫ Y' ◁ c ≫ (α_ _ _ _).inv ≫ (β_ Y' X').hom ▷ X := by
    have hn := braiding_naturality_right Y' c
    rw [braiding_tensor_right_hom, braiding_tensorUnit_right] at hn
    rw [← cancel_mono ((α_ _ _ _).hom ≫ X' ◁ (β_ Y' X).hom ≫ (α_ _ _ _).inv)]
    simp only [Category.assoc] at hn ⊢
    rw [Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id]
    rw [hn]
    simp
  calc
    _ = 𝟙 _ ⊗≫ c' ⊗≫ ((λ_ Y').inv ≫ c ▷ Y' ≫ (α_ _ _ _).hom ≫ X' ◁ (β_ Y' X).inv ≫
        (α_ _ _ _).inv) ▷ Y ⊗≫ 𝟙 _ := by
      rw [tensorHom_def', tensorδ]; monoidal
    _ = _ := by rw [h, nestCups]; monoidal

variable (θ : 𝟭 C ≅ 𝟭 C)

/-- The cap `e` is that of an exact pairing and `c` is its cup crossed and twisted to the other
side. -/
def IsSwappedPair {X X' : C} (e : X' ⊗ X ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ X' ⊗ X) : Prop :=
  ∃ p : ExactPairing X X', @ExactPairing.evaluation C _ _ X X' p = e ∧
    @ExactPairing.coevaluation C _ _ X' X (@Pivotal.twistedSwap C _ _ _ X X' p (θ.app X)) = c

variable {θ} {X X' Y Y' : C} {eX : X' ⊗ X ⟶ 𝟙_ C} {eY : Y' ⊗ Y ⟶ 𝟙_ C}
  {cX : 𝟙_ C ⟶ X' ⊗ X} {cY : 𝟙_ C ⟶ Y' ⊗ Y}

namespace IsSwappedPair

/-- The left leg may be read through an isomorphism. -/
theorem congr (h : IsSwappedPair θ eX cX) {X'' : C} (i : X'' ≅ X') :
    IsSwappedPair θ (i.hom ▷ X ≫ eX) (cX ≫ i.inv ▷ X) := by
  obtain ⟨p, he, hc⟩ := h
  refine ⟨@exactPairingCongrRight C _ _ X X'' X' p i, by rw [← he]; rfl, ?_⟩
  rw [← hc, Pivotal.twistedSwap_coevaluation, Pivotal.twistedSwap_coevaluation]
  change ((η_ X X' ≫ X ◁ i.inv) ≫ (β_ X'' X).inv) ≫ X'' ◁ (θ.app X).inv = _
  simp only [Category.assoc, braiding_inv_naturality_right_assoc]
  rw [whisker_exchange]

/-- The right leg may be read through an isomorphism. -/
theorem congrRight (h : IsSwappedPair θ eX cX) {X'' : C} (i : X'' ≅ X) :
    IsSwappedPair θ (X' ◁ i.hom ≫ eX) (cX ≫ X' ◁ i.inv) := by
  obtain ⟨p, he, hc⟩ := h
  refine ⟨@exactPairingCongrLeft C _ _ X'' X X' p i, by rw [← he]; rfl, ?_⟩
  rw [← hc, Pivotal.twistedSwap_coevaluation, Pivotal.twistedSwap_coevaluation]
  change ((η_ X X' ≫ i.inv ▷ X') ≫ (β_ X' X'').inv) ≫ X' ◁ (θ.app X'').inv = _
  simp only [Category.assoc, braiding_inv_naturality_left_assoc, Iso.app_inv,
    ← MonoidalCategory.whiskerLeft_comp]
  exact congrArg (fun g => η_ X X' ≫ (β_ X' X).inv ≫ X' ◁ g) (θ.inv.naturality i.inv)

/-- **The cups carry a morphism to its mate for the caps.** -/
theorem cup_comp (hX : IsSwappedPair θ eX cX) (hY : IsSwappedPair θ eY cY) {f : X ⟶ Y}
    {f' : Y' ⟶ X'} (h : IsMate eX eY f f') : cX ≫ X' ◁ f = cY ≫ f' ▷ Y := by
  obtain ⟨p, rfl, rfl⟩ := hX
  obtain ⟨p', rfl, rfl⟩ := hY
  have hm : f' = Pivotal.rightMate X X' Y Y' f := by
    let _ := @BraidedCategory.exactPairing_swap C _ _ _ X X' p
    have key : ∀ g : Y' ⟶ X', g ▷ X ≫ ε_ X X' = Y' ◁ f ≫ ε_ Y Y' →
        g = Pivotal.rightMate X X' Y Y' f := fun g hg => by
      rw [← Category.comp_id g, Pivotal.rightMate]
      calc
        _ = 𝟙 _ ⊗≫ g ⊗≫ (X' ◁ η_ X X' ⊗≫ ε_ X X' ▷ X') ⊗≫ 𝟙 _ := by
          rw [ExactPairing.coevaluation_evaluation'']; monoidal
        _ = 𝟙 _ ⊗≫ (g ▷ 𝟙_ C ≫ X' ◁ η_ X X') ⊗≫ ε_ X X' ▷ X' ⊗≫ 𝟙 _ := by monoidal
        _ = 𝟙 _ ⊗≫ Y' ◁ η_ X X' ⊗≫ (g ▷ X ≫ ε_ X X') ▷ X' ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
        _ = _ := by rw [hg]; monoidal
    exact key f' h
  have hn : θ.inv.app X ≫ f = f ≫ θ.inv.app Y := (θ.inv.naturality f).symm
  have hf : η_ Y Y' ≫ Y ◁ f' = η_ X X' ≫ f ▷ X' := by rw [hm, Pivotal.coevaluation_rightMate]
  rw [Pivotal.twistedSwap_coevaluation, Pivotal.twistedSwap_coevaluation]
  simp only [Category.assoc, Iso.app_inv, ← MonoidalCategory.whiskerLeft_comp]
  rw [hn, MonoidalCategory.whiskerLeft_comp, ← braiding_inv_naturality_left_assoc,
    ← reassoc_of% hf, braiding_inv_naturality_right_assoc, whisker_exchange]

/-- Nested caps have nested cups. -/
theorem nest (hθ : TensorCat.IsTwist θ) (hX : IsSwappedPair θ eX cX)
    (hY : IsSwappedPair θ eY cY) :
    IsSwappedPair θ (nestEval eX eY) (nestCups cY cX) := by
  obtain ⟨p, rfl, rfl⟩ := hX
  obtain ⟨p', rfl, rfl⟩ := hY
  let pt : ExactPairing (X ⊗ Y) (Y' ⊗ X') := @ExactPairing.tensor C _ _ X Y X' Y' p p'
  refine ⟨pt, ?_, ?_⟩
  · rw [ExactPairing.tensor_evaluation, nestEval]
    monoidal
  let q : ExactPairing (Y' ⊗ X') (X ⊗ Y) :=
    @ExactPairing.tensor C _ _ Y' X' Y X (Pivotal.twistedSwap Y Y' (θ.app Y))
      (Pivotal.twistedSwap X X' (θ.app X))
  let q' : ExactPairing (Y' ⊗ X') (X ⊗ Y) :=
    @Pivotal.twistedSwap C _ _ _ (X ⊗ Y) (Y' ⊗ X') pt (θ.app (X ⊗ Y))
  have hm := Pivotal.matesAgree_twistedSwap_tensor X X' Y Y' (Y' ⊗ X') (θ.app X) (θ.app Y)
    (θ.app (X ⊗ Y)) (by simpa [Pivotal.monodromy] using hθ X Y)
  have hr : @Pivotal.rightMate C _ _ (X ⊗ Y) (Y' ⊗ X') (X ⊗ Y) (Y' ⊗ X') pt pt (𝟙 _) = 𝟙 _ := by
    refine Pivotal.eq_of_whiskerLeft_comp_evaluation_eq (X := X ⊗ Y) (X' := Y' ⊗ X') ?_
    have h₁ := @Pivotal.rightMate_evaluation C _ _ (X ⊗ Y) (Y' ⊗ X') (X ⊗ Y) (Y' ⊗ X') pt pt (𝟙 _)
    change _ ◁ _ ≫ @ExactPairing.evaluation C _ _ (Y' ⊗ X') (X ⊗ Y) q' =
      _ ◁ _ ≫ @ExactPairing.evaluation C _ _ (Y' ⊗ X') (X ⊗ Y) q'
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Pivotal.twistedSwap_evaluation,
      Pivotal.swapEvaluation, whisker_exchange_assoc, braiding_naturality_right_assoc, h₁,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  unfold Pivotal.MatesAgree at hm
  rw [hr] at hm
  have he := @Pivotal.leftMate_evaluation C _ _ (X ⊗ Y) (Y' ⊗ X') (X ⊗ Y) (Y' ⊗ X') q' q (𝟙 _)
  rw [← hm, MonoidalCategory.whiskerLeft_id, Category.id_comp, id_whiskerRight,
    Category.id_comp] at he
  let _ := Pivotal.twistedSwap X X' (θ.app X)
  let _ := Pivotal.twistedSwap Y Y' (θ.app Y)
  rw [ExactPairing.coevaluation_eq_of_evaluation_eq q' q he, ExactPairing.tensor_coevaluation,
    nestCups]
  monoidal

/-- The caps of the two sheets have as cups the cups of the sheets. -/
theorem sheet (hθ : TensorCat.IsTwist θ) {q' q : C × C} {e : q' ⊗ q ⟶ 𝟙_ (C × C)}
    {c : 𝟙_ (C × C) ⟶ q' ⊗ q} (h₁ : IsSwappedPair θ e.1 c.1) (h₂ : IsSwappedPair θ e.2 c.2) :
    IsSwappedPair θ (mapCap (tensor C) e) (mapCup (tensor C) c) := by
  have hE : mapCap (tensor C) e = (β_ q'.2 q'.1).inv ▷ _ ≫ nestEval e.1 e.2 :=
    tensorμ_comp_caps e.1 e.2
  have hC : mapCup (tensor C) c = nestCups c.2 c.1 ≫ (β_ q'.2 q'.1).hom ▷ _ :=
    cups_comp_tensorδ c.1 c.2
  rw [hE, hC]
  exact (h₁.nest hθ h₂).congr (β_ q'.2 q'.1).symm

/-- A sheeted object beside an object. -/
theorem beside (hθ : TensorCat.IsTwist θ) {q' q : C × C} {e : q' ⊗ q ⟶ 𝟙_ (C × C)}
    {c : 𝟙_ (C × C) ⟶ q' ⊗ q} (h₁ : IsSwappedPair θ e.1 c.1) (h₂ : IsSwappedPair θ e.2 c.2)
    {a' a : C} {ea : a' ⊗ a ⟶ 𝟙_ C} {ca : 𝟙_ C ⟶ a' ⊗ a} (ha : IsSwappedPair θ ea ca) :
    IsSwappedPair θ (besideEval e ea) (besideCup c ca) :=
  ((h₁.sheet hθ h₂).nest hθ ha).congr (half q' a')

end IsSwappedPair

variable [RightRigidCategory C]

/-- A chosen cap has the cup of the other side. -/
theorem isSwappedPair_evaluation (X : C) : IsSwappedPair θ (ε_ X Xᘁ) (leftCup θ X) :=
  ⟨HasRightDual.exact, rfl, Category.assoc _ _ _⟩

/-- The cap of the other side has the chosen cup. -/
theorem isSwappedPair_swap (hθ : TensorCat.IsRibbon θ) (X : C) :
    IsSwappedPair θ (θ.hom.app X ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ) (η_ X Xᘁ) := by
  refine ⟨TensorCat.twistedPairing θ X, rfl, ?_⟩
  rw [Pivotal.twistedSwap_coevaluation, TensorCat.twistedPairing,
    Pivotal.twistedSwap_coevaluation]
  simp only [Iso.app_inv, Category.assoc]
  have h : η_ X Xᘁ ≫ (β_ Xᘁ X).inv ≫ Xᘁ ◁ θ.inv.app X =
      η_ X Xᘁ ≫ (β_ X Xᘁ).hom ≫ Xᘁ ◁ θ.hom.app X :=
    hθ.twistedPairing_coevaluation_eq X
  dsimp only [Functor.id_obj] at h ⊢
  rw [reassoc_of% h]
  rw [braiding_inv_naturality_right_assoc, Iso.hom_inv_id_assoc]
  have hn := Pivotal.coevaluation_comp_whiskerLeft_inv_of_rightMate X (Xᘁ : C)
    (t := θ.app X) (t' := θ.app (Xᘁ : C)) (hθ.rightMate_app X (Xᘁ : C))
  simp only [Iso.app_inv] at hn
  rw [← whisker_exchange, reassoc_of% hn, ← comp_whiskerRight]
  simp

omit [BraidedCategory C] in
/-- A cap as a morphism to the dual of its right leg. -/
def evalTranspose (e : X' ⊗ X ⟶ 𝟙_ C) : X' ⟶ Xᘁ :=
  (ρ_ X').inv ≫ X' ◁ η_ X Xᘁ ≫ (α_ _ _ _).inv ≫ e ▷ Xᘁ ≫ (λ_ _).hom

omit [BraidedCategory C] in
/-- A cap is its transpose followed by the chosen cap. -/
theorem evalTranspose_evaluation (e : X' ⊗ X ⟶ 𝟙_ C) :
    evalTranspose e ▷ X ≫ ε_ X Xᘁ = e := by
  rw [evalTranspose]
  calc
    _ = 𝟙 _ ⊗≫ X' ◁ η_ X Xᘁ ▷ X ⊗≫ (e ▷ (Xᘁ ⊗ X) ≫ 𝟙_ C ◁ ε_ X Xᘁ) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X' ◁ (η_ X Xᘁ ▷ X ⊗≫ X ◁ ε_ X Xᘁ) ⊗≫ e := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

omit [BraidedCategory C] in
/-- A morphism into a dual is the transpose of the cap that it gives. -/
theorem evalTranspose_whiskerRight_evaluation (g : X' ⟶ Xᘁ) :
    evalTranspose (g ▷ X ≫ ε_ X Xᘁ) = g := by
  rw [evalTranspose]
  calc
    _ = 𝟙 _ ⊗≫ (X' ◁ η_ X Xᘁ ≫ g ▷ (X ⊗ Xᘁ)) ⊗≫ ε_ X Xᘁ ▷ Xᘁ ⊗≫ 𝟙 _ := by monoidal
    _ = g ⊗≫ (Xᘁ ◁ η_ X Xᘁ ⊗≫ ε_ X Xᘁ ▷ Xᘁ) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

omit [BraidedCategory C] in
/-- The transpose of a cap read through a morphism on its left leg. -/
theorem evalTranspose_whiskerRight {X'' : C} (g : X'' ⟶ X') (e : X' ⊗ X ⟶ 𝟙_ C) :
    evalTranspose (g ▷ X ≫ e) = g ≫ evalTranspose e := by
  simp only [evalTranspose, comp_whiskerRight, Category.assoc]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    rightUnitor_inv_naturality_assoc]

omit [BraidedCategory C] in
/-- The transpose of a cap read through a morphism on its right leg. -/
theorem evalTranspose_comp_right (h : Y ⟶ X) (e : X' ⊗ X ⟶ 𝟙_ C) :
    evalTranspose (X' ◁ h ≫ e) = evalTranspose e ≫ hᘁ := by
  conv_lhs => rw [← evalTranspose_evaluation e]
  rw [whisker_exchange_assoc, ← rightAdjointMate_comp_evaluation h, ← comp_whiskerRight_assoc,
    evalTranspose_whiskerRight_evaluation]

/-- A cup is the cup of the other side of the dual, read through the transpose of its cap. -/
theorem IsSwappedPair.cup_evalTranspose (h : IsSwappedPair θ eX cX) :
    cX ≫ evalTranspose eX ▷ X = leftCup θ X := by
  have hm : IsMate (ε_ X Xᘁ) eX (𝟙 X) (evalTranspose eX) := by
    rw [IsMate, MonoidalCategory.whiskerLeft_id, Category.id_comp, evalTranspose_evaluation]
  simpa using ((isSwappedPair_evaluation X).cup_comp h hm).symm

/-- **A transposed cap is a transpose of the cap from the other side**: where the cup of a
swapped pair straightens the strand against a cap `e'`, the two morphisms to the dual agree. -/
theorem IsSwappedPair.capTranspose_eq (h : IsSwappedPair θ eX cX) (e' : X ⊗ X' ⟶ 𝟙_ C)
    (hz : (λ_ X').inv ≫ cX ▷ X' ≫ (α_ _ _ _).hom ≫ X' ◁ e' ≫ (ρ_ X').hom = 𝟙 X') :
    capTranspose θ e' = evalTranspose eX := by
  rw [capTranspose, ← h.cup_evalTranspose, comp_whiskerRight, Category.assoc,
    associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality,
    reassoc_of% hz]

end LatticeConjectures.Skein
