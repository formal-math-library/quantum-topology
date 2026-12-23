import Canon.Lemmas.AGS.ActionFamily
import Canon.Lemmas.AGS.FamilyLift
import Canon.Lemmas.TensorCat.RegularModule
import Canon.Lemmas.TensorCat.Unitarise.PositiveAverage

/-!
# Loops act unitarily

In a unitary braided fusion category multiplicative families of operators on an object `W` with the
exchange relations of loops are all unitary for one positive form on `W`: the average of a form over
a family of loops is a form for which the loops are unitary, and the average over a second family
keeps the unitarity of the first.

## Main definitions

* `FurtherTheory.AGS.IsUnitaryFor φ G`: the operators `φ` are unitary for the form `G`.

## Main results

* `FurtherTheory.AGS.isUnitaryFor_actionAvg`, `FurtherTheory.AGS.IsUnitaryFor.actionAvg`: averages.
* `FurtherTheory.AGS.exists_isUnitaryFor`: the positive form.
-/

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory TensorCat DaggerCategory
open _root_.AGS

namespace FurtherTheory.AGS

/-- The partial trace of a map carried past an object. -/
theorem ptrace_conjLeft {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    (A A' P : C) [ExactPairing A A'] [ExactPairing A' A] {Q Q' : C} (t : A ⊗ Q ⟶ A ⊗ Q') :
    ActionTrace.ptrace (M := C) A A' (conjLeft P t) =
      P ◁ ActionTrace.ptrace (M := C) A A' t := by
  have h₁ : η_ A' A ▷ P ⊗≫ A' ◁ (β_ A P).hom =
      𝟙 (𝟙_ C ⊗ P) ⊗≫ P ◁ η_ A' A ⊗≫ (β_ A' P).inv ▷ A ⊗≫ 𝟙 _ := by
    have h := braiding_naturality_left (η_ A' A) P
    rw [braiding_tensor_left_hom, braiding_tensorUnit_left] at h
    calc _ = (η_ A' A ▷ P ≫ (α_ A' A P).hom ≫ A' ◁ (β_ A P).hom ≫ (α_ A' P A).inv) ≫
          ((β_ A' P).hom ≫ (β_ A' P).inv) ▷ A ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id]; monoidal
      _ = (η_ A' A ▷ P ≫ (α_ A' A P).hom ≫ A' ◁ (β_ A P).hom ≫ (α_ A' P A).inv ≫
          (β_ A' P).hom ▷ A ≫ (α_ P A' A).hom) ⊗≫ (β_ A' P).inv ▷ A ⊗≫ 𝟙 _ := by
          monoidal
      _ = _ := by rw [h]; monoidal
  have h₂ : A' ◁ (β_ A P).inv ⊗≫ ε_ A A' ▷ P =
      𝟙 (A' ⊗ (P ⊗ A)) ⊗≫ (β_ A' P).hom ▷ A ⊗≫ P ◁ ε_ A A' ⊗≫ 𝟙 _ := by
    have h := braiding_naturality_left (ε_ A A') P
    rw [braiding_tensor_left_hom, braiding_tensorUnit_left] at h
    calc _ = 𝟙 _ ⊗≫ A' ◁ (β_ A P).inv ⊗≫ (ε_ A A' ▷ P ≫ (λ_ P).hom ≫ (ρ_ P).inv) ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ A' ◁ ((β_ A P).inv ≫ (β_ A P).hom) ⊗≫ (β_ A' P).hom ▷ A ⊗≫ P ◁ ε_ A A' ⊗≫
          𝟙 _ := by rw [h]; monoidal
      _ = _ := by rw [Iso.inv_hom_id]; monoidal
  simp only [ActionTrace.ptrace, MonoidalLeftAction.actionHomLeft,
    MonoidalLeftAction.actionHomRight, MonoidalLeftAction.actionUnitIso,
    MonoidalLeftAction.actionAssocIso, conjLeft]
  calc _ = 𝟙 _ ⊗≫ (η_ A' A ▷ P ⊗≫ A' ◁ (β_ A P).hom) ▷ Q ⊗≫ A' ◁ P ◁ t ⊗≫
        (A' ◁ (β_ A P).inv ⊗≫ ε_ A A' ▷ P) ▷ Q' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ P ◁ η_ A' A ▷ Q ⊗≫ ((β_ A' P).inv ▷ (A ⊗ Q) ≫ (A' ⊗ P) ◁ t) ⊗≫
        (β_ A' P).hom ▷ A ▷ Q' ⊗≫ P ◁ ε_ A A' ▷ Q' ⊗≫ 𝟙 _ := by rw [h₁, h₂]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ η_ A' A ▷ Q ⊗≫ P ◁ A' ◁ t ⊗≫ ((β_ A' P).inv ≫ (β_ A' P).hom) ▷ A ▷ Q' ⊗≫
        P ◁ ε_ A A' ▷ Q' ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = _ := by rw [Iso.inv_hom_id]; monoidal

variable {C : Type*} [Category C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]

section Average

attribute [local instance] Ocneanu.AveragingData.fintype Ocneanu.AveragingData.pairing
  Ocneanu.AveragingData.pairing'

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The average of maps carried past an object. -/
theorem actionAvg_conjLeft (d : Ocneanu.AveragingData ℂ C) (P : C) {Q Q' : C}
    (t : ∀ U : C, U ⊗ Q ⟶ U ⊗ Q') : d.actionAvg (M := C) (fun U => conjLeft P (t U)) =
      P ◁ d.actionAvg (M := C) t := by
  simp only [Ocneanu.AveragingData.actionAvg, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (ptrace_conjLeft _ _ P _)

/-- An average between two maps is the average of the maps between them. -/
theorem comp_actionAvg_comp (d : Ocneanu.AveragingData ℂ C) {V Q Q' X Y : C} (f : X ⟶ V ⊗ Q)
    (t : ∀ U : C, U ⊗ Q ⟶ U ⊗ Q') (f' : V ⊗ Q' ⟶ Y) :
    f ≫ V ◁ d.actionAvg (M := C) t ≫ f' =
      d.actionAvg (M := C) fun U => U ◁ f ≫ conjLeft V (t U) ≫ U ◁ f' := by
  rw [← actionAvg_conjLeft]
  refine Eq.trans ?_ (d.actionAvg_comp_left (M := C) f fun U => conjLeft V (t U) ≫ U ◁ f').symm
  exact congrArg (f ≫ ·) (d.actionAvg_comp_right (M := C) (fun U => conjLeft V (t U)) f').symm

end Average

variable [IsFusion ℂ C] [DaggerCategory C]

/-- The operators `φ` on `W` are unitary for the form `G`. -/
def IsUnitaryFor {W : C} (φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W) (G : W ⟶ W) : Prop :=
  ∀ V, φ V ≫ V ◁ G ≫ dagger (φ V) = V ◁ G

variable [IsUnitaryBraidedFusion C]

/-- The adjoint of a map carried past an object. -/
theorem dagger_conjLeft (P : C) {V V' Q Q' : C} (h : V ⊗ Q ⟶ V' ⊗ Q') :
    dagger (conjLeft P h) = conjLeft P (dagger h) := by
  simp only [conjLeft, dagger_comp, IsUnitaryFusion.dagger_whiskerLeft,
    IsUnitaryFusion.dagger_whiskerRight, IsUnitaryFusion.dagger_associator,
    IsUnitaryFusion.dagger_associator_inv, IsUnitaryBraidedFusion.dagger_braiding,
    IsUnitaryBraidedFusion.dagger_braiding_inv, Category.assoc]

variable {W : C} {φ ψ : ∀ V : C, V ⊗ W ⟶ V ⊗ W} {G : W ⟶ W}

section Average

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **The average of a form over a family of loops** is a form for which the loops are unitary. -/
theorem isUnitaryFor_actionAvg (d : Ocneanu.AveragingData ℂ C) (hψ : IsActionFamily ψ)
    (G : W ⟶ W) :
    IsUnitaryFor ψ (d.actionAvg (M := C) fun U => ψ U ≫ U ◁ G ≫ dagger (ψ U)) := fun V => by
  have hnat : ∀ {U U' : C} (f : U ⟶ U'), f ▷ W ≫ ψ U' ≫ U' ◁ G ≫ dagger (ψ U') =
      (ψ U ≫ U ◁ G ≫ dagger (ψ U)) ≫ f ▷ W := fun {U U'} f => by
    have h := congrArg (fun m => dagger m) (hψ.natural (dagger f))
    simp only [dagger_comp, dagger_dagger, IsUnitaryFusion.dagger_whiskerRight] at h
    rw [reassoc_of% hψ.natural f, ← whisker_exchange_assoc, ← h]
    simp only [Category.assoc]
  rw [comp_actionAvg_comp]
  refine Eq.trans (congrArg _ (funext fun U => ?_))
    (d.actionAvg_slide (M := C) V (fun U => ψ U ≫ U ◁ G ≫ dagger (ψ U)) hnat)
  show _ = (α_ U V W).inv ≫ (ψ (U ⊗ V) ≫ (U ⊗ V) ◁ G ≫ dagger (ψ (U ⊗ V))) ≫ (α_ U V W).hom
  rw [hψ.tensor]
  simp only [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft, dagger_conjLeft,
    IsUnitaryFusion.dagger_associator, IsUnitaryFusion.dagger_associator_inv, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc, conjLeft_comp, conjLeft_whiskerLeft,
    tensor_whiskerLeft]

/-- The average over a second family keeps the unitarity of the first, when the two families satisfy
an exchange relation with a unitary correction. -/
theorem IsUnitaryFor.actionAvg (d : Ocneanu.AveragingData ℂ C) (h : IsUnitaryFor φ G)
    {q : ∀ U V : C, U ⊗ V ≅ U ⊗ V} (hq : ∀ U V, dagger (q U V).hom = (q U V).inv)
    (hx : OperatorExchange (fun U V => (q U V).hom) φ ψ) :
    IsUnitaryFor φ (d.actionAvg (M := C) fun U => ψ U ≫ U ◁ G ≫ dagger (ψ U)) := fun V => by
  rw [comp_actionAvg_comp, ← actionAvg_conjLeft]
  refine congrArg _ (funext fun U => ?_)
  have e := hx U V
  have e' := congrArg (fun m => dagger m) e
  simp only [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft, dagger_conjLeft,
    IsUnitaryFusion.dagger_associator, IsUnitaryFusion.dagger_associator_inv,
    IsUnitaryFusion.dagger_whiskerRight, hq, Category.assoc] at e'
  simp only [conjLeft_comp, conjLeft_whiskerLeft, Category.assoc]
  rw [reassoc_of% e, e', ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, h V]
  have hα : (α_ U V W).hom ≫ U ◁ V ◁ G ≫ (α_ U V W).inv = (U ⊗ V) ◁ G :=
    (tensor_whiskerLeft U V G).symm
  rw [reassoc_of% hα, ← whisker_exchange_assoc]
  simp

end Average

variable {φ : ℕ → ∀ V : C, V ⊗ W ⟶ V ⊗ W} [RightRigidCategory C]
  {q : ℕ → ℕ → ∀ U V : C, U ⊗ V ≅ U ⊗ V}

/-- The positive form of a family of loops, for a positive dagger. -/
theorem exists_isUnitaryFor_of_isCStarFusion [IsCStarFusion C]
    (hq : ∀ i j U V, dagger (q i j U V).hom = (q i j U V).inv) :
    ∀ n, (∀ i < n, IsActionFamily (φ i)) → (∀ i j, i < j → j < n →
      OperatorExchange (fun U V => (q i j U V).hom) (φ i) (φ j)) →
        ∃ h : W ≅ W, ∀ i < n, IsUnitaryFor (φ i) (h.hom ≫ dagger h.hom)
  | 0, _, _ => ⟨Iso.refl W, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n + 1, hφ, hx => by
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
    obtain ⟨h, hh⟩ := exists_isUnitaryFor_of_isCStarFusion hq n (fun i hi => hφ i (by omega))
      fun i j hij hj => hx i j hij (by omega)
    have : IsCStarModuleCategory C C :=
      { toIsModuleCategory := (isExactModuleCategory_self ℂ C).toIsModuleCategory
        finite_semisimple := ⟨inferInstance, inferInstance⟩
        eq_zero_of_dagger_comp_self := IsUnitaryFusion.eq_zero_of_dagger_comp_self
        dagger_actionHom := fun f g => IsUnitaryFusion.dagger_tensorHom f g
        dagger_actionAssocIso := fun X Y Z => IsUnitaryFusion.dagger_associator X Y Z
        dagger_actionUnitIso := fun X => IsUnitaryFusion.dagger_leftUnitor X
        cstarPositive := IsCStarFusion.cstarPositive }
    obtain ⟨d, hd⟩ := exists_positive_averagingData C
    let g : ∀ U : C, U ⊗ W ⟶ U ⊗ W := fun U => φ n U ≫ U ◁ h.hom
    have : ∀ U, IsIso (φ n U) := fun U => (hφ n (by omega)).isIso U
    have : ∀ U, IsIso (g U) := fun U => inferInstance
    let u : W ⟶ W := d.actionAvg (M := C) fun U => g U ≫ dagger (g U)
    have hsa : dagger u = u := dagger_actionAvg_comp_dagger (N := C) hd g
    have hpos := fun (S : C) [Simple S] (w : S ⟶ W) (hw : w ≠ 0) =>
      actionAvg_comp_dagger_pos (N := C) hd g S w hw
    have : IsIso u := isIso_of_forall_simple_pos u hsa hpos
    obtain ⟨s, _, hs⟩ : ∃ s : W ⟶ W, IsIso s ∧ u = s ≫ dagger s := by
      refine exists_isIso_eq_comp_dagger_of_forall_simple u hsa fun S _ w => ?_
      rcases eq_or_ne w 0 with rfl | hw
      · exact ⟨0, le_rfl, by simp⟩
      · obtain ⟨r, hr, hr'⟩ := hpos S w hw
        exact ⟨r, hr.le, hr'⟩
    have hu : u = d.actionAvg (M := C) fun U =>
        φ n U ≫ U ◁ (h.hom ≫ dagger h.hom) ≫ dagger (φ n U) :=
      congrArg (fun t : ∀ U : C, U ⊗ W ⟶ U ⊗ W => d.actionAvg (M := C) t) (funext fun U => by
        simp [g, dagger_comp, IsUnitaryFusion.dagger_whiskerLeft])
    refine ⟨asIso s, fun i hi => ?_⟩
    show IsUnitaryFor (φ i) (s ≫ dagger s)
    rw [← hs, hu]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact (hh i hi).actionAvg d (hq i n) (hx i n hi (by omega))
    · exact isUnitaryFor_actionAvg d (hφ i hi) _

/-- **The loops are unitary for a positive form** `h h†`. -/
theorem exists_isUnitaryFor (hq : ∀ i j U V, dagger (q i j U V).hom = (q i j U V).inv) (n : ℕ)
    (hφ : ∀ i < n, IsActionFamily (φ i)) (hx : ∀ i j, i < j → j < n →
      OperatorExchange (fun U V => (q i j U V).hom) (φ i) (φ j)) :
    ∃ h : W ≅ W, ∀ i < n, IsUnitaryFor (φ i) (h.hom ≫ dagger h.hom) := by
  have := FurtherNotions.isCStarFusion C
  exact exists_isUnitaryFor_of_isCStarFusion hq n hφ hx

end FurtherTheory.AGS
