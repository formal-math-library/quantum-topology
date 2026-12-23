/-
Serre twists read in the homotopy category.
-/
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.Pairings
import Canon.FusionFieldTheory.Proofs.Caps.SerreNatural
import Canon.Lemmas.Links2.Proofs.SerreTwist.Evaluation

/-!
# Serre twists read in the homotopy category

## Main results

* `Published2.Links.SerreTwist.isSerreTwist_iff`
-/

universe v u

open CategoryTheory MonoidalCategory HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismProgram.Noncompact CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionOne (hoLabels firstTensor lastTensor)

noncomputable section

namespace Published2.Links.SerreTwist

section Algebra

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] {X Y X' Z : D}

/-- The snake of a coevaluation followed by a morphism is the morphism. -/
theorem leftSnake_coevaluation (p : ExactPairing X Y) (g : X ⟶ X') :
    leftSnake (p.coevaluation' ≫ g ▷ Y) p.evaluation' = g := by
  have e : leftSnake (p.coevaluation' ≫ g ▷ Y) p.evaluation' =
      (λ_ X).inv ≫ (p.coevaluation' ▷ X ≫ (α_ X Y X).hom ≫ X ◁ p.evaluation') ≫ (ρ_ X).hom ≫ g := by
    simp only [leftSnake, comp_whiskerRight, Category.assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
    simp
  rw [e, p.evaluation_coevaluation']
  simp

/-- A morphism before the second factor of the pairing of a snake. -/
theorem leftSnake_whiskerLeft (c : 𝟙_ D ⟶ X ⊗ Y) {Z' : D} (g : Z' ⟶ Z) (e : Y ⊗ Z ⟶ 𝟙_ D) :
    leftSnake c (Y ◁ g ≫ e) = g ≫ leftSnake c e := by
  simp only [leftSnake, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc]
  simp

end Algebra

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}
  [MonoidalCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
  [SymmetricCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
  (h : InducedComparisons (C ⋙ truncation 1 1))

/-- The second of three labels beside the first. -/
def swapTensor (T : hoCat ((C ⋙ truncation 1 1).obj (3 : ℕ))) :
    (hoLabels (C ⋙ truncation 1 1) (SegalGamma.segalMorphism 3 1)).obj T ⊗
        (hoLabels (C ⋙ truncation 1 1) (SegalGamma.segalMorphism 3 0)).obj T ≅
      (hoLabels (C ⋙ truncation 1 1) (SegalGamma.ofFun ![1, 1, 0])).obj T :=
  tensorIsoAt (C ⋙ truncation 1 1) h.tensorIso (SegalGamma.ofFun ![2, 1, 0])
    (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide))
    (SegalGamma.hom_ext (by decide)) T

/-- The comparison of the exchanged labels is the one after the braiding. -/
theorem braiding_swapTensor (T : hoCat ((C ⋙ truncation 1 1).obj (3 : ℕ))) :
    (β_ _ _).hom ≫ (swapTensor h T).hom = (firstTensor h T).hom :=
  braiding_tensorIsoAt h T _ _ _ (SegalGamma.hom_ext (by decide)) _ _ _

/-- A twist in a frame, read in the homotopy category. -/
theorem reads_twist {P : LabelBicat hC threeLabel} {T : hoCat ((C ⋙ truncation 1 1).obj (3 : ℕ))}
    (hT : P.mark = cellPoint (X := C.obj (3 : ℕ)) T.as)
    {x x' x₂ o m q t : LabelBicat hC oneLabel} (F : TwistFrame P x x' x₂ o m q t) {L : o ⟶ m}
    {k : m ⟶ o} {s : x₂ ⟶ x}
    {ℓ : (hoLabels (C ⋙ truncation 1 1) (SegalGamma.ofFun ![0, 0, 0])).obj T ⟶
      (hoLabels (C ⋙ truncation 1 1) (SegalGamma.ofFun ![1, 1, 0])).obj T}
    {κ : (hoLabels (C ⋙ truncation 1 1) (SegalGamma.ofFun ![1, 1, 0])).obj T ⟶
      (hoLabels (C ⋙ truncation 1 1) (SegalGamma.ofFun ![0, 0, 0])).obj T}
    {σ : (hoLabels (C ⋙ truncation 1 1) (SegalGamma.segalMorphism 3 2)).obj T ⟶
      (hoLabels (C ⋙ truncation 1 1) (SegalGamma.segalMorphism 3 0)).obj T}
    (hL : Reads₁ L ℓ) (hk : Reads₁ k κ) (hs : Reads₁ s σ) :
    Reads₁ (F.twist L k s) (σ ≫ leftSnake ((unitAt h T).hom ≫ ℓ ≫ (firstTensor h T).inv)
      ((swapTensor h T).hom ≫ κ ≫ (unitAt h T).inv)) := by
  have c₁ : IsComparison h F.pairing (swapTensor h T) :=
    isComparison_tensorIsoAt hT _ _ _ _ F.pairing_eq
  have c₂ : IsComparison h F.copyPairing (lastTensor h T) :=
    isComparison_tensorIsoAt hT _ _ _ _ F.copyPairing_eq
  have r := reads_leftSnake h hT F.unitLeft_eq F.left_eq F.right_eq F.unitRight_eq hL
    ((c₂.reads_tensor c₁ (reads_id (hasCompleteCells hC oneLabel) c₁.marks.1) hs).comp hk)
  rw [← leftSnake_whiskerLeft]
  simpa [TwistFrame.twist, TwistFrame.copyEv] using r

include h in
/-- **Serre twists belong to left adjoints of the evaluation.** -/
theorem exists_adjHom_of_isSerreTwist {a : LabelBicat hC oneLabel}
    {A : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))} {S : a ⟶ a} {s : A ⟶ A} (hS : Reads₁ S s)
    (hT : IsSerreTwist a S) :
    ∃ (y : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) (p : ExactPairing A y),
      AdjHom (hasCompleteCells hC oneLabel) (p.coevaluation' ≫ s ▷ y : 𝟙_ _ ⟶ A ⊗ y)
        ((β_ A y).hom ≫ p.evaluation' : A ⊗ y ⟶ 𝟙_ _) := by
  obtain ⟨P, x, x', x₂, o, m, q, t, F, L, k, s₀, e, ⟨⟨adj⟩, hev, hs, he, ⟨i⟩⟩⟩ := hT
  obtain ⟨T, hT⟩ : ∃ T : hoCat ((C ⋙ truncation 1 1).obj (3 : ℕ)),
      P.mark = cellPoint (X := C.obj (3 : ℕ)) T.as :=
    ⟨hoCat.mk (readPoint (X := C.obj (3 : ℕ)) P.mark), (cellPoint_readPoint P.mark).symm⟩
  have c₁ : IsComparison h F.pairing (swapTensor h T) :=
    isComparison_tensorIsoAt hT _ _ _ _ F.pairing_eq
  have c₂ : IsComparison h F.copyPairing (lastTensor h T) :=
    isComparison_tensorIsoAt hT _ _ _ _ F.copyPairing_eq
  have ho : o.mark = cellPoint (X := C.obj (1 : ℕ))
      ((hoLabels (C ⋙ truncation 1 1) (SegalGamma.ofFun ![0, 0, 0])).obj T).as :=
    (congrArg (fun a : LabelBicat hC oneLabel => a.mark) F.unit_eq).symm.trans (mark_labelMap _ hT)
  obtain ⟨ℓ, hℓ⟩ := exists_morphism₁ L ho c₁.marks.2.2
  obtain ⟨κ, hκ⟩ := exists_morphism₁ k c₁.marks.2.2 ho
  obtain ⟨σ, hσ⟩ := exists_morphism₁ s₀ c₂.marks.2.1
    c₁.marks.2.1
  obtain ⟨ε, hε⟩ := exists_morphism₁ e c₁.marks.2.1 hS.src_eq
  have := hσ.isInvertible_iff.1 hs
  have := hε.isInvertible_iff.1 he
  obtain ⟨p, hp⟩ := exists_exactPairing_of_isEvaluation c₁ hκ (unitAt h T) hev
  obtain ⟨v, hv⟩ := (bijective_coevaluation_comp_whiskerRight p _).2
    ((unitAt h T).hom ≫ ℓ ≫ (firstTensor h T).inv)
  simp only at hv
  have r : (σ ≫ leftSnake ((unitAt h T).hom ≫ ℓ ≫ (firstTensor h T).inv)
      ((swapTensor h T).hom ≫ κ ≫ (unitAt h T).inv)) ≫ ε = σ ≫ ε ≫ s :=
    (((reads_twist h hT F hℓ hκ hσ).comp hε).eq_iff (hσ.comp (hε.comp hS))).2 ⟨i⟩
  rw [← hp, ← hv, leftSnake_coevaluation, Category.assoc, cancel_epi] at r
  refine ⟨_, @exactPairingCongrLeft _ _ _ _ _ _ p (asIso ε).symm, ?_⟩
  refine AdjHom.of_iso (hC := hC) ⟨_, _, L, k, hℓ, hκ, ⟨adj⟩⟩ (unitAt h T)
    ((firstTensor h T).symm ≪≫ whiskerRightIso (asIso ε) _) ?_ ?_
  · show _ = (p.coevaluation' ≫ ε ▷ _) ≫ s ▷ _
    rw [Category.assoc, ← comp_whiskerRight, ← r, comp_whiskerRight, reassoc_of% hv]
    simp
  · show _ = (β_ A _).hom ≫ _ ◁ inv ε ≫ p.evaluation'
    rw [← BraidedCategory.braiding_naturality_left_assoc, hp, reassoc_of% braiding_swapTensor h T]
    simp

include h in
/-- **Left adjoints of the evaluation give Serre twists.** -/
theorem isSerreTwist_of_adjHom {a : LabelBicat hC oneLabel}
    {A : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))} {S : a ⟶ a} {s : A ⟶ A} (hS : Reads₁ S s)
    {y : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))} (p : ExactPairing A y)
    (hadj : AdjHom (hasCompleteCells hC oneLabel) (p.coevaluation' ≫ s ▷ y : 𝟙_ _ ⟶ A ⊗ y)
      ((β_ A y).hom ≫ p.evaluation' : A ⊗ y ⟶ 𝟙_ _)) : IsSerreTwist a S := by
  obtain ⟨W, T, hT, ⟨ix⟩, ⟨iy⟩, ⟨jx⟩⟩ : ∃ (W : LabelBicat hC sixLabel)
      (T : hoCat ((C ⋙ truncation 1 1).obj (3 : ℕ))),
      ((labelMap hC headThree).obj W).mark = cellPoint (X := C.obj (3 : ℕ)) T.as ∧
        Nonempty (A ≅ (hoLabels (C ⋙ truncation 1 1) (SegalGamma.segalMorphism 3 0)).obj T) ∧
        Nonempty (y ≅ (hoLabels (C ⋙ truncation 1 1) (SegalGamma.segalMorphism 3 1)).obj T) ∧
        Nonempty (A ≅ (hoLabels (C ⋙ truncation 1 1) (SegalGamma.segalMorphism 3 2)).obj T) := by
    obtain ⟨V, comp⟩ := exists_components₆ (h := h) ![A, y, A, A, A, A]
    exact ⟨⟨cellPoint (X := C.obj (6 : ℕ)) V.as⟩, _, mark_labelMap headThree rfl,
      comp headThree _ 0 (SegalGamma.hom_ext (by decide)),
      comp headThree _ 1 (SegalGamma.hom_ext (by decide)),
      comp headThree _ 2 (SegalGamma.hom_ext (by decide))⟩
  let F := headFrame W
  have c₁ : IsComparison h F.pairing (swapTensor h T) :=
    isComparison_tensorIsoAt hT _ _ _ _ F.pairing_eq
  have c₂ : IsComparison h F.copyPairing (lastTensor h T) :=
    isComparison_tensorIsoAt hT _ _ _ _ F.copyPairing_eq
  have ho : (imgU W).mark = cellPoint (X := C.obj (1 : ℕ))
      ((hoLabels (C ⋙ truncation 1 1) (SegalGamma.ofFun ![0, 0, 0])).obj T).as :=
    (congrArg (fun a : LabelBicat hC oneLabel => a.mark) F.unit_eq).symm.trans (mark_labelMap _ hT)
  let q := @exactPairingCongr _ _ _ _ _ _ _ p ix.symm iy.symm
  have hq : q.evaluation' = (iy.inv ⊗ₘ ix.inv) ≫ p.evaluation' := by
    rw [tensorHom_def', Category.assoc]
    rfl
  have hq' : q.coevaluation' = p.coevaluation' ≫ (ix.hom ⊗ₘ iy.hom) := by
    rw [tensorHom_def']
    exact Category.assoc _ _ _
  obtain ⟨L, hL⟩ := exists_reads₁ ((unitAt h T).inv ≫ (q.coevaluation' ≫
    (ix.inv ≫ s ≫ ix.hom) ▷ _) ≫ (firstTensor h T).hom) ho c₁.marks.2.2
  obtain ⟨k, hk⟩ := exists_reads₁ ((swapTensor h T).inv ≫ q.evaluation' ≫ (unitAt h T).hom)
    c₁.marks.2.2 ho
  obtain ⟨s₀, hs⟩ := exists_reads₁ (jx.inv ≫ ix.hom) c₂.marks.2.1 c₁.marks.2.1
  obtain ⟨e, he⟩ := exists_reads₁ ix.inv c₁.marks.2.1 hS.src_eq
  refine ⟨_, _, _, _, _, _, _, _, F, L, k, s₀, e, ⟨?_, isEvaluation_of_exactPairing c₁ hk
    (unitAt h T) q (by simp), hs.isInvertible_iff.2 inferInstance,
    he.isInvertible_iff.2 inferInstance, ?_⟩⟩
  · refine (AdjHom.of_iso (hC := hC) hadj (unitAt h T).symm ((ix ⊗ᵢ iy) ≪≫ firstTensor h T) ?_
      ?_).nonempty_adjunction hL hk
    · simp [hq', ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc]
    · have e : (firstTensor h T).inv ≫ (β_ _ _).hom = (swapTensor h T).inv := by
        rw [Iso.inv_comp_eq, ← braiding_swapTensor]
        simp
      simp [hq, ← reassoc_of% e]
  · have e : ((jx.inv ≫ ix.hom) ≫ leftSnake ((unitAt h T).hom ≫ ((unitAt h T).inv ≫
        (q.coevaluation' ≫ (ix.inv ≫ s ≫ ix.hom) ▷ _) ≫ (firstTensor h T).hom) ≫
          (firstTensor h T).inv) ((swapTensor h T).hom ≫ ((swapTensor h T).inv ≫ q.evaluation' ≫
            (unitAt h T).hom) ≫ (unitAt h T).inv)) ≫ ix.inv = (jx.inv ≫ ix.hom) ≫ ix.inv ≫ s := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id,
        leftSnake_coevaluation q (ix.inv ≫ s ≫ ix.hom)]
    exact (((reads_twist h hT F hL hk hs).comp he).eq_iff (hs.comp (he.comp hS))).1 e

include h in
/-- **Serre twists read in the homotopy category**: an endomorphism is a Serre twist exactly when,
for a dual of its object, the coevaluation followed by the endomorphism is left adjoint to the
evaluation. -/
theorem isSerreTwist_iff {a : LabelBicat hC oneLabel}
    {A : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))} {S : a ⟶ a} {s : A ⟶ A} (hS : Reads₁ S s) :
    IsSerreTwist a S ↔
      ∃ (y : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) (p : ExactPairing A y),
        AdjHom (hasCompleteCells hC oneLabel) (p.coevaluation' ≫ s ▷ y : 𝟙_ _ ⟶ A ⊗ y)
          ((β_ A y).hom ≫ p.evaluation' : A ⊗ y ⟶ 𝟙_ _) :=
  ⟨exists_adjHom_of_isSerreTwist h hS, fun ⟨_, p, hp⟩ => isSerreTwist_of_adjHom h hS p hp⟩

end Published2.Links.SerreTwist
