/-
Signed bracketed products and morphisms that preserve combinations of braids.
-/
import Canon.Lemmas.Homfly.SkeinCategory.BraidSpan

/-!
# Signed products and admissible morphisms

Let `X` and `X'` be objects of a linear braided category and `ev : X ⊗ X' ⟶ 𝟙` a morphism.  A
signed tree `A` is a bracketed product of copies of `X` and `X'`; the evaluations of its negative
leaves, braided past the positive ones, give a morphism `Q ⊗ A ⟶ P` from the power `Q` with one
factor for each negative leaf to the power `P` with one factor for each positive leaf.  A
morphism `f : T ⟶ A ⊗ U` between a power and a signed product next to a power is *good* when the
morphism `Q ⊗ T ⟶ P ⊗ U` it induces is a combination of braids, and a morphism `A ⟶ B` is
*admissible* when composition with it keeps morphisms good.  Admissible morphisms are closed
under composition, linear combinations and tensoring with a signed product on either side.

* `Homfly.STree`, `Homfly.STree.ev`: signed trees and their evaluation.
* `Homfly.STree.IsGood`, `Homfly.STree.IsAdmissible`: good and admissible morphisms.
* `Homfly.STree.IsAdmissible.whiskerRight`, `Homfly.STree.IsAdmissible.whiskerLeft`: the closure
  under tensoring.
* `Homfly.STree.isAdmissible_of_ev_eq`: a criterion.
-/

open CategoryTheory MonoidalCategory BraidRep

universe w v u

namespace Homfly

/-- A bracketed product of copies of an object and of its partner. -/
inductive STree : Type
  | unit : STree
  | pos : STree
  | neg : STree
  | tensor (A B : STree) : STree

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace STree

/-- The value of a signed tree. -/
@[reducible] def obj (X X' : C) : STree → C
  | unit => 𝟙_ C
  | pos => X
  | neg => X'
  | tensor A B => A.obj X X' ⊗ B.obj X X'

/-- The bracketed power with one factor for each negative leaf, in the reverse order. -/
@[reducible] def negPart : STree → PTree
  | unit => .unit
  | pos => .unit
  | neg => .pt
  | tensor A B => .tensor B.negPart A.negPart

/-- The bracketed power with one factor for each positive leaf. -/
@[reducible] def posPart : STree → PTree
  | unit => .unit
  | pos => .pt
  | neg => .unit
  | tensor A B => .tensor A.posPart B.posPart

variable [BraidedCategory C]

/-- The evaluation of two products from those of the factors: the first one, then the crossing
over its result, then the second one. -/
def evTensor {a b qa qb pa pb : C} (ea : qa ⊗ a ⟶ pa) (eb : qb ⊗ b ⟶ pb) :
    (qb ⊗ qa) ⊗ (a ⊗ b) ⟶ pa ⊗ pb :=
  (α_ qb qa (a ⊗ b)).hom ≫ qb ◁ ((α_ qa a b).inv ≫ ea ▷ b) ≫ (braidHead qb pa b).hom ≫ pa ◁ eb

variable (X X' : C) (c : X ⊗ X' ⟶ 𝟙_ C)

/-- The evaluation of the negative leaves of a signed product. -/
def ev : ∀ A : STree, A.negPart.obj X ⊗ A.obj X X' ⟶ A.posPart.obj X
  | unit => (λ_ (𝟙_ C)).hom
  | pos => (λ_ X).hom
  | neg => c
  | tensor A B => evTensor A.ev B.ev

variable (R : Type w) [CommRing R] [Preadditive C] [Linear R C]

/-- A morphism from a power to a signed product next to a power whose evaluation is a combination
of braids. -/
def IsGood (A : STree) (T U : PTree) (f : T.obj X ⟶ A.obj X X' ⊗ U.obj X) : Prop :=
  PTree.IsBraidComb X R (.tensor A.negPart T) (.tensor A.posPart U)
    (A.negPart.obj X ◁ f ≫ (α_ (A.negPart.obj X) (A.obj X X') (U.obj X)).inv ≫
      A.ev X X' c ▷ U.obj X)

/-- A morphism of signed products composition with which keeps morphisms good. -/
def IsAdmissible (A B : STree) (l : A.obj X X' ⟶ B.obj X X') : Prop :=
  ∀ (T U : PTree) (f : T.obj X ⟶ A.obj X X' ⊗ U.obj X),
    IsGood X X' c R A T U f → IsGood X X' c R B T U (f ≫ l ▷ U.obj X)

variable {X X' c R}

theorem isAdmissible_id (A : STree) : IsAdmissible X X' c R A A (𝟙 _) := by
  intro T U f hf
  simpa using hf

theorem IsAdmissible.comp {A B D : STree} {l : A.obj X X' ⟶ B.obj X X'}
    {m : B.obj X X' ⟶ D.obj X X'} (hl : IsAdmissible X X' c R A B l)
    (hm : IsAdmissible X X' c R B D m) : IsAdmissible X X' c R A D (l ≫ m) := by
  intro T U f hf
  simpa using hm T U _ (hl T U f hf)

variable [MonoidalPreadditive C]

theorem IsAdmissible.add {A B : STree} {l m : A.obj X X' ⟶ B.obj X X'}
    (hl : IsAdmissible X X' c R A B l) (hm : IsAdmissible X X' c R A B m) :
    IsAdmissible X X' c R A B (l + m) := by
  intro T U f hf
  simpa [IsGood] using PTree.IsBraidComb.add (hl T U f hf) (hm T U f hf)

variable [MonoidalLinear R C]

theorem IsAdmissible.smul {A B : STree} {l : A.obj X X' ⟶ B.obj X X'} (r : R)
    (hl : IsAdmissible X X' c R A B l) : IsAdmissible X X' c R A B (r • l) := by
  intro T U f hf
  simpa [IsGood] using PTree.IsBraidComb.smul r (hl T U f hf)

omit [MonoidalPreadditive C] [MonoidalLinear R C] [Preadditive C] in
/-- Sliding an evaluation along the evaluation of a product, on the right. -/
theorem evTensor_right {a b u qa qb pa pb : C} (ea : qa ⊗ a ⟶ pa) (eb : qb ⊗ b ⟶ pb) :
    (α_ (qb ⊗ qa) (a ⊗ b) u).inv ≫ evTensor ea eb ▷ u ≫ (α_ pa pb u).hom =
      (α_ qb qa ((a ⊗ b) ⊗ u)).hom ≫ (braidHead qb qa ((a ⊗ b) ⊗ u)).hom ≫
        qa ◁ (qb ◁ (α_ a b u).hom ≫ (braidHead qb a (b ⊗ u)).hom ≫
          a ◁ ((α_ qb b u).inv ≫ eb ▷ u)) ≫
        (α_ qa a (pb ⊗ u)).inv ≫ ea ▷ (pb ⊗ u) := by
  have hb : qb ◁ ea ▷ b ≫ (braidHead qb pa b).hom =
      (braidHead qb (qa ⊗ a) b).hom ≫ ea ▷ (qb ⊗ b) := by
    simp only [braidHead_hom, Category.assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      BraidedCategory.braiding_naturality_right, comp_whiskerRight_assoc,
      associator_naturality_left]
  simp only [evTensor, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% hb, ← whisker_exchange, braidHead_hom, braidHead_hom, braidHead_hom,
    BraidedCategory.braiding_tensor_right_hom]
  monoidal

omit [MonoidalPreadditive C] [MonoidalLinear R C] [Preadditive C] in
/-- Sliding an evaluation along the evaluation of a product, on the left. -/
theorem evTensor_left {a b u qa qb pa pb : C} (ea : qa ⊗ a ⟶ pa) (eb : qb ⊗ b ⟶ pb) :
    (α_ (qb ⊗ qa) (a ⊗ b) u).inv ≫ evTensor ea eb ▷ u =
      (α_ qb qa ((a ⊗ b) ⊗ u)).hom ≫
        qb ◁ (qa ◁ (α_ a b u).hom ≫ (α_ qa a (b ⊗ u)).inv ≫ ea ▷ (b ⊗ u) ≫
          (α_ pa b u).inv ≫ (β_ b pa).inv ▷ u ≫ (α_ b pa u).hom) ≫
        (α_ qb b (pa ⊗ u)).inv ≫ eb ▷ (pa ⊗ u) ≫ (α_ pb pa u).inv ≫ (β_ pb pa).hom ▷ u := by
  have hb : (eb ▷ pa) ≫ (β_ pb pa).hom = (α_ qb b pa).hom ≫ qb ◁ (β_ b pa).hom ≫
      (α_ qb pa b).inv ≫ (β_ qb pa).hom ▷ b ≫ (α_ pa qb b).hom ≫ pa ◁ eb := by
    rw [BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
    simp only [Category.assoc]
  have hb' : eb ▷ (pa ⊗ u) ≫ (α_ pb pa u).inv ≫ (β_ pb pa).hom ▷ u =
      (α_ (qb ⊗ b) pa u).inv ≫ ((α_ qb b pa).hom ≫ qb ◁ (β_ b pa).hom ≫
      (α_ qb pa b).inv ≫ (β_ qb pa).hom ▷ b ≫ (α_ pa qb b).hom ≫ pa ◁ eb) ▷ u := by
    rw [← hb, comp_whiskerRight, associator_inv_naturality_left_assoc]
  rw [hb']
  simp only [evTensor, braidHead_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    comp_whiskerRight]
  have e : qb ◁ (β_ b pa).inv ▷ u ≫ (α_ qb (b ⊗ pa) u).inv ≫ (qb ◁ (β_ b pa).hom) ▷ u =
      (α_ qb (pa ⊗ b) u).inv := by
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight,
      ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      id_whiskerRight, Category.comp_id]
  calc _ = (α_ qb qa ((a ⊗ b) ⊗ u)).hom ≫ qb ◁ qa ◁ (α_ a b u).hom ≫
        qb ◁ (α_ qa a (b ⊗ u)).inv ≫ qb ◁ ea ▷ (b ⊗ u) ≫ qb ◁ (α_ pa b u).inv ≫
        (α_ qb (pa ⊗ b) u).inv ≫ (α_ qb pa b).inv ▷ u ≫ ((β_ qb pa).hom ▷ b) ▷ u ≫
        (α_ pa qb b).hom ▷ u ≫ (pa ◁ eb) ▷ u := by monoidal
    _ = _ := by rw [← reassoc_of% e]; monoidal

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
/-- Crossing the first two factors is a combination of braids. -/
theorem isBraidComb_braidHead [MonoidalPreadditive C] [MonoidalLinear R C] (S T U : PTree) :
    PTree.IsBraidComb X R (.tensor S (.tensor T U)) (.tensor T (.tensor S U))
        (braidHead (S.obj X) (T.obj X) (U.obj X)).hom ∧
      PTree.IsBraidComb X R (.tensor T (.tensor S U)) (.tensor S (.tensor T U))
        (braidHead (S.obj X) (T.obj X) (U.obj X)).inv := by
  constructor
  · rw [braidHead_hom]
    exact (PTree.IsBraidComb.associator S T U).2.comp
      (((PTree.IsBraidComb.braiding S T).1.whiskerRight U).comp
        (PTree.IsBraidComb.associator T S U).1)
  · rw [braidHead_inv]
    exact (PTree.IsBraidComb.associator T S U).2.comp
      (((PTree.IsBraidComb.braiding S T).2.whiskerRight U).comp
        (PTree.IsBraidComb.associator S T U).1)

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
/-- Combinations of braids are detected after composition with invertible ones. -/
theorem isBraidComb_congr {S S' T T' : PTree} {g : S.obj X ⟶ T.obj X} {g' : S'.obj X ⟶ T'.obj X}
    (σ : S.obj X ≅ S'.obj X) (τ : T.obj X ≅ T'.obj X)
    (hσ : PTree.IsBraidComb X R S S' σ.hom ∧ PTree.IsBraidComb X R S' S σ.inv)
    (hτ : PTree.IsBraidComb X R T T' τ.hom ∧ PTree.IsBraidComb X R T' T τ.inv)
    (h : g ≫ τ.hom = σ.hom ≫ g') :
    PTree.IsBraidComb X R S T g ↔ PTree.IsBraidComb X R S' T' g' := by
  constructor <;> intro hg
  · have e : g' = σ.inv ≫ g ≫ τ.hom := by rw [h, Iso.inv_hom_id_assoc]
    rw [e]
    exact hσ.2.comp (hg.comp hτ.1)
  · have e : g = σ.hom ≫ g' ≫ τ.inv := by rw [← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]
    rw [e]
    exact hσ.1.comp (hg.comp hτ.2)

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
/-- Goodness for a product, read on its first factor. -/
theorem isGood_tensor_iff_fst [MonoidalPreadditive C] [MonoidalLinear R C] {A B : STree}
    {T U : PTree} (f : T.obj X ⟶ (A.obj X X' ⊗ B.obj X X') ⊗ U.obj X) :
    IsGood X X' c R (.tensor A B) T U f ↔
      IsGood X X' c R A (.tensor B.negPart T) (.tensor B.posPart U)
        (B.negPart.obj X ◁ f ≫ B.negPart.obj X ◁ (α_ (A.obj X X') (B.obj X X') (U.obj X)).hom ≫
          (braidHead (B.negPart.obj X) (A.obj X X') (B.obj X X' ⊗ U.obj X)).hom ≫
            A.obj X X' ◁ ((α_ (B.negPart.obj X) (B.obj X X') (U.obj X)).inv ≫
              B.ev X X' c ▷ U.obj X)) := by
  refine isBraidComb_congr
    (α_ (B.negPart.obj X) (A.negPart.obj X) (T.obj X) ≪≫
      braidHead (B.negPart.obj X) (A.negPart.obj X) (T.obj X))
    (α_ (A.posPart.obj X) (B.posPart.obj X) (U.obj X))
    ⟨(PTree.IsBraidComb.associator _ _ _).1.comp (isBraidComb_braidHead _ _ _).1,
      (isBraidComb_braidHead _ _ _).2.comp (PTree.IsBraidComb.associator _ _ _).2⟩
    (PTree.IsBraidComb.associator _ _ _) ?_
  simp only [Category.assoc, Iso.trans_hom, ev]
  rw [evTensor_right]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_naturality_right_assoc]
  simp only [braidHead_naturality_right_assoc]

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
/-- Goodness for a product, read on its second factor. -/
theorem isGood_tensor_iff_snd [MonoidalPreadditive C] [MonoidalLinear R C] {A B : STree}
    {T U : PTree} (f : T.obj X ⟶ (A.obj X X' ⊗ B.obj X X') ⊗ U.obj X) :
    IsGood X X' c R (.tensor A B) T U f ↔
      IsGood X X' c R B (.tensor A.negPart T) (.tensor A.posPart U)
        (A.negPart.obj X ◁ f ≫ A.negPart.obj X ◁ (α_ (A.obj X X') (B.obj X X') (U.obj X)).hom ≫
          (α_ (A.negPart.obj X) (A.obj X X') (B.obj X X' ⊗ U.obj X)).inv ≫
            A.ev X X' c ▷ (B.obj X X' ⊗ U.obj X) ≫
              (α_ (A.posPart.obj X) (B.obj X X') (U.obj X)).inv ≫
                (β_ (B.obj X X') (A.posPart.obj X)).inv ▷ U.obj X ≫
                  (α_ (B.obj X X') (A.posPart.obj X) (U.obj X)).hom) := by
  refine isBraidComb_congr (α_ (B.negPart.obj X) (A.negPart.obj X) (T.obj X))
    (whiskerRightIso (β_ (B.posPart.obj X) (A.posPart.obj X)).symm (U.obj X) ≪≫
      α_ (B.posPart.obj X) (A.posPart.obj X) (U.obj X))
    (PTree.IsBraidComb.associator _ _ _)
    ⟨((PTree.IsBraidComb.braiding _ _).2.whiskerRight _).comp
        (PTree.IsBraidComb.associator _ _ _).1,
      (PTree.IsBraidComb.associator _ _ _).2.comp
        ((PTree.IsBraidComb.braiding _ _).1.whiskerRight _)⟩ ?_
  simp only [Category.assoc, ev, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom]
  rw [reassoc_of% evTensor_left]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_naturality_right_assoc,
    ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
    Iso.inv_hom_id, Category.comp_id]

/-- **Admissible morphisms may be tensored on the right.** -/
theorem IsAdmissible.whiskerRight {A B : STree} {l : A.obj X X' ⟶ B.obj X X'}
    (hl : IsAdmissible X X' c R A B l) (D : STree) :
    IsAdmissible X X' c R (.tensor A D) (.tensor B D) (l ▷ D.obj X X') := by
  intro T U f hf
  rw [isGood_tensor_iff_fst] at hf ⊢
  have h := hl _ _ _ hf
  convert h using 1
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, braidHead_hom]
  have e : D.negPart.obj X ◁ l ▷ (D.obj X X' ⊗ U.obj X) ≫
      (α_ (D.negPart.obj X) (B.obj X X') (D.obj X X' ⊗ U.obj X)).inv ≫
        (β_ (D.negPart.obj X) (B.obj X X')).hom ▷ (D.obj X X' ⊗ U.obj X) ≫
          (α_ (B.obj X X') (D.negPart.obj X) (D.obj X X' ⊗ U.obj X)).hom =
      (α_ (D.negPart.obj X) (A.obj X X') (D.obj X X' ⊗ U.obj X)).inv ≫
        (β_ (D.negPart.obj X) (A.obj X X')).hom ▷ (D.obj X X' ⊗ U.obj X) ≫
          (α_ (A.obj X X') (D.negPart.obj X) (D.obj X X' ⊗ U.obj X)).hom ≫
            l ▷ (D.negPart.obj X ⊗ (D.obj X X' ⊗ U.obj X)) := by
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      BraidedCategory.braiding_naturality_right, comp_whiskerRight_assoc,
      associator_naturality_left]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc (f := (l ▷ D.obj X X') ▷ U.obj X),
    associator_naturality_left, MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% e]
  rw [whisker_exchange, whisker_exchange_assoc]

/-- **Admissible morphisms may be tensored on the left.** -/
theorem IsAdmissible.whiskerLeft {A B : STree} {l : A.obj X X' ⟶ B.obj X X'}
    (hl : IsAdmissible X X' c R A B l) (D : STree) :
    IsAdmissible X X' c R (.tensor D A) (.tensor D B) (D.obj X X' ◁ l) := by
  intro T U f hf
  rw [isGood_tensor_iff_snd] at hf ⊢
  have h := hl _ _ _ hf
  convert h using 1
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc (f := (D.obj X X' ◁ l) ▷ U.obj X),
    associator_naturality_middle, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_inv_naturality_right, comp_whiskerRight_assoc,
    associator_naturality_left]

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
/-- A morphism that turns one evaluation into the other, up to combinations of braids and
strands on the left, is admissible. -/
theorem isAdmissible_of_ev_eq [MonoidalPreadditive C] [MonoidalLinear R C] {A B : STree}
    {l : A.obj X X' ⟶ B.obj X X'} (W : PTree)
    {σ : B.negPart.obj X ⟶ W.obj X ⊗ A.negPart.obj X}
    {τ : W.obj X ⊗ A.posPart.obj X ⟶ B.posPart.obj X}
    (hσ : PTree.IsBraidComb X R B.negPart (.tensor W A.negPart) σ)
    (hτ : PTree.IsBraidComb X R (.tensor W A.posPart) B.posPart τ)
    (h : B.negPart.obj X ◁ l ≫ B.ev X X' c =
      σ ▷ A.obj X X' ≫ (α_ (W.obj X) (A.negPart.obj X) (A.obj X X')).hom ≫
        W.obj X ◁ A.ev X X' c ≫ τ) :
    IsAdmissible X X' c R A B l := by
  intro T U f hf
  have key : B.negPart.obj X ◁ (f ≫ l ▷ U.obj X) ≫
      (α_ (B.negPart.obj X) (B.obj X X') (U.obj X)).inv ≫ B.ev X X' c ▷ U.obj X =
      σ ▷ T.obj X ≫ (α_ (W.obj X) (A.negPart.obj X) (T.obj X)).hom ≫
        W.obj X ◁ (A.negPart.obj X ◁ f ≫
          (α_ (A.negPart.obj X) (A.obj X X') (U.obj X)).inv ≫ A.ev X X' c ▷ U.obj X) ≫
        (α_ (W.obj X) (A.posPart.obj X) (U.obj X)).inv ≫ τ ▷ U.obj X := by
    have h' := congrArg (fun g => g ▷ U.obj X) h
    simp only [comp_whiskerRight] at h'
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_middle_assoc, h']
    rw [← associator_inv_naturality_left_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [whisker_exchange_assoc]
    monoidal
  unfold IsGood
  rw [key]
  exact (hσ.whiskerRight T).comp ((PTree.IsBraidComb.associator _ _ _).1.comp
    ((hf.whiskerLeft W).comp ((PTree.IsBraidComb.associator _ _ _).2.comp
      (hτ.whiskerRight U))))

end STree

end Homfly
