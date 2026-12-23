/-
Crossings, cups, caps and rebracketings are admissible.
-/
import Canon.Lemmas.Homfly.SkeinCategory.PartialTrace
import Canon.Lemmas.Homfly.SkeinCategory.SignedObject

/-!
# The admissible elementary morphisms

For an object `X` with a partner `X'`, the associators and unitors of signed products, the
crossings of two copies of `X`, and the cups and caps of `X` and `X'` are admissible: composition
with them keeps the evaluation of a morphism a combination of braids.  The cups need that the curls
of `X` are scalars and the zigzag identities of one pairing, the caps moreover that the closure of
a strand of a combination of braids is one.

* `Homfly.STree.isAdmissible_associator`, `Homfly.STree.isAdmissible_leftUnitor`,
  `Homfly.STree.isAdmissible_rightUnitor`: rebracketings.
* `Homfly.STree.isAdmissible_crossing`: the crossings of two copies of `X`.
* `Homfly.STree.isAdmissible_cupRight`, `Homfly.STree.isAdmissible_cupLeft`,
  `Homfly.STree.isAdmissible_capRight`, `Homfly.STree.isAdmissible_capLeft`: cups and caps.
-/

open CategoryTheory MonoidalCategory BraidRep

universe w v u

namespace Homfly

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Sliding three evaluations: the two ways of bracketing agree. -/
theorem evTensor_assoc {a b d qa qb qd pa pb pd : C} (ea : qa ⊗ a ⟶ pa) (eb : qb ⊗ b ⟶ pb)
    (ed : qd ⊗ d ⟶ pd) :
    ((qd ⊗ qb) ⊗ qa) ◁ (α_ a b d).hom ≫ STree.evTensor ea (STree.evTensor eb ed) =
      (α_ qd qb qa).hom ▷ ((a ⊗ b) ⊗ d) ≫ STree.evTensor (STree.evTensor ea eb) ed ≫
        (α_ pa pb pd).hom := by
  have hb : qd ◁ (pa ◁ eb) ▷ d ≫ qd ◁ (α_ pa pb d).hom ≫ (braidHead qd pa (pb ⊗ d)).hom =
      qd ◁ (α_ pa (qb ⊗ b) d).hom ≫ (braidHead qd pa ((qb ⊗ b) ⊗ d)).hom ≫
        pa ◁ qd ◁ eb ▷ d := by
    rw [braidHead_naturality_right, ← MonoidalCategory.whiskerLeft_comp_assoc,
      associator_naturality_middle, MonoidalCategory.whiskerLeft_comp_assoc]
  have e : (α_ qd qb qa).hom ▷ ((a ⊗ b) ⊗ d) ≫ STree.evTensor (STree.evTensor ea eb) ed ≫
        (α_ pa pb pd).hom =
      (α_ qd qb qa).hom ▷ ((a ⊗ b) ⊗ d) ≫ (α_ qd (qb ⊗ qa) ((a ⊗ b) ⊗ d)).hom ≫
        qd ◁ (α_ (qb ⊗ qa) (a ⊗ b) d).inv ≫
        qd ◁ ((α_ qb qa (a ⊗ b)).hom ≫ qb ◁ ((α_ qa a b).inv ≫ ea ▷ b) ≫
          (braidHead qb pa b).hom) ▷ d ≫
        (qd ◁ (pa ◁ eb) ▷ d ≫ qd ◁ (α_ pa pb d).hom ≫ (braidHead qd pa (pb ⊗ d)).hom) ≫
        pa ◁ (braidHead qd pb d).hom ≫ pa ◁ pb ◁ ed := by
    simp only [STree.evTensor, braidHead_hom, BraidedCategory.braiding_tensor_right_hom]
    monoidal
  rw [e, hb]
  simp only [STree.evTensor, braidHead_hom, BraidedCategory.braiding_tensor_left_hom]
  monoidal

namespace STree

variable {X X' : C} {R : Type w} [CommRing R] [Preadditive C] [Linear R C]
  [MonoidalPreadditive C] [MonoidalLinear R C] {c : X ⊗ X' ⟶ 𝟙_ C}

/-- An isomorphism that turns one evaluation into the other, up to invertible combinations of
braids, is admissible, with its inverse. -/
theorem isAdmissible_iso_of_ev_eq {A B : STree} (l : A.obj X X' ≅ B.obj X X')
    (σ : B.negPart.obj X ≅ A.negPart.obj X) (τ : A.posPart.obj X ≅ B.posPart.obj X)
    (hσ : PTree.IsBraidComb X R B.negPart A.negPart σ.hom ∧
      PTree.IsBraidComb X R A.negPart B.negPart σ.inv)
    (hτ : PTree.IsBraidComb X R A.posPart B.posPart τ.hom ∧
      PTree.IsBraidComb X R B.posPart A.posPart τ.inv)
    (h : B.negPart.obj X ◁ l.hom ≫ B.ev X X' c = σ.hom ▷ A.obj X X' ≫ A.ev X X' c ≫ τ.hom) :
    IsAdmissible X X' c R A B l.hom ∧ IsAdmissible X X' c R B A l.inv := by
  constructor
  · refine isAdmissible_of_ev_eq (σ := σ.hom ≫ (λ_ (A.negPart.obj X)).inv)
      (τ := (λ_ (A.posPart.obj X)).hom ≫ τ.hom) .unit
      (hσ.1.comp (PTree.IsBraidComb.leftUnitor _).2)
      ((PTree.IsBraidComb.leftUnitor _).1.comp hτ.1) ?_
    rw [h]
    simp only [comp_whiskerRight, Category.assoc, id_whiskerLeft]
    monoidal
  · have h' : A.negPart.obj X ◁ l.inv ≫ A.ev X X' c =
        σ.inv ▷ B.obj X X' ≫ B.ev X X' c ≫ τ.inv := by
      rw [← cancel_mono τ.hom, ← cancel_epi (σ.hom ▷ B.obj X X'), Category.assoc,
        ← whisker_exchange_assoc, ← h, ← MonoidalCategory.whiskerLeft_comp_assoc, l.inv_hom_id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
      simp
    refine isAdmissible_of_ev_eq (σ := σ.inv ≫ (λ_ (B.negPart.obj X)).inv)
      (τ := (λ_ (B.posPart.obj X)).hom ≫ τ.inv) .unit
      (hσ.2.comp (PTree.IsBraidComb.leftUnitor _).2)
      ((PTree.IsBraidComb.leftUnitor _).1.comp hτ.2) ?_
    rw [h']
    simp only [comp_whiskerRight, Category.assoc, id_whiskerLeft]
    monoidal

theorem isAdmissible_associator (A B D : STree) :
    IsAdmissible X X' c R (.tensor (.tensor A B) D) (.tensor A (.tensor B D))
        (α_ (A.obj X X') (B.obj X X') (D.obj X X')).hom ∧
      IsAdmissible X X' c R (.tensor A (.tensor B D)) (.tensor (.tensor A B) D)
        (α_ (A.obj X X') (B.obj X X') (D.obj X X')).inv :=
  isAdmissible_iso_of_ev_eq (A := .tensor (.tensor A B) D) (B := .tensor A (.tensor B D))
    (α_ (A.obj X X') (B.obj X X') (D.obj X X'))
    (α_ (D.negPart.obj X) (B.negPart.obj X) (A.negPart.obj X))
    (α_ (A.posPart.obj X) (B.posPart.obj X) (D.posPart.obj X))
    (PTree.IsBraidComb.associator _ _ _) (PTree.IsBraidComb.associator _ _ _)
    (evTensor_assoc (A.ev X X' c) (B.ev X X' c) (D.ev X X' c))

theorem isAdmissible_leftUnitor (A : STree) :
    IsAdmissible X X' c R (.tensor .unit A) A (λ_ (A.obj X X')).hom ∧
      IsAdmissible X X' c R A (.tensor .unit A) (λ_ (A.obj X X')).inv := by
  refine isAdmissible_iso_of_ev_eq (A := .tensor .unit A) (λ_ (A.obj X X'))
    (ρ_ (A.negPart.obj X)).symm (λ_ (A.posPart.obj X))
    ⟨(PTree.IsBraidComb.rightUnitor _).2, (PTree.IsBraidComb.rightUnitor _).1⟩
    (PTree.IsBraidComb.leftUnitor _) ?_
  simp only [ev, evTensor, braidHead_hom, Iso.symm_hom, braiding_tensorUnit_right]
  monoidal

theorem isAdmissible_rightUnitor (A : STree) :
    IsAdmissible X X' c R (.tensor A .unit) A (ρ_ (A.obj X X')).hom ∧
      IsAdmissible X X' c R A (.tensor A .unit) (ρ_ (A.obj X X')).inv := by
  refine isAdmissible_iso_of_ev_eq (A := .tensor A .unit) (ρ_ (A.obj X X'))
    (λ_ (A.negPart.obj X)).symm (ρ_ (A.posPart.obj X))
    ⟨(PTree.IsBraidComb.leftUnitor _).2, (PTree.IsBraidComb.leftUnitor _).1⟩
    (PTree.IsBraidComb.rightUnitor _) ?_
  simp only [ev, evTensor, braidHead_hom, Iso.symm_hom, braiding_tensorUnit_left]
  monoidal

/-- The crossings of two copies of `X` are admissible. -/
theorem isAdmissible_crossing :
    IsAdmissible X X' c R (.tensor .pos .pos) (.tensor .pos .pos) (β_ X X).hom ∧
      IsAdmissible X X' c R (.tensor .pos .pos) (.tensor .pos .pos) (β_ X X).inv := by
  refine isAdmissible_iso_of_ev_eq (A := .tensor .pos .pos) (B := .tensor .pos .pos) (β_ X X)
    (Iso.refl _) (β_ X X) ⟨PTree.IsBraidComb.id _, PTree.IsBraidComb.id _⟩
    (PTree.IsBraidComb.braiding .pt .pt) ?_
  have e : (STree.tensor .pos .pos).ev X X' c =
      (λ_ (𝟙_ C)).hom ▷ (X ⊗ X) ≫ (λ_ (X ⊗ X)).hom := by
    simp only [ev, evTensor, braidHead_hom, braiding_tensorUnit_left]
    monoidal
  rw [e]
  simp only [Iso.refl_hom, id_whiskerRight, Category.id_comp]
  rw [whisker_exchange_assoc, Category.assoc, leftUnitor_naturality]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The evaluation of a negative point to the right of a positive one. -/
theorem ev_pos_neg : (STree.tensor .pos .neg).ev X X' c =
    (ρ_ X).hom ▷ (X ⊗ X') ≫ (α_ X X X').inv ≫ (β_ X X).hom ▷ X' ≫ (α_ X X X').hom ≫ X ◁ c := by
  simp only [ev, evTensor, braidHead_hom]
  monoidal

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The evaluation of a negative point to the left of a positive one. -/
theorem ev_neg_pos : (STree.tensor .neg .pos).ev X X' c =
    (λ_ X).hom ▷ (X' ⊗ X) ≫ ((α_ X X' X).inv ≫ c ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv) ≫
      (β_ (𝟙_ C) X).inv := by
  simp only [ev, evTensor, braidHead_hom, braiding_tensorUnit_left,
    braiding_inv_tensorUnit_left]
  monoidal

variable {cup : 𝟙_ C ⟶ X ⊗ X'} {cup' : 𝟙_ C ⟶ X' ⊗ X} {cap : X' ⊗ X ⟶ 𝟙_ C} {κ : R}

/-- The cup of a positive and then a negative point is admissible, when the curl on the right is
a scalar. -/
theorem isAdmissible_cupRight
    (hR : X ◁ cup ≫ (α_ X X X').inv ≫ (β_ X X).hom ▷ X' ≫ (α_ X X X').hom ≫ X ◁ c =
      κ • 𝟙 (X ⊗ 𝟙_ C)) :
    IsAdmissible X X' c R .unit (.tensor .pos .neg) cup := by
  refine isAdmissible_of_ev_eq (σ := 𝟙 (X ⊗ 𝟙_ C)) (τ := κ • 𝟙 (X ⊗ 𝟙_ C)) .pt
    (PTree.IsBraidComb.id (.tensor .pt .unit))
    ((PTree.IsBraidComb.id (.tensor .pt .unit)).smul κ) ?_
  rw [ev_pos_neg, whisker_exchange_assoc, hR]
  simp only [ev, id_whiskerRight, Category.id_comp, Linear.comp_smul, Category.comp_id]
  congr 1
  monoidal

/-- The cup of a negative and then a positive point is admissible, by a zigzag identity. -/
theorem isAdmissible_cupLeft
    (hz : X ◁ cup' ≫ (α_ X X' X).inv ≫ c ▷ X = (ρ_ X).hom ≫ (λ_ X).inv) :
    IsAdmissible X X' c R .unit (.tensor .neg .pos) cup' := by
  refine isAdmissible_of_ev_eq (σ := (λ_ X).hom ≫ (ρ_ X).inv)
    (τ := (ρ_ X).hom ≫ (λ_ X).inv) .pt
    ((PTree.IsBraidComb.leftUnitor .pt).1.comp (PTree.IsBraidComb.rightUnitor .pt).2)
    ((PTree.IsBraidComb.rightUnitor .pt).1.comp (PTree.IsBraidComb.leftUnitor .pt).2) ?_
  rw [ev_neg_pos, whisker_exchange_assoc]
  simp only [Category.assoc]
  rw [reassoc_of% hz]
  simp only [ev, braiding_inv_tensorUnit_left]
  monoidal

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
/-- Goodness for an empty product. -/
theorem isGood_unit_iff {T U : PTree} (f : T.obj X ⟶ 𝟙_ C ⊗ U.obj X) :
    IsGood X X' c R .unit T U f ↔ PTree.IsBraidComb X R T (.tensor .unit U) f := by
  refine isBraidComb_congr (λ_ (T.obj X)) (Iso.refl _) (PTree.IsBraidComb.leftUnitor _)
    ⟨PTree.IsBraidComb.id _, PTree.IsBraidComb.id _⟩ ?_
  simp only [ev, Iso.refl_hom, Category.comp_id, ← leftUnitor_naturality]
  monoidal

/-- Goodness read through an evaluation conjugated by invertible combinations of braids. -/
theorem isGood_iff_of_ev_eq {A : STree} {T U Q P : PTree} (f : T.obj X ⟶ A.obj X X' ⊗ U.obj X)
    (q : A.negPart.obj X ≅ Q.obj X) (p : P.obj X ≅ A.posPart.obj X)
    (k : Q.obj X ⊗ A.obj X X' ⟶ P.obj X)
    (hq : PTree.IsBraidComb X R A.negPart Q q.hom ∧ PTree.IsBraidComb X R Q A.negPart q.inv)
    (hp : PTree.IsBraidComb X R P A.posPart p.hom ∧ PTree.IsBraidComb X R A.posPart P p.inv)
    (h : A.ev X X' c = q.hom ▷ A.obj X X' ≫ k ≫ p.hom) :
    IsGood X X' c R A T U f ↔ PTree.IsBraidComb X R (.tensor Q T) (.tensor P U)
      (Q.obj X ◁ f ≫ (α_ (Q.obj X) (A.obj X X') (U.obj X)).inv ≫ k ▷ U.obj X) := by
  refine isBraidComb_congr (whiskerRightIso q (T.obj X)) (whiskerRightIso p.symm (U.obj X))
    ⟨hq.1.whiskerRight T, hq.2.whiskerRight T⟩ ⟨hp.2.whiskerRight U, hp.1.whiskerRight U⟩ ?_
  simp only [whiskerRightIso_hom, Iso.symm_hom, h, comp_whiskerRight, Category.assoc]
  rw [← comp_whiskerRight p.hom p.inv, Iso.hom_inv_id, id_whiskerRight, Category.comp_id,
    ← associator_inv_naturality_left_assoc, whisker_exchange_assoc]

variable {x : Rˣ} {z δ : R}

/-- Closing the first strand of the evaluation of a good morphism for a product of two points. -/
theorem isBraidComb_loopTrace_comp
    (hq : (↑x⁻¹ : R) • (β_ X X).hom - (x : R) • (β_ X X).inv = z • 𝟙 (X ⊗ X))
    (hloop : cup' ≫ cap = δ • 𝟙 (𝟙_ C))
    (hcurl : Homfly.loopTrace cup' cap (β_ X X).hom = κ • 𝟙 X)
    {A : STree} {T U : PTree} (f : T.obj X ⟶ A.obj X X' ⊗ U.obj X)
    (k : X ⊗ A.obj X X' ⟶ X ⊗ 𝟙_ C)
    (h : PTree.IsBraidComb X R (.tensor .pt T) (.tensor (.tensor .pt .unit) U)
      (X ◁ f ≫ (α_ X (A.obj X X') (U.obj X)).inv ≫ k ▷ U.obj X)) :
    PTree.IsBraidComb X R T (.tensor .unit U)
      (f ≫ Homfly.loopTrace cup' cap k ▷ U.obj X) := by
  have h' := PTree.IsBraidComb.loopTrace cup' cap hq hloop hcurl
    (h.comp (PTree.IsBraidComb.associator .pt .unit U).1)
  simp only [Category.assoc] at h'
  have e := loopTrace_naturality cup' cap f
    ((α_ X (A.obj X X') (U.obj X)).inv ≫ k ▷ U.obj X ≫ (α_ X (𝟙_ C) (U.obj X)).hom) (𝟙 _)
  simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id, loopTrace_whiskerRight] at e
  rwa [e] at h'

/-- The cap of a positive and then a negative point is admissible. -/
theorem isAdmissible_capRight (hκ : IsUnit κ)
    (hq : (↑x⁻¹ : R) • (β_ X X).hom - (x : R) • (β_ X X).inv = z • 𝟙 (X ⊗ X))
    (hloop : cup' ≫ cap = δ • 𝟙 (𝟙_ C))
    (hcurl : Homfly.loopTrace cup' cap (β_ X X).hom = κ • 𝟙 X) :
    IsAdmissible X X' c R (.tensor .pos .neg) .unit c := by
  intro T U f hf
  rw [isGood_unit_iff]
  rw [isGood_iff_of_ev_eq f (Q := .pt) (P := .tensor .pt .unit) (ρ_ X) (Iso.refl _)
    ((α_ X X X').inv ≫ (β_ X X).hom ▷ X' ≫ (α_ X X X').hom ≫ X ◁ c)
    (PTree.IsBraidComb.rightUnitor .pt) ⟨PTree.IsBraidComb.id _, PTree.IsBraidComb.id _⟩
    (by rw [ev_pos_neg]; simp)] at hf
  have h := isBraidComb_loopTrace_comp hq hloop hcurl f _ hf
  have e : Homfly.loopTrace cup' cap
      ((α_ X X X').inv ≫ (β_ X X).hom ▷ X' ≫ (α_ X X X').hom ≫ X ◁ c) = κ • c := by
    have h1 := loopTrace_naturality cup' cap (𝟙 (X ⊗ X'))
      ((α_ X X X').inv ≫ (β_ X X).hom ▷ X' ≫ (α_ X X X').hom) c
    simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.assoc,
      loopTrace_whiskerRight, hcurl] at h1
    rw [h1]
    simp
  rw [e, MonoidalLinear.smul_whiskerRight, Linear.comp_smul] at h
  obtain ⟨u, rfl⟩ := hκ
  have := h.smul (↑u⁻¹ : R)
  rwa [smul_smul, Units.inv_mul, one_smul] at this

/-- The cap of a negative and then a positive point is admissible. -/
theorem isAdmissible_capLeft
    (hq : (↑x⁻¹ : R) • (β_ X X).hom - (x : R) • (β_ X X).inv = z • 𝟙 (X ⊗ X))
    (hloop : cup' ≫ cap = δ • 𝟙 (𝟙_ C))
    (hcurl : Homfly.loopTrace cup' cap (β_ X X).hom = κ • 𝟙 X)
    (hz : cup' ▷ X' ≫ (α_ X' X X').hom ≫ X' ◁ c = (λ_ X').hom ≫ (ρ_ X').inv) :
    IsAdmissible X X' c R (.tensor .neg .pos) .unit cap := by
  intro T U f hf
  rw [isGood_unit_iff]
  rw [isGood_iff_of_ev_eq f (Q := .pt) (P := .tensor .pt .unit) (λ_ X) (β_ (𝟙_ C) X).symm
    ((α_ X X' X).inv ≫ c ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv)
    (PTree.IsBraidComb.leftUnitor .pt)
    ⟨(PTree.IsBraidComb.braiding .unit .pt).2, (PTree.IsBraidComb.braiding .unit .pt).1⟩
    (by rw [ev_neg_pos]; simp)] at hf
  have h := isBraidComb_loopTrace_comp hq hloop hcurl f _ hf
  have e : Homfly.loopTrace cup' cap ((α_ X X' X).inv ≫ c ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv) =
      cap := by
    have e1 : Homfly.loopTrace cup' cap
        ((α_ X X' X).inv ≫ c ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv) =
        ((λ_ X').inv ≫ (cup' ▷ X' ≫ (α_ X' X X').hom ≫ X' ◁ c) ≫ (ρ_ X').hom) ▷ X ≫ cap := by
      simp only [Homfly.loopTrace]
      monoidal
    rw [e1, hz]
    simp
  rwa [e] at h

end STree

end Homfly
