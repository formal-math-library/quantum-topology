/-
The structure of bubble diagrams on `C_A` is unique.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BubbleIso
import Canon.Lemmas.FurtherTheory.Orbifold.Pivotal
import Canon.Lemmas.FurtherTheory.Orbifold.UnitSimple

/-!
# The structure of bubble diagrams is unique

The product, the braiding and the twist of `C_A` are forced by the condition
`SpecialOrbifoldDatum.IsCanonicalStructure`: two universal balanced maps that carry the crossings of
a pair have isomorphic targets, and the caps determine the twist.

## Main results

* `FurtherTheory.Orbifold.exists_iso_of_isTensorOver`: the product of two objects is unique.
* `FurtherTheory.Orbifold.exists_tensor_iso`: it is the product of every structure of bubble
  diagrams.
* `FurtherTheory.Orbifold.braiding_braiding`: where the double bubble is a scalar, so is the double
  braiding.
* `FurtherTheory.Orbifold.twist_unique`: the braiding and the duals determine the twist.
-/

universe w v u

noncomputable section

namespace FurtherTheory.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  SpecialOrbifoldDatum SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ} {X Y Z Z' : D.CrossingObject}

/-- A universal balanced map has a section, and its idempotent is the contraction. -/
theorem exists_section {q : X.X ⊗ Y.X ⟶ Z.X}
    (hq : X.bimodule.IsTensorOver Y.bimodule Z.bimodule q) :
    ∃ s : Z.X ⟶ X.X ⊗ Y.X, s ≫ q = 𝟙 Z.X ∧
      q ≫ s = contraction X.bimodule.actRight Y.bimodule.actLeft := by
  obtain ⟨hu⟩ := hq.isCoequalizer
  have hc := contraction_balanced (l := Y.bimodule.actLeft) X.bimodule.actRight_mul
    Y.bimodule.mul_actLeft
  obtain ⟨s, hs⟩ := Limits.Cofork.IsColimit.desc' hu
    (contraction X.bimodule.actRight Y.bimodule.actLeft) (hc.trans (Category.assoc _ _ _).symm)
  refine ⟨s, Limits.Cofork.IsColimit.hom_ext hu ?_, hs⟩
  change q ≫ s ≫ q = q ≫ 𝟙 _
  have hb := contraction_comp D.comul_mul X.bimodule.actRight_one X.bimodule.actRight_mul
    (hq.condition.trans (Category.assoc _ _ _))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ q) hs).trans (hb.trans (Category.comp_id _).symm))

/-- A linear map onto the image of the contraction is a universal balanced map. -/
theorem isTensorOver_of_section {q : X.X ⊗ Y.X ⟶ Z.X} {s : Z.X ⟶ X.X ⊗ Y.X} (hs : s ≫ q = 𝟙 Z.X)
    (hc : q ≫ s = contraction X.bimodule.actRight Y.bimodule.actLeft)
    (hl : D.A ◁ q ≫ Z.bimodule.actLeft = (α_ D.A X.X Y.X).inv ≫ X.bimodule.actLeft ▷ Y.X ≫ q)
    (hr : q ▷ D.A ≫ Z.bimodule.actRight = (α_ X.X Y.X D.A).hom ≫ X.X ◁ Y.bimodule.actRight ≫ q) :
    X.bimodule.IsTensorOver Y.bimodule Z.bimodule q := by
  have hb := contraction_balanced (l := Y.bimodule.actLeft) X.bimodule.actRight_mul
    Y.bimodule.mul_actLeft
  have hq : q = contraction X.bimodule.actRight Y.bimodule.actLeft ≫ q := by
    rw [← hc, Category.assoc, hs, Category.comp_id]
  have hB : X.bimodule.actRight ▷ Y.X ≫ q =
      ((α_ X.X D.A Y.X).hom ≫ X.X ◁ Y.bimodule.actLeft) ≫ q := by
    rw [hq, reassoc_of% hb, Category.assoc]
  refine ⟨hB, ⟨Limits.Cofork.IsColimit.mk _ (fun t => s ≫ t.π) (fun t => ?_) fun t m hm => ?_⟩,
    hl, hr⟩
  · change q ≫ s ≫ t.π = t.π
    rw [reassoc_of% hc]
    exact contraction_comp D.comul_mul X.bimodule.actRight_one X.bimodule.actRight_mul
      (t.condition.trans (Category.assoc _ _ _))
  · change m = s ≫ t.π
    rw [← hm]
    change m = s ≫ q ≫ m
    rw [reassoc_of% hs]

/-- A balanced map that is linear on both sides and carries the crossings of a pair factors through
the product over `A` by a unique morphism of `C_A`. -/
theorem existsUnique_hom {q : X.X ⊗ Y.X ⟶ Z.X}
    (hq : X.bimodule.IsTensorOver Y.bimodule Z.bimodule q)
    (hτ : ∀ i, q ▷ D.T ≫ Z.tau i = pairTau X Y i ≫ D.T ◁ q) {m : X.X ⊗ Y.X ⟶ Z'.X}
    (hm : contraction X.bimodule.actRight Y.bimodule.actLeft ≫ m = m)
    (hl : D.A ◁ m ≫ Z'.bimodule.actLeft = (α_ D.A X.X Y.X).inv ≫ X.bimodule.actLeft ▷ Y.X ≫ m)
    (hr : m ▷ D.A ≫ Z'.bimodule.actRight = (α_ X.X Y.X D.A).hom ≫ X.X ◁ Y.bimodule.actRight ≫ m)
    (hi : ∀ i, m ▷ D.T ≫ Z'.tau i = pairTau X Y i ≫ D.T ◁ m) :
    ∃! f : Z ⟶ Z', q ≫ f.1 = m := by
  obtain ⟨s, hs, hc⟩ := exists_section hq
  have h : q ≫ s ≫ m = m := by rw [reassoc_of% hc, hm]
  have : IsSplitEpi q := ⟨⟨s, hs⟩⟩
  have hA : Epi (D.A ◁ q) := by
    have : IsSplitEpi (D.A ◁ q) :=
      ⟨⟨D.A ◁ s, by rw [← MonoidalCategory.whiskerLeft_comp, hs]; simp⟩⟩
    infer_instance
  have hW : ∀ W, Epi (q ▷ W) := fun W => by
    have : IsSplitEpi (q ▷ W) := ⟨⟨s ▷ W, by rw [← comp_whiskerRight, hs]; simp⟩⟩
    infer_instance
  refine ⟨⟨s ≫ m, ?_, ?_, fun i => ?_⟩, h, fun g hg =>
    Subtype.ext ((cancel_epi q).1 (hg.trans h.symm))⟩
  · rw [← cancel_epi (D.A ◁ q), ← whiskerLeft_comp_assoc, h, hl, reassoc_of% hq.left_compat, h]
  · have := hW D.A
    rw [← cancel_epi (q ▷ D.A), ← comp_whiskerRight_assoc, h, hr, reassoc_of% hq.right_compat, h]
  · have := hW D.T
    rw [← cancel_epi (q ▷ D.T), ← comp_whiskerRight_assoc, h, hi, reassoc_of% hτ i,
      ← MonoidalCategory.whiskerLeft_comp, h]

/-- **The product of two objects of `C_A` is unique**: two universal balanced maps that carry the
crossings of the pair have isomorphic targets. -/
theorem exists_iso_of_isTensorOver {q : X.X ⊗ Y.X ⟶ Z.X} {q' : X.X ⊗ Y.X ⟶ Z'.X}
    (hq : X.bimodule.IsTensorOver Y.bimodule Z.bimodule q)
    (hq' : X.bimodule.IsTensorOver Y.bimodule Z'.bimodule q')
    (hτ : ∀ i, q ▷ D.T ≫ Z.tau i = pairTau X Y i ≫ D.T ◁ q)
    (hτ' : ∀ i, q' ▷ D.T ≫ Z'.tau i = pairTau X Y i ≫ D.T ◁ q') :
    ∃ e : Z ≅ Z', q ≫ e.hom.1 = q' := by
  have hb := contraction_comp D.comul_mul X.bimodule.actRight_one X.bimodule.actRight_mul
    (hq.condition.trans (Category.assoc _ _ _))
  have hb' := contraction_comp D.comul_mul X.bimodule.actRight_one X.bimodule.actRight_mul
    (hq'.condition.trans (Category.assoc _ _ _))
  obtain ⟨f, hf, -⟩ := existsUnique_hom hq hτ hb' hq'.left_compat hq'.right_compat hτ'
  obtain ⟨g, hg, -⟩ := existsUnique_hom hq' hτ' hb hq.left_compat hq.right_compat hτ
  have h₁ := (existsUnique_hom hq hτ hb hq.left_compat hq.right_compat hτ).unique
    (y₁ := f ≫ g) (y₂ := 𝟙 Z) (by rw [comp_fst, reassoc_of% hf, hg]) (Category.comp_id _)
  have h₂ := (existsUnique_hom hq' hτ' hb' hq'.left_compat hq'.right_compat hτ').unique
    (y₁ := g ≫ f) (y₂ := 𝟙 Z') (by rw [comp_fst, reassoc_of% hg, hf]) (Category.comp_id _)
  exact ⟨⟨f, g, h₁, h₂⟩, hf⟩

/-- **The diagram of the braiding is an isomorphism of the products over `A`.** -/
theorem existsUnique_braiding {q : X.X ⊗ Y.X ⟶ Z.X} {q' : Y.X ⊗ X.X ⟶ Z'.X}
    (hq : X.bimodule.IsTensorOver Y.bimodule Z.bimodule q)
    (hq' : Y.bimodule.IsTensorOver X.bimodule Z'.bimodule q')
    (hτ : ∀ i, q ▷ D.T ≫ Z.tau i = pairTau X Y i ≫ D.T ◁ q)
    (hτ' : ∀ i, q' ▷ D.T ≫ Z'.tau i = pairTau Y X i ≫ D.T ◁ q') :
    ∃! e : Z ≅ Z', q ≫ e.hom.1 = bubbleBraiding X Y ≫ q' := by
  obtain ⟨s, hs, hc⟩ := exists_section hq
  obtain ⟨s', hs', hc'⟩ := exists_section hq'
  have hb := contraction_comp D.comul_mul X.bimodule.actRight_one X.bimodule.actRight_mul
    (hq.condition.trans (Category.assoc _ _ _))
  have hb' := contraction_comp D.comul_mul Y.bimodule.actRight_one Y.bimodule.actRight_mul
    (hq'.condition.trans (Category.assoc _ _ _))
  have hl := bubbleBraiding_left X Y
  have hr := bubbleBraiding_right X Y
  simp only [actFirstLeft, actSecondRight, Category.assoc] at hl hr
  have : IsSplitEpi q := ⟨⟨s, hs⟩⟩
  have : IsSplitEpi q' := ⟨⟨s', hs'⟩⟩
  obtain ⟨f, hf, hf'⟩ := existsUnique_hom hq hτ (m := bubbleBraiding X Y ≫ q')
    (by rw [← Category.assoc, contraction_bubbleBraiding])
    (by rw [whiskerLeft_comp_assoc, hq'.left_compat, reassoc_of% hl])
    (by rw [comp_whiskerRight_assoc, hq'.right_compat, reassoc_of% hr])
    fun i => by rw [comp_whiskerRight_assoc, hτ', reassoc_of% bubbleBraiding_pairTau X Y i,
      MonoidalCategory.whiskerLeft_comp]
  refine ⟨isoMk f (s' ≫ bubbleBraidingInv X Y ≫ q) ?_ ?_, hf,
    fun e he => Iso.ext (hf' e.hom he)⟩
  · rw [← cancel_epi q, reassoc_of% hf, reassoc_of% hc', reassoc_of% bubbleBraiding_contraction X Y,
      reassoc_of% bubbleBraiding_inv X Y, hb, Category.comp_id]
  · rw [← cancel_epi q', Category.assoc, Category.assoc, hf, reassoc_of% hc',
      reassoc_of% bubbleBraidingInv_bubbleBraiding X Y, hb', hb', Category.comp_id]

section Canonical

variable [MonoidalCategory D.CrossingObject] [BraidedCategory D.CrossingObject]
  [RightRigidCategory D.CrossingObject] {θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject}
  {L : (forget D).LaxMonoidal}

/-- In a structure of bubble diagrams the product of two objects is isomorphic to every object with
a universal balanced map that carries the crossings of the pair. -/
theorem exists_tensor_iso (hL : D.IsCanonicalStructure θ' L) {q : X.X ⊗ Y.X ⟶ Z.X}
    (hq : X.bimodule.IsTensorOver Y.bimodule Z.bimodule q)
    (hτ : ∀ i, q ▷ D.T ≫ Z.tau i = pairTau X Y i ≫ D.T ◁ q) :
    ∃ e : X ⊗ Y ≅ Z, L.μ X Y ≫ e.hom.1 = q :=
  exists_iso_of_isTensorOver (hL.isTensorOver X Y) hq (hL.tau_tensor X Y) hτ

/-- Where the double bubble is a multiple of the contraction, the double braiding is that scalar. -/
theorem braiding_braiding (hL : D.IsCanonicalStructure θ' L) {z : k}
    (h : bubbleBraiding X Y ≫ bubbleBraiding Y X =
      z • contraction X.bimodule.actRight Y.bimodule.actLeft) :
    (β_ X Y).hom ≫ (β_ Y X).hom = z • 𝟙 (X ⊗ Y) := by
  obtain ⟨s, hs, hc⟩ := exists_section (hL.isTensorOver X Y)
  let m : X.X ⊗ Y.X ⟶ (X ⊗ Y).X := L.μ X Y
  let m' : Y.X ⊗ X.X ⟶ (Y ⊗ X).X := L.μ Y X
  have e₁ : m ≫ (β_ X Y).hom.1 = bubbleBraiding X Y ≫ m' := hL.braiding X Y
  have e₂ : m' ≫ (β_ Y X).hom.1 = bubbleBraiding Y X ≫ m := hL.braiding Y X
  have hs' : s ≫ m = 𝟙 _ := hs
  have hc' : m ≫ s = contraction X.bimodule.actRight Y.bimodule.actLeft := hc
  refine Subtype.ext ?_
  change (β_ X Y).hom.1 ≫ (β_ Y X).hom.1 = z • 𝟙 (X ⊗ Y).X
  rw [← Category.id_comp ((β_ X Y).hom.1 ≫ (β_ Y X).hom.1), ← hs', Category.assoc,
    reassoc_of% e₁, e₂, reassoc_of% h, ← hc']
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, hs', Category.comp_id]

/-- An endomorphism is determined by its pairing with the dual through the braiding. -/
theorem eq_of_braiding_evaluation {B : Type*} [Category* B] [MonoidalCategory B]
    [BraidedCategory B] [RightRigidCategory B] {X : B} {f g : X ⟶ X}
    (h : f ▷ (Xᘁ : B) ≫ (β_ X (Xᘁ : B)).hom ≫ ε_ X (Xᘁ : B) =
      g ▷ (Xᘁ : B) ≫ (β_ X (Xᘁ : B)).hom ≫ ε_ X (Xᘁ : B)) : f = g := by
  have key : ∀ f : X ⟶ X, f = (λ_ X).inv ≫ η_ X (Xᘁ : B) ▷ X ≫ (α_ X (Xᘁ : B) X).hom ≫
      X ◁ ((Xᘁ : B) ◁ f ≫ ε_ X (Xᘁ : B)) ≫ (ρ_ X).hom := fun f => by
    symm
    calc
      _ = 𝟙 X ⊗≫ (η_ X (Xᘁ : B) ▷ X ≫ (X ⊗ (Xᘁ : B)) ◁ f) ⊗≫ X ◁ ε_ X (Xᘁ : B) ⊗≫ 𝟙 X := by
        monoidal
      _ = 𝟙 X ⊗≫ f ⊗≫ (η_ X (Xᘁ : B) ▷ X ⊗≫ X ◁ ε_ X (Xᘁ : B)) ⊗≫ 𝟙 X := by
        rw [← whisker_exchange]; monoidal
      _ = f := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  rw [braiding_naturality_left_assoc, braiding_naturality_left_assoc, cancel_epi] at h
  rw [key f, key g, h]

/-- The comparison of `A` with the unit can be cancelled. -/
theorem cancel_unitComparison (hL : D.IsCanonicalStructure θ' L) {W : C} {a b : W ⟶ D.A}
    (e : a ≫ D.unitComparison L = b ≫ D.unitComparison L) : a = b := by
  obtain ⟨u, hu⟩ := exists_unitObject_iso hL
  have hm : D.unitComparison L ≫ u.inv.1 = 𝟙 D.A :=
    (congrArg (· ≫ u.inv.1) hu).symm.trans (congrArg Subtype.val u.hom_inv_id)
  have e' := congrArg (· ≫ u.inv.1) e
  simp only [Category.assoc] at e'
  rw [hm] at e'
  exact (Category.comp_id a).symm.trans (e'.trans (Category.comp_id b))

/-- **The twist of a structure of bubble diagrams is determined by its braiding and duals.** -/
theorem twist_unique {θ'' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject}
    (h : D.IsCanonicalStructure θ' L) (h' : D.IsCanonicalStructure θ'' L) : θ' = θ'' := by
  refine Iso.ext (NatTrans.ext (funext fun X => eq_of_braiding_evaluation ?_))
  obtain ⟨d, -, -, h₁, -, h₂, -⟩ := h.duality X
  obtain ⟨d', -, -, h₁', -, h₂', -⟩ := h'.duality X
  have hd : d.hom = d'.hom := capLeft_hom_ext X (cancel_unitComparison h (by
    rw [Category.assoc, Category.assoc]
    exact h₁.symm.trans h₁'))
  obtain ⟨s, hs, -⟩ := exists_section (h.isTensorOver X (Xᘁ : D.CrossingObject))
  have e := h₂.trans ((congrArg (fun z => X.X ◁ z ≫ X.capRight ≫ D.unitComparison L) hd).trans
    h₂'.symm)
  have e' := congrArg (fun z => s ≫ z) e
  refine Subtype.ext ?_
  have hs' : ∀ {W : C} (a : (X ⊗ (Xᘁ : D.CrossingObject)).X ⟶ W),
      s ≫ L.μ X (Xᘁ : D.CrossingObject) ≫ a = a := fun {W} a =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a) hs).trans (Category.id_comp a))
  exact (hs' _).symm.trans (e'.trans (hs' _))

/-- A pairing of an object with itself is the cap after a map into the dual, and then the twist
is the scalar between the braided pairing and the other cap. -/
theorem exists_selfPairing (hL : D.IsCanonicalStructure θ' L) {q : X.X ⊗ X.X ⟶ D.A}
    {p : X ⊗ X ⟶ 𝟙_ D.CrossingObject} (hp : L.μ X X ≫ p.1 = q ≫ D.unitComparison L) :
    ∃ w : X.X ⟶ (X.Xᘁ : C), w ▷ X.X ≫ X.capLeft = q ∧
      (θ'.hom.app X).1 ▷ X.X ≫ bubbleBraiding X X ≫ q = X.X ◁ w ≫ X.capRight := by
  obtain ⟨d, -, -, h₁, -, h₂, -⟩ := hL.duality X
  let m (Y Z : D.CrossingObject) : Y.X ⊗ Z.X ⟶ (Y ⊗ Z).X := L.μ Y Z
  have ml : ∀ {Y Y' : D.CrossingObject} (f : Y ⟶ Y') (Z : D.CrossingObject),
      f.1 ▷ Z.X ≫ m Y' Z = m Y Z ≫ (f ▷ Z).1 := fun f Z => L.μ_natural_left f Z
  have mr : ∀ (Z : D.CrossingObject) {Y Y' : D.CrossingObject} (f : Y ⟶ Y'),
      Z.X ◁ f.1 ≫ m Z Y' = m Z Y ≫ (Z ◁ f).1 := fun Z _ _ f => L.μ_natural_right Z f
  have hβ : m X X ≫ (β_ X X).hom.1 = bubbleBraiding X X ≫ m X X := hL.braiding X X
  replace h₁ : m (Xᘁ : D.CrossingObject) X ≫ (ε_ X (Xᘁ : D.CrossingObject)).1 =
    d.hom ▷ X.X ≫ X.capLeft ≫ D.unitComparison L := h₁
  replace h₂ : m X (Xᘁ : D.CrossingObject) ≫ (evaluationTwisted θ' X).1 =
    X.X ◁ d.hom ≫ X.capRight ≫ D.unitComparison L := h₂
  replace hp : m X X ≫ p.1 = q ≫ D.unitComparison L := hp
  let v : X ⟶ (Xᘁ : D.CrossingObject) :=
    tensorRightHomEquiv X X (Xᘁ : D.CrossingObject) (𝟙_ D.CrossingObject) p ≫ (λ_ _).hom
  have hv : v ▷ X ≫ ε_ X (Xᘁ : D.CrossingObject) = p :=
    (tensorRightHomEquiv X X (Xᘁ : D.CrossingObject) (𝟙_ D.CrossingObject)).injective
      ((tensorRightHomEquiv_whiskerRight_comp_evaluation v).trans (by simp [v]))
  let t : X ⟶ X := θ'.hom.app X
  have ht : evaluationTwisted θ' X = t ▷ (Xᘁ : D.CrossingObject) ≫
    (β_ X (Xᘁ : D.CrossingObject)).hom ≫ ε_ X (Xᘁ : D.CrossingObject) := rfl
  have e : X ◁ v ≫ evaluationTwisted θ' X = t ▷ X ≫ (β_ X X).hom ≫ p := by
    rw [ht, whisker_exchange_assoc, braiding_naturality_right_assoc, hv]
  refine ⟨v.1 ≫ d.hom, cancel_unitComparison hL ?_, cancel_unitComparison hL ?_⟩
  · rw [← hp, ← hv, comp_whiskerRight, Category.assoc, Category.assoc, ← h₁,
      reassoc_of% ml v X]
    rfl
  · have e' := congrArg (fun f => m X X ≫ f.1) e
    simp only [comp_fst] at e'
    rw [← reassoc_of% mr X v, h₂, ← reassoc_of% ml, reassoc_of% hβ, hp] at e'
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    exact e'.symm

end Canonical

end FurtherTheory.Orbifold

end
