/-
Bimodule categories read in a bicategory in which composites become composition up to isomorphism.
-/
import Canon.Lemmas.TensorCat.InducedFunctorComp
import Canon.TensorCat.TC.Adjunction
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Readings of bimodule categories in a bicategory

A reading sends finite tensor categories to the objects of a bicategory, bimodule categories to
its 1-morphisms and bimodule functors to its 2-morphisms, isomorphic functors to equal ones, and
takes composites of bimodule categories and induced functors to composition and whiskering. Its
associator then gives, for four composites, a bimodule functor between the two triple composites,
natural in the three factors, and the zigzags of a unit and a counit read from bimodule functors
are, up to invertible 2-morphisms, read from the composite of the two induced functors and that
functor.

The bicategory of finite tensor categories at hand is a space with a presentation, where the
associator is not asked to be that of the relative Deligne tensor product; nothing here asks it.

## Main definitions and results

* `FusionFieldTheory.Dualizable.TCReading`: readings.
* `FusionFieldTheory.Dualizable.TCReading.assocIso`: the associator between triple composites,
  with `two_assocIso_naturality`.
* `FusionFieldTheory.Dualizable.TCReading.isIso_leftZigzag`,
  `FusionFieldTheory.Dualizable.TCReading.isIso_rightZigzag`: the zigzags.
-/

namespace FusionFieldTheory.Dualizable

open CategoryTheory Bicategory TensorCat TensorCat.FinBimodCat

universe w w₁ v₁ u₁

/-- A reading of finite tensor categories over `k`, their bimodule categories and the bimodule
functors between these in a bicategory. -/
structure TCReading (k : Type w) [Field k] (B : Type u₁) [Bicategory.{w₁, v₁} B] where
  /-- The object of a finite tensor category. -/
  pt : FinTensorCat.{w, w, w + 1} k → B
  /-- The 1-morphism of a bimodule category. -/
  one {C D : FinTensorCat.{w, w, w + 1} k} : FinBimodCat k C D → (pt C ⟶ pt D)
  /-- The 2-morphism of a bimodule functor. -/
  two {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} : (M ⟶ N) → (one M ⟶ one N)
  /-- The identity functor gives the identity. -/
  two_id {C D : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k C D) : two (𝟙 M) = 𝟙 (one M)
  /-- Composition of functors gives composition. -/
  two_comp {C D : FinTensorCat.{w, w, w + 1} k} {M N Q : FinBimodCat k C D} (f : M ⟶ N)
    (g : N ⟶ Q) : two (f ≫ g) = two f ≫ two g
  /-- Two functors give one 2-morphism exactly when they are isomorphic. -/
  two_eq_iff {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f g : M ⟶ N} :
    two f = two g ↔ Nonempty (f ≅ g)
  /-- Every 2-morphism is that of a functor. -/
  exists_two {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D}
    (φ : one M ⟶ one N) : ∃ f, two f = φ
  /-- The identity bimodule category gives the identity. -/
  unit (C : FinTensorCat.{w, w, w + 1} k) : one (regular C) ≅ 𝟙 (pt C)
  /-- Composites give composites. -/
  comp {C D E : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k C D} {N : FinBimodCat k D E}
    {P : FinBimodCat k C E} : Composite M N P → (one M ≫ one N ≅ one P)
  /-- Induced functors give whiskerings, naturally in the composites. -/
  comp_natural {C D E : FinTensorCat.{w, w, w + 1} k} {M M' : FinBimodCat k C D}
    {N N' : FinBimodCat k D E} {P P' : FinBimodCat k C E} {c : Composite M N P}
    {c' : Composite M' N' P'} {F : M ⟶ M'} {G : N ⟶ N'} {H : P ⟶ P'}
    (h : c.IsInduced c' F G H) :
    (two F ▷ one N ≫ one M' ◁ two G) ≫ (comp c').hom = (comp c).hom ≫ two H

namespace TCReading

variable {k : Type w} [Field k] {B : Type u₁} [Bicategory.{w₁, v₁} B] (R : TCReading k B)
  {A C D E : FinTensorCat.{w, w, w + 1} k}

/-- A 2-morphism read from a functor is invertible exactly when the functor has an inverse up to
isomorphism. -/
theorem isIso_two_iff {M N : FinBimodCat k C D} (f : M ⟶ N) :
    IsIso (R.two f) ↔ ∃ g : N ⟶ M, Nonempty (f ≫ g ≅ 𝟙 M) ∧ Nonempty (g ≫ f ≅ 𝟙 N) := by
  refine ⟨fun _ => ?_, fun ⟨g, hg, hg'⟩ => ⟨R.two g, ?_, ?_⟩⟩
  · obtain ⟨g, hg⟩ := R.exists_two (inv (R.two f))
    refine ⟨g, R.two_eq_iff.1 ?_, R.two_eq_iff.1 ?_⟩ <;> simp [R.two_comp, R.two_id, hg]
  · rw [← R.two_comp, R.two_eq_iff.2 hg, R.two_id]
  · rw [← R.two_comp, R.two_eq_iff.2 hg', R.two_id]

section Assoc

variable {M M' : FinBimodCat k A C} {N N' : FinBimodCat k C D} {K K' : FinBimodCat k D E}
  {P P' : FinBimodCat k A D} {Q Q' : FinBimodCat k C E} {X X' Y Y' : FinBimodCat k A E}

/-- The associator of the bicategory between the two triple composites. -/
def assocIso (cP : Composite M N P) (cX : Composite P K X) (cQ : Composite N K Q)
    (cY : Composite M Q Y) : R.one X ≅ R.one Y :=
  (R.comp cX).symm ≪≫ whiskerRightIso (R.comp cP).symm (R.one K) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (R.one M) (R.comp cQ) ≪≫ R.comp cY

variable {cP : Composite M N P} {cX : Composite P K X} {cQ : Composite N K Q}
  {cY : Composite M Q Y} {cP' : Composite M' N' P'} {cX' : Composite P' K' X'}
  {cQ' : Composite N' K' Q'} {cY' : Composite M' Q' Y'} {f : M ⟶ M'} {g : N ⟶ N'} {h : K ⟶ K'}
  {hP : P ⟶ P'} {hQ : Q ⟶ Q'} {hX : X ⟶ X'} {hY : Y ⟶ Y'}

/-- The associator between triple composites is natural in the three factors. -/
theorem two_assocIso_naturality (eP : cP.IsInduced cP' f g hP) (eX : cX.IsInduced cX' hP h hX)
    (eQ : cQ.IsInduced cQ' g h hQ) (eY : cY.IsInduced cY' f hQ hY) :
    R.two hX ≫ (R.assocIso cP' cX' cQ' cY').hom = (R.assocIso cP cX cQ cY).hom ≫ R.two hY := by
  have nP : R.two hP = (R.comp cP).inv ≫ (R.two f ▷ R.one N ≫ R.one M' ◁ R.two g) ≫
      (R.comp cP').hom := by rw [R.comp_natural eP, Iso.inv_hom_id_assoc]
  have nQ : R.two hQ = (R.comp cQ).inv ≫ (R.two g ▷ R.one K ≫ R.one N' ◁ R.two h) ≫
      (R.comp cQ').hom := by rw [R.comp_natural eQ, Iso.inv_hom_id_assoc]
  have nX : R.two hX = (R.comp cX).inv ≫ (R.two hP ▷ R.one K ≫ R.one P' ◁ R.two h) ≫
      (R.comp cX').hom := by rw [R.comp_natural eX, Iso.inv_hom_id_assoc]
  have nY : R.two hY = (R.comp cY).inv ≫ (R.two f ▷ R.one Q ≫ R.one M' ◁ R.two hQ) ≫
      (R.comp cY').hom := by rw [R.comp_natural eY, Iso.inv_hom_id_assoc]
  have e₁ : R.one P' ◁ R.two h ≫ (R.comp cP').inv ▷ R.one K' =
      (R.comp cP').inv ▷ R.one K ≫ (R.one M' ≫ R.one N') ◁ R.two h := whisker_exchange _ _
  have e₂ : R.one M ◁ (R.comp cQ).hom ≫ R.two f ▷ R.one Q =
      R.two f ▷ (R.one N ≫ R.one K) ≫ R.one M' ◁ (R.comp cQ).hom := whisker_exchange _ _
  simp only [assocIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc]
  rw [nX, nY]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% e₁, reassoc_of% e₂]
  rw [nP, nQ]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, comp_whiskerLeft,
    whiskerRight_comp, whisker_assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv_assoc,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]

end Assoc

section Zigzag

variable {M : FinBimodCat k C D} {N : FinBimodCat k D C} {P : FinBimodCat k C C}
  {Q : FinBimodCat k D D}

/-- The unit read from a functor out of an identity bimodule category. -/
def unitCell (cP : Composite M N P) (η : regular C ⟶ P) : 𝟙 (R.pt C) ⟶ R.one M ≫ R.one N :=
  (R.unit C).inv ≫ R.two η ≫ (R.comp cP).inv

/-- The counit read from a functor into an identity bimodule category. -/
def counitCell (cQ : Composite N M Q) (ε : Q ⟶ regular D) : R.one N ≫ R.one M ⟶ 𝟙 (R.pt D) :=
  (R.comp cQ).hom ≫ R.two ε ≫ (R.unit D).hom

variable {η : regular C ⟶ P} {ε : Q ⟶ regular D} {cP : Composite M N P} {cQ : Composite N M Q}

/-- The zigzag on the left factor is invertible as soon as the composite of the induced functors
and the associator is. -/
theorem isIso_leftZigzag {X Y : FinBimodCat k C D} {cX : Composite P M X} {cY : Composite M Q Y}
    {h₁ : M ⟶ X} {h₂ : Y ⟶ M} (e₁ : (Composite.leftUnit M).IsInduced cX η (𝟙 M) h₁)
    (e₂ : cY.IsInduced (Composite.rightUnit M) (𝟙 M) ε h₂)
    (hz : IsIso (R.two h₁ ≫ (R.assocIso cP cX cQ cY).hom ≫ R.two h₂)) :
    IsIso (leftZigzag (R.unitCell cP η) (R.counitCell cQ ε)) := by
  have n₁ : R.two η ▷ R.one M =
      (R.comp (Composite.leftUnit M)).hom ≫ R.two h₁ ≫ (R.comp cX).inv := by
    rw [← Category.assoc, ← R.comp_natural e₁, R.two_id]
    simp
  have n₂ : R.one M ◁ R.two ε =
      (R.comp cY).hom ≫ R.two h₂ ≫ (R.comp (Composite.rightUnit M)).inv := by
    rw [← Category.assoc, ← R.comp_natural e₂, R.two_id]
    simp
  have e : leftZigzag (R.unitCell cP η) (R.counitCell cQ ε) =
      ((R.unit C).inv ▷ R.one M ≫ (R.comp (Composite.leftUnit M)).hom) ≫
        (R.two h₁ ≫ (R.assocIso cP cX cQ cY).hom ≫ R.two h₂) ≫
        (R.comp (Composite.rightUnit M)).inv ≫ R.one M ◁ (R.unit D).hom := by
    simp only [leftZigzag, unitCell, counitCell, assocIso, bicategoricalComp,
      BicategoricalCoherence.assoc_iso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, comp_whiskerRight, whiskerLeft_comp, n₁, n₂, Category.assoc]
    simp
  rw [e]
  infer_instance

/-- The zigzag on the right factor is invertible as soon as the composite of the induced functors
and the inverse of the associator is. -/
theorem isIso_rightZigzag {X Y : FinBimodCat k D C} {cX : Composite N P X} {cY : Composite Q N Y}
    {h₁ : N ⟶ X} {h₂ : Y ⟶ N} (e₁ : (Composite.rightUnit N).IsInduced cX (𝟙 N) η h₁)
    (e₂ : cY.IsInduced (Composite.leftUnit N) ε (𝟙 N) h₂)
    (hz : IsIso (R.two h₁ ≫ (R.assocIso cQ cY cP cX).inv ≫ R.two h₂)) :
    IsIso (rightZigzag (R.unitCell cP η) (R.counitCell cQ ε)) := by
  have n₁ : R.one N ◁ R.two η =
      (R.comp (Composite.rightUnit N)).hom ≫ R.two h₁ ≫ (R.comp cX).inv := by
    rw [← Category.assoc, ← R.comp_natural e₁, R.two_id]
    simp
  have n₂ : R.two ε ▷ R.one N =
      (R.comp cY).hom ≫ R.two h₂ ≫ (R.comp (Composite.leftUnit N)).inv := by
    rw [← Category.assoc, ← R.comp_natural e₂, R.two_id]
    simp
  have e : rightZigzag (R.unitCell cP η) (R.counitCell cQ ε) =
      (R.one N ◁ (R.unit C).inv ≫ (R.comp (Composite.rightUnit N)).hom) ≫
        (R.two h₁ ≫ (R.assocIso cQ cY cP cX).inv ≫ R.two h₂) ≫
        (R.comp (Composite.leftUnit N)).inv ≫ (R.unit D).hom ▷ R.one N := by
    simp only [rightZigzag, unitCell, counitCell, assocIso, bicategoricalComp,
      BicategoricalCoherence.assoc'_iso, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv,
      whiskerLeftIso_inv, comp_whiskerRight, whiskerLeft_comp, n₁, n₂, Category.assoc]
    simp
  rw [e]
  infer_instance

end Zigzag

end TCReading

end FusionFieldTheory.Dualizable
