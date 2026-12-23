/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphDiagram.Duality
import Canon.Lemmas.FurtherTheory.GraphHQFT.LeftDual
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.Crossing
import Canon.Lemmas.TensorCat.GCrossed.Nondegenerate.UnitBraiding

/-!
# Strands that pass behind faces

A strand whose colour is an object of the centre passes behind a face by the inverse of the enhanced
braiding, and its colour changes by an isomorphism over the degree of the face.

## Main definitions

* `FurtherTheory.GraphHQFT.behind`: the way of a strand behind a face.

## Main results

* `FurtherTheory.GraphHQFT.whiskerRight_behind`, `whiskerLeft_behind`: it is natural.
* `FurtherTheory.GraphHQFT.behind_compIso`: the way behind two faces.
* `FurtherTheory.GraphHQFT.behind_tensor`, `behind_unit`: the way of two strands and of none.
* `FurtherTheory.GraphHQFT.whiskerLeft_cup`, `whiskerLeft_cap`: the turns of a strand behind a face.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v' v u' u

noncomputable section

namespace FurtherTheory.GraphHQFT

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The way of two strands behind a face, from the ways of both. -/
theorem comp_whiskerRight_of_hexagon {A V V' X X' U U' Z : C} {t : A ⊗ V ⊗ V' ⟶ Z ⊗ A}
    {d : Z ⟶ X ⊗ X'} {l : A ⊗ V ⟶ X ⊗ A} {r : A ⊗ V' ⟶ X' ⊗ A}
    (h : (α_ A V V').hom ≫ t ≫ d ▷ A ≫ (α_ X X' A).hom = l ▷ V' ≫ (α_ X A V').hom ≫ X ◁ r)
    (f : X ⟶ U) (f' : X' ⟶ U') : t ≫ (d ≫ (f ⊗ₘ f')) ▷ A = (α_ A V V').inv ≫ (l ≫ f ▷ A) ▷ V' ≫
      (α_ U A V').hom ≫ U ◁ (r ≫ f' ▷ A) ≫ (α_ U U' A).inv := by
  have h' : t ≫ d ▷ A = (α_ A V V').inv ≫ l ▷ V' ≫ (α_ X A V').hom ≫ X ◁ r ≫ (α_ X X' A).inv := by
    rw [← reassoc_of% h]
    simp
  have h'' : f ▷ (A ⊗ V') ≫ U ◁ r = X ◁ r ≫ f ▷ (X' ⊗ A) := (whisker_exchange _ _).symm
  rw [comp_whiskerRight, reassoc_of% h', MonoidalCategory.whiskerLeft_comp]
  have e : (l ≫ f ▷ A) ▷ V' ≫ (α_ U A V').hom ≫ (U ◁ r ≫ U ◁ f' ▷ A) ≫ (α_ U U' A).inv =
      l ▷ V' ≫ (α_ X A V').hom ≫ (f ▷ (A ⊗ V') ≫ U ◁ r) ≫ U ◁ f' ▷ A ≫ (α_ U U' A).inv := by
    monoidal
  rw [e, h'', MonoidalCategory.tensorHom_def]
  monoidal

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [RightRigidCategory D]
  [PivotalCategoryB D]

/-- The coevaluation of a colour, by which a strand is seen from its other end. -/
def cup (F : D ⥤ C) [F.Monoidal] (V : D) : 𝟙_ C ⟶ F.obj (Vᘁ : D) ⊗ F.obj V :=
  ε F ≫ F.map (η_ (Vᘁ : D) ((Vᘁ : D)ᘁ : D) ≫
    (Vᘁ : D) ◁ (PivotalCategoryB.pivotalIso V).inv) ≫ δ F _ _

/-- Coevaluations of colours that correspond to each other. -/
theorem coevaluation_signedIso (F : D ⥤ D) [F.Monoidal] (hF : IsPivotalFunctor F) {U V : D}
    (f : U ≅ F.obj V) : (η_ (Uᘁ : D) ((Uᘁ : D)ᘁ : D) ≫
      (Uᘁ : D) ◁ (PivotalCategoryB.pivotalIso U).inv) ≫
        ((signedIso F f (rfl : false = false) ⊗ᵢ f) ≪≫ Functor.Monoidal.μIso F (Vᘁ : D) V).hom =
      ε F ≫ F.map (η_ (Vᘁ : D) ((Vᘁ : D)ᘁ : D) ≫
        (Vᘁ : D) ◁ (PivotalCategoryB.pivotalIso V).inv) := by
  let _ := PivotalCategoryB.leftDualPairing U
  let _ := PivotalCategoryB.leftDualPairing V
  refine GraphDiagram.coevaluation_tensorHom_μ F (X := (Vᘁ : D)) (A := (Uᘁ : D)) _ f
    (GraphDiagram.comp_ε_of_comp_η F ?_)
  have h := (signedIso_iff_left F hF f (signedIso F f (ε := false) (ε' := false) rfl)).1 rfl
  rw [MonoidalCategory.tensorHom_def', Category.assoc]
  exact h

/-- Evaluations of colours that correspond to each other. -/
theorem signedIso_cap (F : D ⥤ D) [F.Monoidal] (hF : IsPivotalFunctor F) {U V : D}
    (f : U ≅ F.obj V) : ∀ e : Bool, ((signedIso F f (rfl : (e != true) = (e != true)) ⊗ᵢ
      signedIso F f (rfl : (e != false) = (e != false))) ≪≫ Functor.Monoidal.μIso F _ _).hom ≫
        F.map (cap V e) = cap U e ≫ ε F
  | true => (GraphDiagram.comp_ε_of_comp_η F (signedIso_false F f rfl)).symm
  | false => (GraphDiagram.comp_ε_of_comp_η F (by
    have h := (signedIso_iff_left F hF f (signedIso F f (ε := false) (ε' := false) rfl)).1 rfl
    refine Eq.trans ?_ h
    exact (congrArg (· ≫ _) (MonoidalCategory.tensorHom_def' _ _)).trans
      (Category.assoc _ _ _))).symm

end Monoidal

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] {γ : Grading G C} {S : BraidedGCrossed k G γ.GCentre}
  (hS : IsGCentreConstruction γ S) {g h : G} {A B : C} (hA : γ.component g A)
  (hB : γ.component h B) {U V W U' V' : γ.GCentre}

/-- **The way of a strand behind the face `A` of degree `g`**, where its colour changes by an
isomorphism over `g`. -/
def behind (f : U ≅ (S.action.F g).obj V) : A ⊗ V.1 ≅ U.1 ⊗ A :=
  hS.inverseBraiding hA V ≪≫ whiskerRightIso ((Grading.GCentre.forget γ).mapIso f.symm) A

theorem behind_hom (f : U ≅ (S.action.F g).obj V) :
    (behind hS hA f).hom = (hS.inverseBraiding hA V).hom ≫ f.inv.f ▷ A :=
  rfl

/-- The way of a strand behind a face is natural in the face. -/
theorem whiskerRight_behind (hB : γ.component g B) (a : A ⟶ B) (f : U ≅ (S.action.F g).obj V) :
    a ▷ V.1 ≫ (behind hS hB f).hom = (behind hS hA f).hom ≫ U.1 ◁ a := by
  rw [behind_hom, behind_hom, reassoc_of% hS.inverseBraiding_naturality_left hA hB, Category.assoc,
    whisker_exchange]

/-- A morphism of the colours passes behind a face. -/
theorem whiskerLeft_behind {f : U ≅ (S.action.F g).obj V} {f' : U' ≅ (S.action.F g).obj V'}
    {m : U ⟶ U'} {n : V ⟶ V'} (h : m ≫ f'.hom = f.hom ≫ (S.action.F g).map n) :
    A ◁ n.f ≫ (behind hS hA f').hom = (behind hS hA f).hom ≫ m.f ▷ A := by
  have h' : (S.action.F g).map n ≫ f'.inv = f.inv ≫ m := by
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  have h'' : ((S.action.F g).map n).f ≫ f'.inv.f = f.inv.f ≫ m.f := congrArg (fun t => t.f) h'
  rw [behind_hom, behind_hom, reassoc_of% hS.inverseBraiding_naturality_right, Category.assoc,
    ← comp_whiskerRight, ← comp_whiskerRight, h'']

variable (hγ : γ.IsGFusion k)

include hγ

/-- The way of no strand behind a face. -/
theorem behind_unit : (behind hS hA (Functor.Monoidal.εIso (S.action.F g))).hom =
    (ρ_ A).hom ≫ (λ_ A).inv := by
  obtain ⟨B, ι, π, hB, h⟩ := hγ.exists_retract hA
  have h₁ : (behind hS hB (Functor.Monoidal.εIso (S.action.F g))).hom =
      (ρ_ B.1).hom ≫ (λ_ B.1).inv := by
    rw [behind_hom, hS.inverseBraiding_eq_braiding B ((hS.2.1 g B).2 hB) hB]
    exact congrArg (fun t => t.f) (S.braiding_unit_right g B ((hS.2.1 g B).2 hB))
  have key : ∀ {B : C} (ι : A ⟶ B) (π : B ⟶ A) (_ : ι ≫ π = 𝟙 A) {p : A ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ A}
      {q : B ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ B} (_ : q = (ρ_ B).hom ≫ (λ_ B).inv)
      (_ : ι ▷ 𝟙_ C ≫ q = p ≫ 𝟙_ C ◁ ι), p = (ρ_ A).hom ≫ (λ_ A).inv := by
    rintro B ι π h p _ rfl h'
    have h'' := congrArg (· ≫ 𝟙_ C ◁ π) h'
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h] at h''
    rw [← Category.comp_id p, ← MonoidalCategory.whiskerLeft_id, ← h'']
    simp only [rightUnitor_naturality_assoc, id_whiskerLeft, Iso.inv_hom_id_assoc, reassoc_of% h]
  exact key ι π h h₁ (whiskerRight_behind hS hA hB ι (Functor.Monoidal.εIso (S.action.F g)))

variable [IsSpherical C]

/-- **The way of a strand behind two faces.** -/
theorem behind_compIso {l : G} (hl : g * h = l) (hAB : γ.component l (A ⊗ B))
    (f : U ≅ (S.action.F g).obj V) (f' : V ≅ (S.action.F h).obj W) :
    (behind hS hAB (S.action.compIso hl f f')).hom =
      (α_ A B W.1).hom ≫ A ◁ (behind hS hB f').hom ≫ (α_ A V.1 B).inv ≫
        (behind hS hA f).hom ▷ B ≫ (α_ U.1 A B).hom := by
  subst hl
  have h₁ := (hS.inverseBraiding_properties hγ).2.2 g h A B hA hB W
  have h₂ : (S.action.compIso rfl f f').inv.f = ((S.action.γ g h).inv.app W).f ≫
      ((S.action.F g).map f'.inv).f ≫ f.inv.f := by
    have h : (S.action.compIso rfl f f').inv = (S.action.γ g h).inv.app W ≫
        (S.action.F g).map f'.inv ≫ f.inv := by
      rw [S.action.compIso_rfl]
      simp
    exact congrArg (fun t => t.f) h
  have h₃ := hS.inverseBraiding_naturality_right hA f'.inv
  simp only [behind_hom, h₂, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  have h₄ : A ◁ f'.inv.f ▷ B ≫ (α_ A V.1 B).inv ≫ (hS.inverseBraiding hA V).hom ▷ B =
      (α_ A ((S.action.F h).obj W).1 B).inv ≫
        (hS.inverseBraiding hA ((S.action.F h).obj W)).hom ▷ B ≫
          ((S.action.F g).map f'.inv).f ▷ A ▷ B := by
    rw [← comp_whiskerRight, ← h₃, comp_whiskerRight, ← associator_inv_naturality_middle_assoc]
  rw [reassoc_of% h₄, ← reassoc_of% h₁]
  simp only [Iso.hom_inv_id_assoc, whiskerRight_tensor, Category.assoc]

/-- **The way of two strands behind a face.** -/
theorem behind_tensor (f : U ≅ (S.action.F g).obj V) (f' : U' ≅ (S.action.F g).obj V') :
    (behind hS hA ((f ⊗ᵢ f') ≪≫ Functor.Monoidal.μIso (S.action.F g) V V')).hom =
      (α_ A V.1 V'.1).inv ≫ (behind hS hA f).hom ▷ V'.1 ≫ (α_ U.1 A V'.1).hom ≫
        U.1 ◁ (behind hS hA f').hom ≫ (α_ U.1 U'.1 A).inv :=
  comp_whiskerRight_of_hexagon ((hS.inverseBraiding_properties hγ).2.1 g A hA V V') f.inv.f f'.inv.f

/-- **The two ends of a strand behind a face.** -/
theorem whiskerLeft_cup [RightRigidCategory γ.GCentre] [PivotalCategoryB γ.GCentre]
    (hF : IsPivotalFunctor (S.action.F g)) (f : U ≅ (S.action.F g).obj V) :
    A ◁ cup (Grading.GCentre.forget γ) V ≫ (α_ A (Vᘁ : γ.GCentre).1 V.1).inv ≫
      (behind hS hA (signedIso (S.action.F g) f (rfl : false = false))).hom ▷ V.1 ≫
        (α_ (Uᘁ : γ.GCentre).1 A V.1).hom ≫ (Uᘁ : γ.GCentre).1 ◁ (behind hS hA f).hom =
      (ρ_ A).hom ≫ (λ_ A).inv ≫ cup (Grading.GCentre.forget γ) U ▷ A ≫
        (α_ (Uᘁ : γ.GCentre).1 U.1 A).hom := by
  have h₀ : ∀ V : γ.GCentre, cup (Grading.GCentre.forget γ) V = (η_ (Vᘁ : γ.GCentre)
      ((Vᘁ : γ.GCentre)ᘁ : γ.GCentre) ≫ (Vᘁ : γ.GCentre) ◁ (PivotalCategoryB.pivotalIso V).inv).f :=
    fun V => (Category.id_comp _).trans (Category.comp_id _)
  have h₁ := whiskerLeft_behind hS hA (f := Functor.Monoidal.εIso (S.action.F g))
    (f' := (signedIso (S.action.F g) f (rfl : false = false) ⊗ᵢ f) ≪≫
      Functor.Monoidal.μIso (S.action.F g) (Vᘁ : γ.GCentre) V) (coevaluation_signedIso _ hF f)
  have h₂ := behind_tensor hS hA hγ (signedIso (S.action.F g) f (rfl : false = false)) f
  have h₃ := behind_unit hS hA hγ
  have key : ∀ {X Y Z W : C} {a : A ⊗ 𝟙_ C ⟶ A ⊗ X ⊗ Y} {b : A ⊗ X ⊗ Y ⟶ (Z ⊗ W) ⊗ A}
      {c : A ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ A} {d : 𝟙_ C ⊗ A ⟶ (Z ⊗ W) ⊗ A} {l : A ⊗ X ⟶ Z ⊗ A}
      {r : A ⊗ Y ⟶ W ⊗ A} (_ : a ≫ b = c ≫ d) (_ : b = (α_ A X Y).inv ≫ l ▷ Y ≫ (α_ Z A Y).hom ≫
        Z ◁ r ≫ (α_ Z W A).inv) (_ : c = (ρ_ A).hom ≫ (λ_ A).inv),
      a ≫ (α_ A X Y).inv ≫ l ▷ Y ≫ (α_ Z A Y).hom ≫ Z ◁ r =
        (ρ_ A).hom ≫ (λ_ A).inv ≫ d ≫ (α_ Z W A).hom := by
    rintro X Y Z W a _ _ d l r h rfl rfl
    have h' := congrArg (· ≫ (α_ Z W A).hom) h
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h'
  rw [h₀, h₀]
  exact key h₁ h₂ h₃

/-- **The way of a row of strands behind a face**, from left to right. -/
theorem behind_tensorIso_succ {n : ℕ} {X Y : Fin (n + 1) → γ.GCentre}
    (f : ∀ i, X i ≅ (S.action.F g).obj (Y i)) :
    (behind hS hA (tensorIso (S.action.F g) rfl f)).hom =
      (α_ A (Y 0).1 (tensorObj fun i => Y i.succ).1).inv ≫ (behind hS hA (f 0)).hom ▷ _ ≫
        (α_ (X 0).1 A _).hom ≫ (X 0).1 ◁ (behind hS hA (tensorIso (S.action.F g)
          (Y := fun i => Y i.succ) rfl fun i => f i.succ)).hom ≫ (α_ (X 0).1 _ A).inv :=
  behind_tensor hS hA hγ (f 0) _

/-- **The turn of a strand at a coupon behind a face.** -/
theorem whiskerLeft_cap [RightRigidCategory γ.GCentre] [PivotalCategoryB γ.GCentre]
    (hF : IsPivotalFunctor (S.action.F g)) (f : U ≅ (S.action.F g).obj V) (e : Bool) :
    (α_ A (signed (e != true) V).1 (signed (e != false) V).1).hom ≫
        A ◁ (μ (Grading.GCentre.forget γ) _ _ ≫ (Grading.GCentre.forget γ).map (cap V e) ≫
          η (Grading.GCentre.forget γ)) ≫ (ρ_ A).hom =
      (behind hS hA (signedIso (S.action.F g) f (rfl : (e != true) = (e != true)))).hom ▷ _ ≫
        (α_ (signed (e != true) U).1 A (signed (e != false) V).1).hom ≫
          (signed (e != true) U).1 ◁ (behind hS hA (signedIso (S.action.F g) f
            (rfl : (e != false) = (e != false)))).hom ≫
              (α_ (signed (e != true) U).1 (signed (e != false) U).1 A).inv ≫
                (μ (Grading.GCentre.forget γ) _ _ ≫ (Grading.GCentre.forget γ).map (cap U e) ≫
                  η (Grading.GCentre.forget γ)) ▷ A ≫ (λ_ A).hom := by
  have h₀ : ∀ V : γ.GCentre, μ (Grading.GCentre.forget γ) _ _ ≫
      (Grading.GCentre.forget γ).map (cap V e) ≫ η (Grading.GCentre.forget γ) = (cap V e).f :=
    fun V => (Category.id_comp _).trans (Category.comp_id _)
  have h₁ := whiskerLeft_behind hS hA (f' := Functor.Monoidal.εIso (S.action.F g))
    (signedIso_cap _ hF f e).symm
  have h₂ := behind_tensor hS hA hγ (signedIso (S.action.F g) f (rfl : (e != true) = (e != true)))
    (signedIso (S.action.F g) f (rfl : (e != false) = (e != false)))
  have key : ∀ {X Y Z W : C} {p p' : X ⊗ Y ⟶ 𝟙_ C} {q q' : Z ⊗ W ⟶ 𝟙_ C} (_ : p = p') (_ : q = q')
      {b : A ⊗ X ⊗ Y ⟶ (Z ⊗ W) ⊗ A} {c : A ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ A} {l : A ⊗ X ⟶ Z ⊗ A}
      {r : A ⊗ Y ⟶ W ⊗ A} (_ : A ◁ p' ≫ c = b ≫ q' ▷ A) (_ : b = (α_ A X Y).inv ≫ l ▷ Y ≫
        (α_ Z A Y).hom ≫ Z ◁ r ≫ (α_ Z W A).inv) (_ : c = (ρ_ A).hom ≫ (λ_ A).inv),
      (α_ A X Y).hom ≫ A ◁ p ≫ (ρ_ A).hom = l ▷ Y ≫ (α_ Z A Y).hom ≫ Z ◁ r ≫ (α_ Z W A).inv ≫
        q ▷ A ≫ (λ_ A).hom := by
    rintro X Y Z W p _ q _ rfl rfl _ _ l r h rfl rfl
    have h' := congrArg ((α_ A X Y).hom ≫ · ≫ (λ_ A).hom) h
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] using h'
  exact key (h₀ V) (h₀ U) h₁ h₂ (behind_unit hS hA hγ)

end FurtherTheory.GraphHQFT

end
