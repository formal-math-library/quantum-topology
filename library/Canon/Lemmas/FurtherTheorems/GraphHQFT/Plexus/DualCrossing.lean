/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.LeftDual
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.Crossing

/-!
# Crossings of strands with dual colours

The inverse of the enhanced braiding is trivial at the unit object, so pairings of colours pass a
crossing.  Therefore the crossing of a strand with the dual colour, turned by the evaluation, is the
inverse of the crossing of the strand with the colour itself.

## Main results

* `DefectTQFT.IsGCentreConstruction.inverseBraiding_unit`: the unit object.
* `DefectTQFT.IsGCentreConstruction.inverseBraiding_pairing`: pairings.
* `FurtherTheorems.GraphHQFT.inverseBraiding_dual`: dual colours.
-/

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

noncomputable section

namespace CategoryTheory.MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- By a hexagon identity a natural isomorphism that exchanges factors is trivial at the unit
object. -/
theorem exchange_unit {A F F' : C} (b : A ⊗ 𝟙_ C ≅ F ⊗ A) (b' : A ⊗ 𝟙_ C ⊗ 𝟙_ C ⟶ F' ⊗ A)
    (d : F' ⟶ F ⊗ F) (e : F ⟶ 𝟙_ C)
    (h : (α_ A (𝟙_ C) (𝟙_ C)).hom ≫ b' ≫ d ▷ A ≫ (α_ F F A).hom =
      b.hom ▷ 𝟙_ C ≫ (α_ F A (𝟙_ C)).hom ≫ F ◁ b.hom)
    (h₁ : A ◁ (λ_ (𝟙_ C)).hom ≫ b.hom = b' ≫ (d ≫ e ▷ F ≫ (λ_ F).hom) ▷ A) :
    b.hom ≫ e ▷ A ≫ (λ_ A).hom = (ρ_ A).hom := by
  have h₂ : (b.hom ≫ e ▷ A ≫ (λ_ A).hom) ▷ 𝟙_ C ≫ b.hom = (ρ_ A).hom ▷ 𝟙_ C ≫ b.hom := by
    calc
      _ = (b.hom ▷ 𝟙_ C ≫ (α_ F A (𝟙_ C)).hom ≫ F ◁ b.hom) ≫ e ▷ (F ⊗ A) ≫ (λ_ _).hom := by
        rw [Category.assoc, Category.assoc, whisker_exchange_assoc, leftUnitor_naturality]
        monoidal
      _ = (α_ A (𝟙_ C) (𝟙_ C)).hom ≫ b' ≫ (d ≫ e ▷ F ≫ (λ_ F).hom) ▷ A := by
        rw [← h]
        simp
      _ = _ := by
        rw [← h₁]
        simp
  rwa [cancel_mono, whiskerRight_iff] at h₂

/-- By a hexagon identity a pairing passes a natural morphism that exchanges factors. -/
theorem exchange_pairing {A V V' F F' P Q : C} {b : A ⊗ V ⟶ F ⊗ A} {b' : A ⊗ V' ⟶ F' ⊗ A}
    {p : A ⊗ V ⊗ V' ⟶ P ⊗ A} {d : P ⟶ F ⊗ F'} {m : F ⊗ F' ⟶ 𝟙_ C} {u : A ⊗ 𝟙_ C ⟶ Q ⊗ A}
    {e : Q ⟶ 𝟙_ C} {c : V ⊗ V' ⟶ 𝟙_ C} {c' : P ⟶ Q}
    (h : (α_ A V V').hom ≫ p ≫ d ▷ A ≫ (α_ F F' A).hom = b ▷ V' ≫ (α_ F A V').hom ≫ F ◁ b')
    (h₁ : A ◁ c ≫ u = p ≫ c' ▷ A) (h₂ : u ≫ e ▷ A ≫ (λ_ A).hom = (ρ_ A).hom)
    (h₃ : d ≫ m = c' ≫ e) :
    b ▷ V' ≫ (α_ F A V').hom ≫ F ◁ b' ≫ (α_ F F' A).inv ≫ m ▷ A ≫ (λ_ A).hom =
      (α_ A V V').hom ≫ A ◁ c ≫ (ρ_ A).hom := by
  calc
    _ = (b ▷ V' ≫ (α_ F A V').hom ≫ F ◁ b') ≫ (α_ F F' A).inv ≫ m ▷ A ≫ (λ_ A).hom := by simp
    _ = (α_ A V V').hom ≫ p ≫ (d ≫ m) ▷ A ≫ (λ_ A).hom := by
      rw [← h]
      simp
    _ = _ := by rw [h₃, comp_whiskerRight_assoc, ← reassoc_of% h₁, h₂]

/-- An exchange of factors passed by a pairing is, turned by the pairing, the inverse of the other
one. -/
theorem exchange_turn {A V V' W W' F F' : C} {b : A ⊗ V ≅ F ⊗ A} {b' : A ⊗ V' ⟶ F' ⊗ A}
    {m : F ⊗ F' ⟶ 𝟙_ C} {c : V ⊗ V' ⟶ 𝟙_ C} {f : W ⟶ F} {t : F' ⟶ W'} {l : W ⊗ W' ⟶ 𝟙_ C}
    (h : b.hom ▷ V' ≫ (α_ F A V').hom ≫ F ◁ b' ≫ (α_ F F' A).inv ≫ m ▷ A ≫ (λ_ A).hom =
      (α_ A V V').hom ≫ A ◁ c ≫ (ρ_ A).hom) (h₁ : W ◁ t ≫ l = f ▷ F' ≫ m) :
    W ◁ (b' ≫ t ▷ A) ≫ (α_ W W' A).inv ≫ l ▷ A ≫ (λ_ A).hom =
      (α_ W A V').inv ≫ (f ▷ A ≫ b.inv) ▷ V' ≫ (α_ A V V').hom ≫ A ◁ c ≫ (ρ_ A).hom := by
  calc
    _ = W ◁ b' ≫ (α_ W F' A).inv ≫ (W ◁ t ≫ l) ▷ A ≫ (λ_ A).hom := by simp
    _ = (α_ W A V').inv ≫ f ▷ A ▷ V' ≫ (α_ F A V').hom ≫ F ◁ b' ≫ (α_ F F' A).inv ≫ m ▷ A ≫
        (λ_ A).hom := by
      rw [h₁, associator_naturality_left_assoc, Iso.inv_hom_id_assoc, ← whisker_exchange_assoc,
        associator_inv_naturality_left_assoc, comp_whiskerRight_assoc]
    _ = _ := by
      rw [← h]
      simp

end CategoryTheory.MonoidalCategory

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] {γ : Grading G C} {S : BraidedGCrossed k G γ.GCentre}

namespace DefectTQFT.IsGCentreConstruction

variable [IsSpherical C] (hS : IsGCentreConstruction γ S) {g : G} {A : C} (hA : γ.component g A)

/-- The inverse of the enhanced braiding is trivial at the unit object. -/
theorem inverseBraiding_unit (hγ : γ.IsGFusion k) :
    (hS.inverseBraiding hA (𝟙_ γ.GCentre)).hom ≫ (η (S.action.F g)).f ▷ A ≫ (λ_ A).hom =
      (ρ_ A).hom := by
  have h := hS.inverseBraiding_naturality_right hA (λ_ (𝟙_ γ.GCentre)).hom
  have h₁ : ((S.action.F g).map (λ_ (𝟙_ γ.GCentre)).hom).f =
      (δ (S.action.F g) (𝟙_ _) (𝟙_ _)).f ≫ (η (S.action.F g)).f ▷ _ ≫ (λ_ _).hom :=
    congrArg (fun m => m.f) (by simp : (S.action.F g).map (λ_ (𝟙_ γ.GCentre)).hom =
      δ (S.action.F g) (𝟙_ _) (𝟙_ _) ≫ η (S.action.F g) ▷ _ ≫ (λ_ _).hom)
  rw [h₁] at h
  exact exchange_unit _ _ _ _ ((hS.inverseBraiding_properties hγ).2.1 g A hA (𝟙_ _) (𝟙_ _)) h

/-- A pairing of objects of the centre passes the inverse of the enhanced braiding. -/
theorem inverseBraiding_pairing (hγ : γ.IsGFusion k) {V V' : γ.GCentre} (c : V ⊗ V' ⟶ 𝟙_ _) :
    (hS.inverseBraiding hA V).hom ▷ V'.1 ≫ (α_ ((S.action.F g).obj V).1 A V'.1).hom ≫
        ((S.action.F g).obj V).1 ◁ (hS.inverseBraiding hA V').hom ≫
          (α_ ((S.action.F g).obj V).1 ((S.action.F g).obj V').1 A).inv ≫
            (μ (S.action.F g) V V' ≫ (S.action.F g).map c ≫ η (S.action.F g)).f ▷ A ≫
              (λ_ A).hom =
      (α_ A V.1 V'.1).hom ≫ A ◁ c.f ≫ (ρ_ A).hom :=
  exchange_pairing ((hS.inverseBraiding_properties hγ).2.1 g A hA V V')
    (hS.inverseBraiding_naturality_right hA c) (hS.inverseBraiding_unit hA hγ)
      (congrArg (fun m => m.f) (by simp : δ (S.action.F g) V V' ≫ μ (S.action.F g) V V' ≫
        (S.action.F g).map c ≫ η (S.action.F g) = (S.action.F g).map c ≫ η (S.action.F g)))

end DefectTQFT.IsGCentreConstruction

namespace FurtherTheorems.GraphHQFT

open DefectTQFT FurtherTheory.GraphHQFT

variable [IsAdditiveSpherical k C] [RightRigidCategory γ.GCentre] [PivotalCategoryB γ.GCentre]

/-- The crossing of a strand with the dual colour, turned by the evaluation, is the inverse of the
crossing of the strand with the colour itself. -/
theorem inverseBraiding_dual (hS : IsGCentreConstruction γ S) (hγ : γ.IsGFusion k) {g : G} {A : C}
    (hA : γ.component g A) (hF : IsPivotalFunctor (S.action.F g)) {V W : γ.GCentre}
    (f : W ≅ (S.action.F g).obj V) :
    W.1 ◁ ((hS.inverseBraiding hA (signed false V)).hom ≫
        (signedIso (S.action.F g) f (rfl : false = false)).inv.f ▷ A) ≫
      (α_ W.1 (signed false W).1 A).inv ≫ (cap W false).f ▷ A ≫ (λ_ A).hom =
    (α_ W.1 A (signed false V).1).inv ≫
      (f.hom.f ▷ A ≫ (hS.inverseBraiding hA V).inv) ▷ (signed false V).1 ≫
        (α_ A V.1 (signed false V).1).hom ≫ A ◁ (cap V false).f ≫ (ρ_ A).hom := by
  let θ : (Wᘁ : γ.GCentre) ≅ (S.action.F g).obj (Vᘁ : γ.GCentre) :=
    signedIso (S.action.F g) f (rfl : false = false)
  have h := (congrArg (W ◁ θ.inv ≫ ·) ((signedIso_iff_left (S.action.F g) hF f θ).1 rfl)).symm.trans
    (whiskerLeft_inv_hom_assoc W θ _)
  exact exchange_turn (hS.inverseBraiding_pairing hA hγ (leftEvaluation V))
    (congrArg (fun m => m.f) h)

end FurtherTheorems.GraphHQFT

end
