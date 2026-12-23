/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.SurgeryPresentation
import Canon.Lemmas.FurtherTheory.GraphHQFT.ActionIso
import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphDiagram.Duality
import Canon.Lemmas.FurtherTheory.GraphHQFT.LeftDual
import Canon.Lemmas.FurtherTheory.GraphHQFT.Regauge

/-!
# Turns of arcs with moved colours

The turns of an arc in a drawing are coloured by the coevaluation or the evaluation of its colour,
moved by an element of the group.  Other isomorphic colours give the same morphisms, if the action
is pivotal.

## Main results

* `FurtherTheory.GraphHQFT.lowerTurn_gauge`, `upperTurn_gauge`: the turns with moved colours.
-/

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

section Functor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {F F' H : C ⥤ C} [F.Monoidal]
  [F'.Monoidal] [H.Monoidal] (θ : F' ⋙ F ≅ H) [NatTrans.IsMonoidal θ.hom]

/-- The images of a morphism from the unit object under a functor and under two functors. -/
theorem unit_tensor_transIso {A B A' B' : C} {m : 𝟙_ C ⟶ A ⊗ B} {m' : 𝟙_ C ⟶ A' ⊗ B'}
    {p : A' ≅ F'.obj A} {q : B' ≅ F'.obj B}
    (h : m' ≫ (p.hom ⊗ₘ q.hom) ≫ μ F' A B = ε F' ≫ F'.map m) :
    (ε F ≫ F.map m' ≫ δ F A' B') ≫
        ((transIso θ (Iso.refl _) p).hom ⊗ₘ (transIso θ (Iso.refl _) q).hom) =
      ε H ≫ H.map m ≫ δ H A B := by
  have h₁ := comp_transIso_hom θ (f := Functor.Monoidal.εIso F) (g := Functor.Monoidal.εIso F')
    (f' := (Iso.refl _ ⊗ᵢ Iso.refl _) ≪≫ Functor.Monoidal.μIso F A' B')
    (g' := (p ⊗ᵢ q) ≪≫ Functor.Monoidal.μIso F' A B) (l := ε F ≫ F.map m' ≫ δ F A' B') (n := m')
    (m := m) (by simp) (by simpa using h)
  rw [← transIso_tensor, ← transIso_unit] at h₁
  simp only [Iso.trans_hom, tensorIso_hom, Functor.Monoidal.μIso_hom,
    Functor.Monoidal.εIso_hom] at h₁
  rw [← cancel_mono (μ H A B), Category.assoc, h₁]
  simp

/-- The images of a morphism to the unit object under a functor and under two functors. -/
theorem tensor_transIso_counit {A B A' B' : C} {m : A ⊗ B ⟶ 𝟙_ C} {m' : A' ⊗ B' ⟶ 𝟙_ C}
    {p : A' ≅ F'.obj A} {q : B' ≅ F'.obj B}
    (h : (p.hom ⊗ₘ q.hom) ≫ μ F' A B ≫ F'.map m ≫ η F' = m') :
    μ F A' B' ≫ F.map m' ≫ η F =
      ((transIso θ (Iso.refl _) p).hom ⊗ₘ (transIso θ (Iso.refl _) q).hom) ≫
        μ H A B ≫ H.map m ≫ η H := by
  have h₁ := comp_transIso_hom θ (f' := Functor.Monoidal.εIso F) (g' := Functor.Monoidal.εIso F')
    (f := (Iso.refl _ ⊗ᵢ Iso.refl _) ≪≫ Functor.Monoidal.μIso F A' B')
    (g := (p ⊗ᵢ q) ≪≫ Functor.Monoidal.μIso F' A B) (l := μ F A' B' ≫ F.map m' ≫ η F) (n := m')
    (m := m) (by simp) (by simp [← h])
  rw [← transIso_tensor, ← transIso_unit] at h₁
  simp only [Iso.trans_hom, tensorIso_hom, Functor.Monoidal.μIso_hom, Functor.Monoidal.εIso_hom,
    Category.assoc] at h₁
  simp [← cancel_mono (ε H), h₁]

omit [F.Monoidal] [F'.Monoidal] [H.Monoidal] in
/-- Two strands side by side. -/
theorem tensorHom_rightUnitor_inv {A A' B B' : C} (a : A ⟶ A') (b : B ⟶ B') :
    A ◁ (ρ_ B).inv ≫ (a ⊗ₘ b ⊗ₘ 𝟙 (𝟙_ C)) = (a ⊗ₘ b) ≫ A' ◁ (ρ_ B').inv := by
  simp [MonoidalCategory.tensorHom_def']

omit [F.Monoidal] [F'.Monoidal] [H.Monoidal] in
theorem tensorHom_rightUnitor_hom {A A' B B' : C} (a : A ⟶ A') (b : B ⟶ B') :
    (a ⊗ₘ b ⊗ₘ 𝟙 (𝟙_ C)) ≫ A' ◁ (ρ_ B').hom = A ◁ (ρ_ B).hom ≫ (a ⊗ₘ b) := by
  simp [MonoidalCategory.tensorHom_def']

end Functor

namespace SurgeryPresentation.Drawing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] (F : C ⥤ C) [F.Monoidal] (hF : IsPivotalFunctor F) {X Y : C}
  (f : X ≅ F.obj Y)

include hF

/-- The evaluations of corresponding objects. -/
theorem signedIso_evaluation : ∀ {e e' : Bool} (h : (!e) = e'),
    ((signedIso F f (rfl : e' = e')).hom ⊗ₘ (signedIso F f (rfl : e = e)).hom) ≫ μ F _ _ ≫
        F.map (signedPairing Y h).evaluation' ≫ η F = (signedPairing X h).evaluation'
  | true, false, _ => signedIso_false F f rfl
  | false, true, _ => by
    refine Eq.trans ?_ ((signedIso_iff_left F hF f _).1 rfl)
    exact (congrArg (· ≫ _) (MonoidalCategory.tensorHom_def' _ _)).trans (Category.assoc _ _ _)

/-- The coevaluations of corresponding objects. -/
theorem coevaluation_signedIso {e e' : Bool} (h : (!e) = e') :
    (signedPairing X h).coevaluation' ≫ ((signedIso F f (rfl : e = e)).hom ⊗ₘ
        (signedIso F f (rfl : e' = e')).hom) ≫ μ F _ _ =
      ε F ≫ F.map (signedPairing Y h).coevaluation' := by
  let _ := signedPairing X h
  let _ := signedPairing Y h
  exact GraphDiagram.coevaluation_tensorHom_μ F _ _
    (GraphDiagram.comp_ε_of_comp_η F (signedIso_evaluation F hF f h))

end SurgeryPresentation.Drawing

section Action

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) {b : G} (hF : IsPivotalFunctor (S.action.F b)) {g g' : G}
  (h : g' * b = g) {X Y : C} (f : X ≅ (S.action.F b).obj Y)

omit [RightRigidCategory C] [PivotalCategoryB C] in
theorem gaugeIso_eq_transIso {Z W : C} (p : Z ≅ (S.action.F b).obj W) :
    gaugeIso S h p = transIso (S.action.mulIso h) (Iso.refl _) p := by
  subst h
  ext
  simp [gaugeIso, transIso, GroupAction.mulIso, GroupAction.congrIso]

include hF

/-- A turn of an arc whose colour is moved. -/
theorem lowerTurn_gauge (ε : Bool) : SurgeryPresentation.Drawing.lowerTurn (S.action.F g') X ε ≫
    ((gaugeIso S h (signedIso _ f (rfl : ε = ε))).hom ⊗ₘ
      (gaugeIso S h (signedIso _ f (rfl : (!ε) = !ε))).hom ⊗ₘ 𝟙 (𝟙_ C)) =
        SurgeryPresentation.Drawing.lowerTurn (S.action.F g) Y ε := by
  have h' := unit_tensor_transIso (S.action.mulIso h)
    (SurgeryPresentation.Drawing.coevaluation_signedIso (S.action.F b) hF f (e := ε) rfl)
  simp only [Category.assoc] at h'
  simp only [SurgeryPresentation.Drawing.lowerTurn, Category.assoc]
  rw [tensorHom_rightUnitor_inv, gaugeIso_eq_transIso,
    gaugeIso_eq_transIso, reassoc_of% h']

/-- A turn of an arc whose colour is moved. -/
theorem upperTurn_gauge (ε : Bool) : SurgeryPresentation.Drawing.upperTurn (S.action.F g') X ε =
    ((gaugeIso S h (signedIso _ f (rfl : ε = ε))).hom ⊗ₘ
      (gaugeIso S h (signedIso _ f (rfl : (!ε) = !ε))).hom ⊗ₘ 𝟙 (𝟙_ C)) ≫
        SurgeryPresentation.Drawing.upperTurn (S.action.F g) Y ε := by
  have h' := tensor_transIso_counit (S.action.mulIso h)
    (SurgeryPresentation.Drawing.signedIso_evaluation (S.action.F b) hF f (Bool.not_not ε))
  rw [gaugeIso_eq_transIso, gaugeIso_eq_transIso]
  exact (congrArg (_ ≫ ·) h').trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (tensorHom_rightUnitor_hom _ _).symm).trans (Category.assoc _ _ _)))

end Action

end FurtherTheory.GraphHQFT
