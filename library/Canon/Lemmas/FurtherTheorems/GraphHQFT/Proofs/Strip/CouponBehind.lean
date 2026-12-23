/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Behind
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.CouponCone

/-!
# Coupons behind faces

A coupon, whose morphism is one of the centre, passes behind a face with all its strands.

## Main definitions

* `FurtherTheory.GraphHQFT.CouponCrossing.behind`: the way of a coupon behind a face.

## Main results

* `FurtherTheory.GraphHQFT.crossRow_behind`: the way of a row of strands behind a face.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C] {γ : Grading G C}
  {S : BraidedGCrossed k G γ.GCentre} (hγ : γ.IsGFusion k) (hS : IsGCentreConstruction γ S) {g : G}
  {A : C} (hA : γ.component g A)

include hγ in
/-- **The way of a row of strands behind a face.** -/
theorem crossRow_behind : ∀ {n : ℕ} {X Y : Fin n → γ.GCentre}
    (f : ∀ i, X i ≅ (S.action.F g).obj (Y i)), crossRow (Grading.GCentre.forget γ)
      (fun i => (behind hS hA (f i)).hom) = (behind hS hA (tensorIso (S.action.F g) rfl f)).hom
  | 0, _, _, f => by
    refine Eq.trans ?_ (behind_unit hS hA hγ).symm
    have h : ∀ {p : 𝟙_ C ⟶ 𝟙_ C} {q : 𝟙_ C ⟶ 𝟙_ C} (_ : p = 𝟙 _) (_ : q = 𝟙 _),
        A ◁ p ≫ (ρ_ A).hom ≫ (λ_ A).inv ≫ q ▷ A = (ρ_ A).hom ≫ (λ_ A).inv := by
      rintro _ _ rfl rfl
      simp
    exact h rfl rfl
  | n + 1, X, Y, f => by
    refine Eq.trans ?_ (behind_tensorIso_succ hS hA hγ f).symm
    rw [← crossRow_behind fun i => f i.succ]
    have h : ∀ {X X' Y Y' : C} {p : X ⊗ X' ⟶ X ⊗ X'} {q : Y ⊗ Y' ⟶ Y ⊗ Y'} (_ : p = 𝟙 _)
        (_ : q = 𝟙 _) (a : A ⊗ X ⟶ Y ⊗ A) (b : A ⊗ X' ⟶ Y' ⊗ A), A ◁ p ≫ (α_ _ _ _).inv ≫ a ▷ _ ≫
          (α_ _ _ _).hom ≫ _ ◁ b ≫ (α_ _ _ _).inv ≫ q ▷ A =
            (α_ _ _ _).inv ≫ a ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ b ≫ (α_ _ _ _).inv := by
      rintro X X' Y Y' _ _ rfl rfl a b
      simp
    exact h rfl rfl _ _

variable [RightRigidCategory γ.GCentre] [PivotalCategoryB γ.GCentre] {n : Bool → ℕ}
  {e : Port n → Bool} {U V : Port n → γ.GCentre}

/-- **The way of a coupon behind a face.** -/
def CouponCrossing.behind (hF : IsPivotalFunctor (S.action.F g))
    (u : ∀ p, U p ≅ (S.action.F g).obj (V p))
    {f : tensorObj (fun l => signed (e ⟨false, l⟩ != false) (V ⟨false, l⟩)) ⟶
      tensorObj fun l => signed (e ⟨true, l⟩ != true) (V ⟨true, l⟩)}
    {f' : tensorObj (fun l => signed (e ⟨false, l⟩ != false) (U ⟨false, l⟩)) ⟶
      tensorObj fun l => signed (e ⟨true, l⟩ != true) (U ⟨true, l⟩)}
    (h : f' ≫ (tensorIso (S.action.F g) rfl fun l =>
        signedIso (S.action.F g) (u ⟨true, l⟩) (rfl : (e ⟨true, l⟩ != true) = _)).hom =
      (tensorIso (S.action.F g) rfl fun l => signedIso (S.action.F g) (u ⟨false, l⟩)
        (rfl : (e ⟨false, l⟩ != false) = _)).hom ≫ (S.action.F g).map f) :
    CouponCrossing (Grading.GCentre.forget γ) A f f' where
  cross p o := (FurtherTheory.GraphHQFT.behind hS hA
    (signedIso (S.action.F g) (u p) (rfl : (e p != o) = (e p != o)))).hom
  cap_comm p := whiskerLeft_cap hS hA hγ hF (u p) (e p)
  hom_comm := by
    rw [crossRow_behind hγ hS hA fun l => signedIso (S.action.F g) (u ⟨true, l⟩)
      (rfl : (e ⟨true, l⟩ != true) = _), crossRow_behind hγ hS hA fun l =>
        signedIso (S.action.F g) (u ⟨false, l⟩) (rfl : (e ⟨false, l⟩ != false) = _)]
    exact whiskerLeft_behind hS hA h

end FurtherTheory.GraphHQFT

end
