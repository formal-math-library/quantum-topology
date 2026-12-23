/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Exterior.LoneCoupons
import Canon.FurtherTheorems.GraphHQFT.StateSum

/-!
# The weights of coupons without arcs

In a state sum a coupon without arcs has the scalar of its morphism as its weight.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v'' v u' u

noncomputable section

namespace FurtherTheory.GraphHQFT

section Scalar

/-- The tensor product of no objects is the unit object. -/
theorem tensorObj_eq_unit {D : Type u'} [Category.{v''} D] [MonoidalCategory D] {n : ℕ} (h : n = 0)
    (A : Fin n → D) : tensorObj A = 𝟙_ D := by
  subst h
  rfl

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v''} D] [MonoidalCategory D] (F : D ⥤ C) [F.Monoidal]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]

/-- **The weight of a coupon without arcs** is the scalar of its morphism. -/
theorem couponWeight_eq_scalar {m n : ℕ} (hm : m = 0) (hn : n = 0) {A : Fin m → D} {B : Fin n → D}
    (f : tensorObj A ⟶ tensorObj B) {i : Fin (m + 1) → C} {j : Fin (n + 1) → C} (hi : i 0 = 𝟙_ C)
    (hj : j 0 = 𝟙_ C) (x : ∀ l, i l.castSucc ⟶ F.obj (A l) ⊗ i l.succ)
    (y : ∀ l, F.obj (B l) ⊗ j l.succ ⟶ j l.castSucc) :
    couponWeight k F f i j x y = StateSum.sphericalTrace k (𝟙_ C) (ε F ≫ F.map (eqToHom
      (tensorObj_eq_unit hm A).symm ≫ f ≫ eqToHom (tensorObj_eq_unit hn B)) ≫ η F) := by
  subst hm hn
  have hl : ∀ l : Fin (0 + 1), l = 0 := fun l => Subsingleton.elim (α := Fin 1) l 0
  obtain rfl : i = fun _ => 𝟙_ C := funext fun l => (congrArg i (hl l)).trans hi
  obtain rfl : j = fun _ => 𝟙_ C := funext fun l => (congrArg j (hl l)).trans hj
  rw [couponWeight, dif_pos ⟨rfl, rfl⟩]
  have key : ∀ g : 𝟙_ D ⟶ 𝟙_ D, ((λ_ (𝟙_ C)).inv ≫ ε F ▷ 𝟙_ C) ≫ F.map g ▷ 𝟙_ C ≫
      F.obj (𝟙_ D) ◁ 𝟙 (𝟙_ C) ≫ (η F ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) ≫ 𝟙 (𝟙_ C) =
        ε F ≫ F.map (𝟙 (𝟙_ D) ≫ g ≫ 𝟙 (𝟙_ D)) ≫ η F := fun g => by
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id, Category.comp_id,
      Category.id_comp, unitors_inv_equal, Category.assoc, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc, ← rightUnitor_inv_naturality_assoc, unitors_equal,
      Iso.inv_hom_id, Category.comp_id, Category.assoc]
  exact congrArg _ (key f)

end Scalar

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- The places of arcs are on coupons with arcs. -/
def tiedLeg : Γ.dropLone.Leg ≃ Γ.Leg :=
  .ofBijective (fun l => ⟨Γ.tied l.1, l.2⟩) <| by
    constructor
    · rintro ⟨c, a⟩ ⟨c', a'⟩ h
      obtain rfl : c = c' := Γ.tied.injective (Subtype.ext (congrArg Sigma.fst h))
      exact congrArg _ (eq_of_heq (Sigma.mk.inj h).2)
    · rintro ⟨c, top, i⟩
      have hc : ¬Γ.IsLone c := fun hc => (Fin.cast (congrArg List.length (hc top)) i).elim0
      obtain ⟨c', hc'⟩ := Γ.tied.surjective ⟨c, hc⟩
      obtain rfl : ↑(Γ.tied c') = c := congrArg Subtype.val hc'
      exact ⟨⟨c', top, i⟩, rfl⟩

end RibbonGraph

end FurtherTheory.GraphHQFT

end
