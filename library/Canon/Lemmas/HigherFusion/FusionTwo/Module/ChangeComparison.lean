import Canon.HigherFusion.FusionTwo.ModuleCells
import Canon.Lemmas.HigherFusion.FusionTwo.Module.Modifications

/-!
# Changing `χ` along an isomorphism

If the cells `ω` and `γ` of two module 2-functors correspond under isomorphisms between their
1-morphisms `χ`, a comparison for the second gives one for the first that satisfies the equations
of a module transformation. The equations are proved over plain cells, so that they apply to
functors whose objects agree only by definition.

## Main results

* `HigherFusion.ChangeComparison.core_assoc`, `HigherFusion.ChangeComparison.core_unit`: the two
  equations.
* `HigherFusion.ChangeComparison.core_symm`: the correspondence read backwards.
* `HigherFusion.ActionData.mergeSquare_whiskerRight`: the action on a changed comparison.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace HigherFusion

namespace ChangeComparison

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {o₀ o₁ o₂ o₃ o₄ n₁ n₂ n₃ n₄ : Q}

/-- The correspondence of two cells under isomorphisms, read backwards. -/
theorem core_symm {χ χ' : o₀ ⟶ o₁} {z : o₁ ⟶ o₃} {A : o₀ ⟶ n₁} {B B' : n₁ ⟶ n₂}
    {L L' : n₂ ⟶ o₃} (ω : χ ≫ z ⟶ A ≫ B ≫ L) (ω' : χ' ≫ z ⟶ A ≫ B' ≫ L') (e : χ ≅ χ')
    (eb : B ≅ B') (el : L ≅ L') (h : ω ≫ A ◁ (eb.hom ▷ L ≫ B' ◁ el.hom) = e.hom ▷ z ≫ ω') :
    ω' ≫ A ◁ (eb.inv ▷ L' ≫ B ◁ el.inv) = e.inv ▷ z ≫ ω := by
  rw [← cancel_epi (e.hom ▷ z), ← Category.assoc, ← h, hom_inv_whiskerRight_assoc, Category.assoc,
    ← whiskerLeft_comp, Category.assoc, whisker_exchange_assoc, hom_inv_whiskerRight_assoc,
    ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, whiskerLeft_id, Category.comp_id]

/-- The associativity equation of a changed comparison. -/
theorem core_assoc {χ χ' : o₀ ⟶ o₁} {z : o₁ ⟶ o₃} {jz : o₃ ⟶ o₄} {j : o₁ ⟶ o₂} {z' : o₂ ⟶ o₄}
    {A : o₀ ⟶ n₁} {B B' : n₁ ⟶ n₂} {L L' : n₂ ⟶ o₃} {W : n₂ ⟶ n₃} {S : n₃ ⟶ o₄}
    {T : n₁ ⟶ n₃} {I : o₀ ⟶ n₄} {S₀ : n₄ ⟶ o₂}
    (n : z ≫ jz ≅ j ≫ z') (ω : χ ≫ z ⟶ A ≫ B ≫ L) (ω' : χ' ≫ z ⟶ A ≫ B' ≫ L') (e : χ ⟶ χ')
    (eb : B ⟶ B') (el : L ⟶ L') (κ : χ' ≫ j ⟶ I ≫ S₀) (κa : L' ≫ jz ⟶ W ≫ S)
    (X : B' ≫ W ⟶ T) (rest : I ≫ S₀ ≫ z' ⟶ A ≫ T ≫ S)
    (h : ω ≫ A ◁ (eb ▷ L ≫ B' ◁ el) = e ▷ z ≫ ω')
    (h₀ : χ' ◁ n.inv ⊗≫ ω' ▷ jz ⊗≫ (A ≫ B') ◁ κa ⊗≫ A ◁ X ▷ S =
      𝟙 _ ⊗≫ κ ▷ z' ⊗≫ rest) :
    χ ◁ n.inv ⊗≫ ω ▷ jz ⊗≫ (A ≫ B) ◁ (el ▷ jz ≫ κa) ⊗≫ A ◁ (eb ▷ W ≫ X) ▷ S =
      𝟙 _ ⊗≫ (e ▷ j ≫ κ) ▷ z' ⊗≫ rest := by
  calc
    _ = 𝟙 _ ⊗≫ χ ◁ n.inv ⊗≫ ω ▷ jz ⊗≫
          (A ◁ (B ◁ (el ▷ jz ≫ κa) ≫ eb ▷ (W ≫ S))) ⊗≫ A ◁ X ▷ S ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ χ ◁ n.inv ⊗≫ (ω ≫ A ◁ (eb ▷ L ≫ B' ◁ el)) ▷ jz ⊗≫ (A ≫ B') ◁ κa ⊗≫
          A ◁ X ▷ S ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (χ ◁ n.inv ≫ e ▷ (z ≫ jz)) ⊗≫ ω' ▷ jz ⊗≫ (A ≫ B') ◁ κa ⊗≫ A ◁ X ▷ S ⊗≫
          𝟙 _ := by
      rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ e ▷ (j ≫ z') ⊗≫ (χ' ◁ n.inv ⊗≫ ω' ▷ jz ⊗≫ (A ≫ B') ◁ κa ⊗≫ A ◁ X ▷ S) ⊗≫
          𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by
      rw [h₀]; bicategory

/-- The unit equation of a changed comparison. -/
theorem core_unit {χ χ' : o₀ ⟶ o₁} {z : o₁ ⟶ o₃} {jz : o₃ ⟶ o₄} {j : o₁ ⟶ o₂} {z' : o₂ ⟶ o₄}
    {l : o₀ ⟶ o₃} {I : o₀ ⟶ n₁} {S₀ : n₁ ⟶ o₂}
    (n : z ≫ jz ≅ j ≫ z') (γ : l ⟶ χ ≫ z) (γ' : l ⟶ χ' ≫ z) (e : χ ⟶ χ')
    (κ : χ' ≫ j ⟶ I ≫ S₀) (h : γ ≫ e ▷ z = γ') :
    γ ▷ jz ⊗≫ χ ◁ n.hom ⊗≫ (e ▷ j ≫ κ) ▷ z' = γ' ▷ jz ⊗≫ χ' ◁ n.hom ⊗≫ κ ▷ z' := by
  calc
    _ = 𝟙 _ ⊗≫ γ ▷ jz ⊗≫ (χ ◁ n.hom ≫ e ▷ (j ≫ z')) ⊗≫ κ ▷ z' ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
      rw [whisker_exchange, ← h]; bicategory

end ChangeComparison

namespace ActionData

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {N : Type u₂} [Bicategory.{w₂, v₂} N] (A : ActionData MC N)

/-- The action on a comparison precomposed with a whiskered isomorphism. -/
theorem mergeSquare_whiskerRight (a : C) {m₁ m₂ m₂' m₃ : N} {χ χ' : m₁ ⟶ m₂} {t : m₂ ⟶ m₃}
    {q : m₁ ⟶ m₂'} {r : m₂' ⟶ m₃} (e : χ ≅ χ') (κ : χ' ≫ t ≅ q ≫ r) :
    (A.actComp (𝟙 a) (𝟙 a) χ t ≪≫
        A.actHomIso (Iso.refl (𝟙 a ≫ 𝟙 a)) (whiskerRightIso e t ≪≫ κ) ≪≫
        (A.actComp (𝟙 a) (𝟙 a) q r).symm).hom =
      (A.actHomIso (Iso.refl (𝟙 a)) e).hom ▷ A.actHom (𝟙 a) t ≫
        (A.actComp (𝟙 a) (𝟙 a) χ' t ≪≫ A.actHomIso (Iso.refl (𝟙 a ≫ 𝟙 a)) κ ≪≫
          (A.actComp (𝟙 a) (𝟙 a) q r).symm).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  simp only [Category.assoc]
  change _ ≫ A.act.map₂ (((𝟙 (𝟙 a ≫ 𝟙 a)) ×ₘ (e.hom ▷ t ≫ κ.hom))) =
    A.act.map₂ (f := 𝟙 a ×ₘ χ) (g := 𝟙 a ×ₘ χ') (𝟙 (𝟙 a) ×ₘ e.hom) ▷ A.actHom (𝟙 a) t ≫
      (A.actComp (𝟙 a) (𝟙 a) χ' t).hom ≫ A.act.map₂ ((𝟙 (𝟙 a ≫ 𝟙 a)) ×ₘ κ.hom)
  rw [reassoc_of% (A.actComp_hom_naturality_left (𝟙 a) t (𝟙 (𝟙 a)) e.hom),
    ← PrelaxFunctor.map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

end ActionData

end HigherFusion
