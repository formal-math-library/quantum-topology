import Canon.Lemmas.BordismPresentation.Presentation.Category.ConjugateCounit
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.Sections

/-!
# Split monads and the right adjoints of their free 1-morphisms

A split monad splits through every right adjoint of its free 1-morphism.

* `HigherFusion.Reduction.Codescent.adjunction`: the adjunction of a split monad.
* `HigherFusion.Reduction.Codescent.congrRight`: the splitting with an isomorphic right adjoint.
* `HigherFusion.Reduction.Codescent.inv_ψ`: the identification with the monad is given by the action
  and the unit of the adjunction.
-/

universe w v u

open CategoryTheory Bicategory

namespace HigherFusion.Reduction.Codescent

variable {D : Type u} [Bicategory.{w, v} D] {a c : D} {l : a ⟶ c} {p : a ⟶ a} {μ : p ≫ p ⟶ p}
  {η : 𝟙 a ⟶ p} (S : Codescent μ η l)

/-- The adjunction of a split monad. -/
def adjunction (h : p ◁ η ≫ μ = (ρ_ p).hom) : Bicategory.Adjunction l S.r where
  unit := η ≫ S.ψ.inv
  counit := S.ε
  left_triangle := S.left_triangle
  right_triangle := S.right_triangle h

section

variable {g : c ⟶ a} (e : S.r ≅ g)

/-- A split monad with an isomorphic forgetful 1-morphism. -/
def congrRight : Codescent μ η l where
  r := g
  ε := e.inv ▷ l ≫ S.ε
  s := S.s ≫ e.hom ▷ l
  ψ := whiskerLeftIso l e.symm ≪≫ S.ψ
  s_ε := by simp [S.s_ε]
  one_ψ := by
    refine Eq.trans ?_ S.one_ψ
    simp
  mul_ψ := by
    calc _ = 𝟙 _ ⊗≫ l ◁ e.inv ▷ (l ≫ g) ⊗≫ l ◁ (S.ε ▷ g ≫ 𝟙 c ◁ e.inv) ⊗≫ S.ψ.hom := by
          simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
          bicategory
      _ = (l ◁ e.inv) ▷ (l ≫ g) ≫ (l ≫ S.r) ◁ l ◁ e.inv ≫ ((α_ l S.r (l ≫ S.r)).hom ≫
          l ◁ (α_ S.r l S.r).inv ≫ l ◁ S.ε ▷ S.r ≫ l ◁ (λ_ S.r).hom ≫ S.ψ.hom) := by
          rw [← whisker_exchange]
          bicategory
      _ = _ := by
          rw [S.mul_ψ, whisker_exchange_assoc]
          simp

theorem congrRight_act : (S.congrRight e).act = S.act := by
  simp [act, congrRight]

end

section

variable (A : Bicategory.Adjunction l S.r) (hA : A.counit = S.ε)

include hA

/-- The identification with the monad is given by the action and the unit of the adjunction. -/
theorem inv_ψ : (ρ_ p).inv ≫ p ◁ A.unit ≫ (α_ p l S.r).inv ≫ S.act ▷ S.r = S.ψ.inv := by
  calc _ = 𝟙 _ ⊗≫ (p ◁ A.unit ≫ S.ψ.inv ▷ (l ≫ S.r)) ⊗≫ l ◁ A.counit ▷ S.r ⊗≫ 𝟙 _ := by
        rw [act, hA]; bicategory
    _ = 𝟙 _ ⊗≫ S.ψ.inv ▷ 𝟙 a ⊗≫ l ◁ rightZigzag A.unit A.counit ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, rightZigzag]; bicategory
    _ = _ := by rw [A.right_triangle]; bicategory

/-- The identification with the monad carries the unit of the adjunction to that of the monad. -/
theorem unit_ψ : A.unit ≫ S.ψ.hom = η := by
  rw [← Iso.eq_comp_inv, ← S.inv_ψ A hA]
  calc A.unit = 𝟙 _ ⊗≫ A.unit ⊗≫ (λ_ l).hom ▷ S.r := by bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 a ◁ A.unit ≫ η ▷ (l ≫ S.r)) ⊗≫ S.act ▷ S.r := by
        rw [← S.act_one]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

end

end HigherFusion.Reduction.Codescent
