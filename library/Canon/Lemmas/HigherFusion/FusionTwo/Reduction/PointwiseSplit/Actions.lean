/-
Split monads under the action of a module 2-category.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ModificationSquares
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.Images

/-!
# Split monads under an action

An action carries a split monad on `m` to one on `c ▷ m`, linear squares to linear squares, and
its associativity and unit squares between these split monads are linear.

* `HigherFusion.ActionData.actDescent`: the split monad on `c ▷ m`.
* `HigherFusion.ActionData.linear_actNat`: the action at a linear square.
* `HigherFusion.ActionData.linear_assocIdNat`, `HigherFusion.ActionData.linear_unitNat`: the
  squares of the associativity and of the unit.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.ActionData

open Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C} {N : Type u₂}
  [Bicategory.{w₂, v₂} N] (A : ActionData MC N) {a c : N} {p : a ⟶ a} {μ : p ≫ p ⟶ p}
  {η : 𝟙 a ⟶ p} {l : a ⟶ c}

/-- The multiplication of the monad under `x ▷ -`. -/
abbrev actMul (x : C) (μ : p ≫ p ⟶ p) :
    A.actHom (𝟙 x) p ≫ A.actHom (𝟙 x) p ⟶ A.actHom (𝟙 x) p :=
  mapMul A.act ((λ_ (𝟙 x)).hom ×ₘ μ : (𝟙 x ×ₘ p : (x, a) ⟶ (x, a)) ≫ (𝟙 x ×ₘ p) ⟶ (𝟙 x ×ₘ p))

/-- The unit of the monad under `x ▷ -`. -/
abbrev actOne (x : C) (η : 𝟙 a ⟶ p) : 𝟙 (A.actObj x a) ⟶ A.actHom (𝟙 x) p :=
  (A.act.mapId (x, a)).inv ≫
    A.act.map₂ (𝟙 (𝟙 x) ×ₘ η : 𝟙 ((x, a) : C × N) ⟶ (𝟙 x ×ₘ p))

/-- A split monad under `x ▷ -`. -/
def actDescent (x : C) (S : Codescent μ η l) :
    Codescent (A.actMul x μ) (A.actOne x η) (A.actHom (𝟙 x) l) :=
  ((Codescent.trivial x).prod S).map A.act

/-- The action of a split monad under `x ▷ -`. -/
theorem actDescent_act (x : C) (S : Codescent μ η l) :
    (A.actDescent x S).act =
      (A.mergeRight x p l).hom ≫ A.act.map₂ (f := 𝟙 x ×ₘ (p ≫ l)) (g := 𝟙 x ×ₘ l)
        (𝟙 (𝟙 x) ×ₘ S.act) := by
  refine ((Codescent.map_act _ A.act).trans ?_)
  simp only [mergeRight, actComp, actHomIso, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, Category.assoc]
  rw [← A.act.map₂_comp]
  congr 2
  refine Prod.ext ?_ ?_
  · change (Codescent.trivial x).act = (λ_ (𝟙 x)).hom ≫ 𝟙 (𝟙 x)
    simp only [Codescent.act, Codescent.trivial]
    bicategory
  · exact (Category.id_comp _).symm

variable {a' c' : N} {p' : a' ⟶ a'} {μ' : p' ≫ p' ⟶ p'} {η' : 𝟙 a' ⟶ p'} {l' : a' ⟶ c'}

/-- The action at a linear square is linear. -/
theorem linear_actNat {x y : C} (f : x ⟶ y) (S : Codescent μ η l) (S' : Codescent μ' η' l')
    {u : a ⟶ a'} {v : c ⟶ c'} {π : p ≫ u ≅ u ≫ p'} {σ : l ≫ v ≅ u ≫ l'}
    (h : IsLinearSquare S.act S'.act π σ) :
    IsLinearSquare (A.actDescent x S).act (A.actDescent y S').act (A.actNat (idNat f).symm π)
      (A.actNat (idNat f).symm σ) := by
  rw [actDescent, actDescent, Codescent.map_act, Codescent.map_act]
  exact ((linear_trivial f).prod h).map A.act

/-- The square of the associativity at two identities is linear. -/
theorem linear_assocIdNat (x y : C) (S : Codescent μ η l) :
    IsLinearSquare (A.actDescent (MC.tensorObj x y) S).act (A.actDescent x (A.actDescent y S)).act
      (A.assocIdNat x y p) (A.assocIdNat x y l) := by
  have h : LegsComm (sqVPaste (A.assocIdNat x y p) (A.assocIdNat x y l))
      (A.assocIdNat x y (p ≫ l)) (A.mergeRight (MC.tensorObj x y) p l).hom
      (A.mergeRight₂ x y p l).hom := A.assocIdNat_comp x y p l
  have h' := h.comp (A.assocIdNat_legsComm x y S.act)
  rw [actDescent_act, actDescent_act, actDescent_act]
  have e : (A.mergeRight₂ x y p l).hom ≫
      A.act.map₂ (f := 𝟙 x ×ₘ A.actHom (𝟙 y) (p ≫ l)) (g := 𝟙 x ×ₘ A.actHom (𝟙 y) l)
        (𝟙 (𝟙 x) ×ₘ A.act.map₂ (f := 𝟙 y ×ₘ (p ≫ l)) (g := 𝟙 y ×ₘ l) (𝟙 (𝟙 y) ×ₘ S.act)) =
      (A.mergeRight x (A.actHom (𝟙 y) p) (A.actHom (𝟙 y) l)).hom ≫
        A.act.map₂ (f := 𝟙 x ×ₘ (A.actHom (𝟙 y) p ≫ A.actHom (𝟙 y) l))
          (g := 𝟙 x ×ₘ A.actHom (𝟙 y) l) (𝟙 (𝟙 x) ×ₘ
          ((A.mergeRight y p l).hom ≫
            A.act.map₂ (f := 𝟙 y ×ₘ (p ≫ l)) (g := 𝟙 y ×ₘ l) (𝟙 (𝟙 y) ×ₘ S.act))) := by
    simp only [mergeRight₂, actHomIso, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc]
    rw [← A.act.map₂_comp]
    congr 2
    exact Prod.ext (Category.comp_id _) rfl
  rw [e] at h'
  exact h'

/-- The square of the unit is linear. -/
theorem linear_unitNat (S : Codescent μ η l) :
    IsLinearSquare (A.actDescent MC.tensorUnit.unit S).act S.act (A.unitNat p) (A.unitNat l) := by
  have h : LegsComm (sqVPaste (A.unitNat p) (A.unitNat l)) (A.unitNat (p ≫ l))
      (A.mergeRight MC.tensorUnit.unit p l).hom (𝟙 (p ≫ l)) := by
    unfold LegsComm
    rw [A.unitNat_comp, whiskerLeft_id, Category.comp_id]
  have h₂ : LegsComm (A.unitNat (p ≫ l)) (A.unitNat l)
      (A.act.map₂ (f := 𝟙 MC.tensorUnit.unit ×ₘ (p ≫ l)) (g := 𝟙 MC.tensorUnit.unit ×ₘ l)
        (𝟙 (𝟙 MC.tensorUnit.unit) ×ₘ S.act)) S.act :=
    A.unit.hom.naturality_naturality S.act
  have h' := h.comp h₂
  rw [Category.id_comp] at h'
  rw [actDescent_act]
  exact h'

end HigherFusion.ActionData
