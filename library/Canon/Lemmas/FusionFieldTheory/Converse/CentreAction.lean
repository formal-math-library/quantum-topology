/-
The half-braiding of the centre on a tensor category as a module over its enveloping product.
-/
import Canon.Lemmas.Center.LaxHalfBraiding
import Canon.Lemmas.TensorCat.Dual.Evaluation
import Canon.Lemmas.TensorCat.TCSep.ActCenter
import Canon.Lemmas.TensorCat.TCSep.CenterLift

/-!
# The centre acting on the evaluation

* `FusionFieldTheory.exchange_comp`: exchanging two composite actions.
* `FusionFieldTheory.δₗ_actCenter_evaluation`: on the two-sided module category `C` the
  half-braiding of `X ⊠ 𝟙` moves `X` past `c` in `(c ⊗ m) ⊗ d`.
-/

namespace FusionFieldTheory

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat TensorCat.FinTensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe w

section Exchange

variable {A : Type*} [Category A] [MonoidalCategory A] {M : Type*} [Category M]
  [MonoidalLeftAction A M]

/-- A morphism `p ⊗ q ⟶ q ⊗ p` that factors through a morphism `pq ⟶ qp` exchanges the action of
`p` and of `q` as that morphism does, when both composite actions are read off `pq` and `qp`. -/
theorem exchange_comp {p q pq qp : A} (m₁ : p ⊗ q ⟶ pq) (F : pq ⟶ qp) (d₂ : qp ⟶ q ⊗ p)
    (m₂ : q ⊗ p ⟶ qp) (hdm : d₂ ≫ m₂ = 𝟙 qp) {m n n' o o' r r' : M} (u : q ⊙ₗ m ⟶ n)
    (v : p ⊙ₗ n ⟶ o) (u' : p ⊙ₗ m ⟶ n') (v' : q ⊙ₗ n' ⟶ o') (i₁ : pq ⊙ₗ m ⟶ r)
    (i₂ : qp ⊙ₗ m ⟶ r') (a₁ : r ⟶ o) (a₂ : r' ⟶ o') (fF : r ⟶ r') (X : o ⟶ o')
    (h₁ : (αₗ p q m).hom ≫ p ⊴ₗ u ≫ v = m₁ ⊵ₗ m ≫ i₁ ≫ a₁)
    (h₂ : (αₗ q p m).hom ≫ q ⊴ₗ u' ≫ v' = m₂ ⊵ₗ m ≫ i₂ ≫ a₂)
    (hF : F ⊵ₗ m ≫ i₂ = i₁ ≫ fF) (hX : fF ≫ a₂ = a₁ ≫ X) :
    ((αₗ p q m).inv ≫ (m₁ ≫ F ≫ d₂) ⊵ₗ m ≫ (αₗ q p m).hom) ≫ q ⊴ₗ u' ≫ v' =
      p ⊴ₗ u ≫ v ≫ X := by
  have h : (αₗ p q m).inv ≫ m₁ ⊵ₗ m ≫ i₁ ≫ a₁ = p ⊴ₗ u ≫ v := by
    rw [← h₁, Iso.inv_hom_id_assoc]
  have h' : d₂ ⊵ₗ m ≫ m₂ ⊵ₗ m = 𝟙 (qp ⊙ₗ m) := by
    rw [← MonoidalLeftAction.comp_actionHomLeft, hdm, MonoidalLeftAction.id_actionHomLeft]
  simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
  rw [h₂, reassoc_of% h', reassoc_of% hF, hX]
  rw [← reassoc_of% h]

end Exchange

variable {k : Type w} [Field k] {C E : FinTensorCat.{w, w, w + 1} k} (P : Product C C.mop E)

/-- On the two-sided module category `C` the half-braiding of `X ⊠ 𝟙` moves `X` past `c` in
`(c ⊗ m) ⊗ d`. -/
theorem δₗ_actCenter_evaluation (X : DrinfeldCenter C.carrier) (c : C.carrier)
    (d : C.mop.carrier) (m : P.evaluation.carrier) :
    δₗ (P.evaluation.actCenter.obj (P.centerLift.obj X)).toFunctor (P.functor.obj (c, d)) m ≫
      P.functor.obj (c, d) ⊴ₗ
          (P.evaluationIso ((DrinfeldCenter.forget C.carrier).obj X, 𝟙_ C.mop.carrier) m).hom ≫
        (P.evaluationIso (c, d)
          (((DrinfeldCenter.forget C.carrier).obj X ⊗ (m : C.carrier)) ⊗
            𝟙_ C.carrier : C.carrier)).hom =
    P.functor.obj ((DrinfeldCenter.forget C.carrier).obj X, 𝟙_ C.mop.carrier) ⊴ₗ
        (P.evaluationIso (c, d) m).hom ≫
      (P.evaluationIso ((DrinfeldCenter.forget C.carrier).obj X, 𝟙_ C.mop.carrier)
          ((c ⊗ (m : C.carrier)) ⊗ d.unmop : C.carrier)).hom ≫
        (((α_ ((DrinfeldCenter.forget C.carrier).obj X) (c ⊗ (m : C.carrier)) d.unmop).inv ≫
            (α_ ((DrinfeldCenter.forget C.carrier).obj X) c (m : C.carrier)).inv ▷ d.unmop ≫
              ((DrinfeldCenter.halfBraiding X c).hom ▷ (m : C.carrier)) ▷ d.unmop ≫
                (α_ c ((DrinfeldCenter.forget C.carrier).obj X) (m : C.carrier)).hom ▷
                  d.unmop) ▷ 𝟙_ C.carrier ≫
          (ρ_ _).hom ≫ (c ◁ (ρ_ _).inv) ▷ d.unmop :
        ((DrinfeldCenter.forget C.carrier).obj X ⊗ ((c ⊗ (m : C.carrier)) ⊗ d.unmop)) ⊗
          𝟙_ C.carrier ⟶ _) := by
  have hβ : (DrinfeldCenter.halfBraiding (P.centerLift.obj X) (P.functor.obj (c, d))).hom = _ :=
    P.centerLiftBraiding_β_hom X c d
  rw [δₗ_actCenter, hβ]
  refine exchange_comp _ _ _ _ (Functor.Monoidal.δ_μ P.functor _ _) _ _ _ _ _ _ _ _ _ _
    (P.evaluationIso_associativity
      ((DrinfeldCenter.forget C.carrier).obj X, 𝟙_ C.mop.carrier) (c, d) m)
    (P.evaluationIso_associativity (c, d)
      ((DrinfeldCenter.forget C.carrier).obj X, 𝟙_ C.mop.carrier) m)
    (P.evaluationIso_naturality_left _ m) ?_
  dsimp
  rw [show ((λ_ d).hom ≫ (ρ_ d).inv).unmop = (ρ_ d.unmop).hom ≫ (λ_ d.unmop).inv from rfl]
  monoidal

end FusionFieldTheory
