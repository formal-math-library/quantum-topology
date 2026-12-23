/-
The evaluation and coevaluation bimodule categories are simply transitive in each factor.
-/
import Canon.Lemmas.TensorCat.Dual.Evaluation

/-!
# The standard pairings are simply transitive in each factor

On the unit object of `C`, each factor of `Cᵐᵒᵖ ⊠ C` acts simply transitively in the
coevaluation bimodule category, and each factor of `C ⊠ Cᵐᵒᵖ` in the evaluation one.

* `FusionFieldTheory.Dualizable.exists_coevaluation_transitive`: the coevaluation.
* `FusionFieldTheory.Dualizable.exists_evaluation_transitive`: the evaluation.
-/

namespace FusionFieldTheory.Dualizable

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k] {C E : FinTensorCat.{w, w, w + 1} k}

set_option backward.isDefEq.respectTransparency false in
/-- Some object of the coevaluation is simply transitively acted on by each factor. -/
theorem exists_coevaluation_transitive (T : FinTensorCat.Product C.mop C E) :
    ∃ m : T.coevaluation.carrier,
      ((Functor.curry.obj T.functor).flip.obj (𝟙_ C.carrier) ⋙
        MonoidalRightAction.actionLeft E.carrier m).IsEquivalence ∧
      ((Functor.curry.obj T.functor).obj (𝟙_ C.mop.carrier) ⋙
        MonoidalRightAction.actionLeft E.carrier m).IsEquivalence := by
  let o : T.coevaluation.carrier := 𝟙_ C.carrier
  let F₁ := (Functor.curry.obj T.functor).flip.obj (𝟙_ C.carrier) ⋙
    MonoidalRightAction.actionLeft E.carrier o
  let F₂ := (Functor.curry.obj T.functor).obj (𝟙_ C.mop.carrier) ⋙
    MonoidalRightAction.actionLeft E.carrier o
  let i₁ : (mopEquiv C.carrier).inverse ≅ F₁ :=
    .symm <| NatIso.ofComponents (fun d => T.coevaluationIso o (d, 𝟙_ C.carrier) ≪≫
      ρ_ (d.unmop ⊗ 𝟙_ C.carrier) ≪≫ ρ_ d.unmop) fun {d d'} f => by
      have h := T.coevaluationIso_naturality_right o (Prod.mkHom f (𝟙 (𝟙_ C.carrier)))
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)).trans
        ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm))
      refine congrArg ((T.coevaluationIso o (d, 𝟙_ C.carrier)).hom ≫ ·) ?_
      change (f.unmop ▷ 𝟙_ C.carrier ⊗ₘ 𝟙 (𝟙_ C.carrier)) ≫ (ρ_ _).hom ≫ (ρ_ _).hom =
        ((ρ_ _).hom ≫ (ρ_ _).hom) ≫ f.unmop
      simp
  let i₂ : 𝟭 C.carrier ≅ F₂ :=
    .symm <| NatIso.ofComponents (fun c => T.coevaluationIso o (𝟙_ C.mop.carrier, c) ≪≫
      whiskerRightIso (λ_ (𝟙_ C.carrier)) c ≪≫ λ_ c) fun {c c'} f => by
      have h := T.coevaluationIso_naturality_right o (Prod.mkHom (𝟙 (𝟙_ C.mop.carrier)) f)
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)).trans
        ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm))
      refine congrArg ((T.coevaluationIso o (𝟙_ C.mop.carrier, c)).hom ≫ ·) ?_
      change (𝟙 (𝟙_ C.carrier) ▷ 𝟙_ C.carrier ⊗ₘ f) ≫
        (λ_ (𝟙_ C.carrier)).hom ▷ c' ≫ (λ_ c').hom =
          ((λ_ (𝟙_ C.carrier)).hom ▷ c ≫ (λ_ c).hom) ≫ f
      simp [tensorHom_def']
  exact ⟨o, Functor.isEquivalence_of_iso i₁, Functor.isEquivalence_of_iso i₂⟩

set_option backward.isDefEq.respectTransparency false in
/-- Some object of the evaluation is simply transitively acted on by each factor. -/
theorem exists_evaluation_transitive (T : FinTensorCat.Product C C.mop E) :
    ∃ n : T.evaluation.carrier,
      ((Functor.curry.obj T.functor).flip.obj (𝟙_ C.mop.carrier) ⋙
        MonoidalLeftAction.actionRight E.carrier n).IsEquivalence ∧
      ((Functor.curry.obj T.functor).obj (𝟙_ C.carrier) ⋙
        MonoidalLeftAction.actionRight E.carrier n).IsEquivalence := by
  let o : T.evaluation.carrier := 𝟙_ C.carrier
  let F₁ := (Functor.curry.obj T.functor).flip.obj (𝟙_ C.mop.carrier) ⋙
    MonoidalLeftAction.actionRight E.carrier o
  let F₂ := (Functor.curry.obj T.functor).obj (𝟙_ C.carrier) ⋙
    MonoidalLeftAction.actionRight E.carrier o
  let i₁ : 𝟭 C.carrier ≅ F₁ :=
    .symm <| NatIso.ofComponents (fun c => T.evaluationIso (c, 𝟙_ C.mop.carrier) o ≪≫
      ρ_ (c ⊗ 𝟙_ C.carrier) ≪≫ ρ_ c) fun {c c'} f => by
      have h := T.evaluationIso_naturality_left (Prod.mkHom f (𝟙 (𝟙_ C.mop.carrier))) o
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)).trans
        ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm))
      refine congrArg ((T.evaluationIso (c, 𝟙_ C.mop.carrier) o).hom ≫ ·) ?_
      change (f ▷ 𝟙_ C.carrier ⊗ₘ 𝟙 (𝟙_ C.carrier)) ≫ (ρ_ _).hom ≫ (ρ_ _).hom =
        ((ρ_ _).hom ≫ (ρ_ _).hom) ≫ f
      simp
  let i₂ : (mopEquiv C.carrier).inverse ≅ F₂ :=
    .symm <| NatIso.ofComponents (fun d => T.evaluationIso (𝟙_ C.carrier, d) o ≪≫
      whiskerRightIso (λ_ (𝟙_ C.carrier)) d.unmop ≪≫ λ_ d.unmop) fun {d d'} f => by
      have h := T.evaluationIso_naturality_left (Prod.mkHom (𝟙 (𝟙_ C.carrier)) f) o
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)).trans
        ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm))
      refine congrArg ((T.evaluationIso (𝟙_ C.carrier, d) o).hom ≫ ·) ?_
      change (𝟙 (𝟙_ C.carrier) ▷ 𝟙_ C.carrier ⊗ₘ f.unmop) ≫
        (λ_ (𝟙_ C.carrier)).hom ▷ d'.unmop ≫ (λ_ d'.unmop).hom =
          ((λ_ (𝟙_ C.carrier)).hom ▷ d.unmop ≫ (λ_ d.unmop).hom) ≫ f.unmop
      simp [tensorHom_def']
  exact ⟨o, Functor.isEquivalence_of_iso i₁, Functor.isEquivalence_of_iso i₂⟩

end FusionFieldTheory.Dualizable
