import Canon.Bridge.Proofs.InfinityCat.Dualisable.MappingSpectrumIndCompletion
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.Proofs.ProductFibrations
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.FreeCocompletion
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.FreeCocompletionInvariance

/-!
# The free cocompletion of a category times its opposite

Let `D` be a small infinity-category with mapping space functor `F`.  The functors `F(d, -)`
exhibit `Fun(D, Spaces)` as the free cocompletion of `Dᵒᵖ`, and the functors
`(c, c') ↦ F(d', c) × F(c', d)` exhibit `Fun(D, Fun(Dᵒᵖ, Spaces))` as the free cocompletion of
`D × Dᵒᵖ`.

## Main results

* `InfinityCat.isFreeCocompletion_curry_braiding`
* `InfinityCat.isFreeCocompletion_curry_product`
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet
open InfinityFoundations (IsClassifiedBySpaces IsYonedaEmbedding adjointFunctor)
open Supplements (IsFreeCocompletion)
open MonoidalClosed (curry uncurry pre)

noncomputable section

namespace InfinityCat

/-- A mapping space functor of `A`, with the opposite of `A` replaced by an isomorphic `B`,
exhibits the functors on `B` as the free cocompletion of `A`. -/
theorem isFreeCocompletion_curry {A B : SSet.{w + 1}} [Quasicategory A] [∀ n, Small.{w} (A.obj n)]
    (θ : A.op ≅ B) {G : B ⊗ A ⟶ kanComplexNerve.{w}}
    (hG : IsClassifiedBySpaces A.twistedDiagonal (θ.hom ▷ A ≫ G)) :
    IsFreeCocompletion.{w} (curry G) := by
  have : Quasicategory A.op := JoyalHorn.quasicategory_op
  have : Quasicategory B := quasicategory_of_iso θ
  let j : A ⟶ presheaves.{w} A := curry (θ.hom ▷ A ≫ G)
  have hj : IsYonedaEmbedding j := by
    rw [IsYonedaEmbedding, adjointFunctor, InfinityFoundations.evaluation,
      MonoidalClosed.whiskerLeft_curry_ihom_ev_app]
    exact hG
  have h := (Supplements.isFreeCocompletion_of_isYonedaEmbedding hj).comp_right
    (CatTransfer.isEquivalence_pre (isEquivalence_of_isIso θ.inv) kanComplexNerve.{w})
  refine cast (congrArg _ ?_) h
  refine (MonoidalClosed.curry_pre_app _ _).trans (congrArg curry ?_)
  rw [← comp_whiskerRight_assoc, θ.inv_hom_id, id_whiskerRight, Category.id_comp]

variable {D : SSet.{w + 1}} [Quasicategory D] [∀ n, Small.{w} (D.obj n)]
  {F : D.op ⊗ D ⟶ kanComplexNerve.{w}}

/-- The functors `F(d, -)` are a free cocompletion of the opposite category. -/
theorem isFreeCocompletion_curry_braiding (hF : IsClassifiedBySpaces D.twistedDiagonal F) :
    IsFreeCocompletion.{w} (curry ((β_ D D.op).hom ≫ F)) := by
  have : Quasicategory D.op := JoyalHorn.quasicategory_op
  have : Quasicategory D.op.op := JoyalHorn.quasicategory_op
  have : ∀ n, Small.{w} (D.op.obj n) := fun n => small_map (SSet.opObjEquiv (X := D) (n := n))
  refine isFreeCocompletion_curry (opFunctorCompOpFunctorIso.app D) ?_
  have h := hF.of_iso (TwistedArrow.flipIso D) _ flipIso_hom_twistedDiagonal
  rwa [Iso.trans_hom, Category.assoc, tensorIso_hom, Iso.refl_hom, tensorHom_id] at h

/-- The exchange `((c, c'), (d, d')) ↦ ((d', c), (c', d))`. -/
def exchangeIso (D : SSet.{w}) : (D ⊗ D.op) ⊗ D ⊗ D.op ≅ (D.op ⊗ D) ⊗ D.op ⊗ D where
  hom := lift (lift (snd _ _ ≫ snd _ _) (fst _ _ ≫ fst _ _))
    (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ fst _ _))
  inv := lift (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ fst _ _))
    (lift (snd _ _ ≫ snd _ _) (fst _ _ ≫ fst _ _))
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

/-- The functors `(c, c') ↦ F(d', c) × F(c', d)` are a free cocompletion of the category times its
opposite. -/
theorem isFreeCocompletion_curry_product (hF : IsClassifiedBySpaces D.twistedDiagonal F) :
    IsFreeCocompletion.{w} (curry (curry
      (lift (lift (snd _ _ ≫ snd _ _ ≫ snd _ _) (snd _ _ ≫ fst _ _) ≫ F)
        (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _) ≫ F) ≫ SpacesProduct.map)) :
      D ⊗ D.op ⟶ (ihom D).obj ((ihom D.op).obj kanComplexNerve.{w})) := by
  have : Quasicategory D.op := JoyalHorn.quasicategory_op
  have : Quasicategory (D ⊗ D.op).op := JoyalHorn.quasicategory_op
  have : ∀ n, Small.{w} (D.op.obj n) := fun n => small_map (SSet.opObjEquiv (X := D) (n := n))
  have : ∀ n, Small.{w} ((D ⊗ D.op).obj n) := fun n =>
    inferInstanceAs (Small.{w} (D.obj n × D.op.obj n))
  let o : (D ⊗ D.op).op ≅ D.op ⊗ D.op.op := Iso.refl _
  let θ : (D ⊗ D.op).op ≅ D ⊗ D.op :=
    o ≪≫ β_ _ _ ≪≫ (opFunctorCompOpFunctorIso.app D ⊗ᵢ Iso.refl _)
  let s : edgewiseSubdivision.obj (D ⊗ D.op) ≅
    edgewiseSubdivision.obj D ⊗ edgewiseSubdivision.obj D.op := Iso.refl _
  let G : (D ⊗ D.op) ⊗ D ⊗ D.op ⟶ kanComplexNerve.{w} :=
    (exchangeIso D).hom ≫ (F ⊗ₘ F) ≫ SpacesProduct.map
  have h := isFreeCocompletion_curry θ (G := G) (by
    have h := (hF.tensorHom hF).of_iso (p' := (D ⊗ D.op).twistedDiagonal)
      (s ≪≫ β_ _ _ ≪≫ (TwistedArrow.flipIso D ⊗ᵢ Iso.refl _))
      ((θ ⊗ᵢ Iso.refl _) ≪≫ exchangeIso D) ?_
    · rwa [Iso.trans_hom, Category.assoc, tensorIso_hom, Iso.refl_hom, tensorHom_id] at h
    · refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
        (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · ext d x
        exact ConcreteCategory.congr_hom (congr_app (TwistedArrow.flipIso_hom_source D) d) x.2
      · ext d x
        exact ConcreteCategory.congr_hom (congr_app (TwistedArrow.flipIso_hom_target D) d) x.2
      · ext d x
        rfl
      · ext d x
        rfl)
  refine cast (congrArg _ ?_) (h.comp_right
    (isEquivalence_of_isIso (curryFunctorsIso D D.op kanComplexNerve.{w}).hom))
  refine MonoidalClosed.uncurry_injective (MonoidalClosed.uncurry_injective ?_)
  refine (uncurry_uncurry_comp_curryFunctors _).trans ?_
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  rfl

end InfinityCat
