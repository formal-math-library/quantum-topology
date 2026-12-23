import Canon.Lemmas.InfinityCat.LinearFunctors.AlgebraLetters
import Canon.Lemmas.InfinityCat.LinearFunctors.Gamma

/-!
# The part of a family over `LM^⊗` over the interval

The functor `γ : Δᵒᵖ × [1] ⥤ LM^⊗` is a family of arrows of `LM^⊗`, the morphisms that forget the
module.  For a map `q : M ⟶ LM^⊗` the part of `M` over the cylinder `Δ¹ × N(Δᵒᵖ)` is the pullback of
`M` along `γ`, and the part over its end `1` is that of the algebra part of `M`.

## Main definitions and results

* `InfinityCat.LinearFunctors.gammaArrows`: the family of arrows.
* `InfinityCat.LinearFunctors.isPullback_cylinder`: the part over the cylinder.
* `InfinityCat.LinearFunctors.isPullback_last`: the part over its end.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)

noncomputable section

attribute [local instance] uliftCategory

namespace InfinityCat.LinearFunctors

/-- The nerve of `Δᵒᵖ × [1]`, lifted to a larger universe in two ways. -/
def deltaOpArrowUp : deltaOpArrowNerve.{u} ≅ nerve (ULift.{u} (SimplexCategoryᵒᵖ × Fin 2)) where
  hom := { app := fun _ => ↾fun x => x ⋙ AsSmall.down ⋙ ULift.upFunctor }
  inv := { app := fun _ => ↾fun x => x ⋙ ULift.downFunctor ⋙ AsSmall.up }

theorem deltaOpArrowUp_lmGamma :
    deltaOpArrowUp.{u}.hom ≫ nerveMap lmGamma = lcutGammaNerve ≫ lmNerveIso.hom :=
  rfl

/-- The product of `N(Δᵒᵖ)` with the interval is the nerve of the product. -/
instance isIso_intervalTimesDeltaOp : IsIso intervalTimesDeltaOp.{u} := by
  let f : deltaOpArrowNerve.{u} ⟶ Δ[1] ⊗ nerve (AsSmall.{u} SimplexCategoryᵒᵖ) :=
    { app := fun n => ↾fun x => (stdSimplex.objEquiv.symm (SimplexCategory.mkHom
        ⟨fun i => (AsSmall.down.obj (x.obj i)).2, fun i j h =>
          leOfHom (AsSmall.down.map (x.map (homOfLE h))).2⟩),
        x ⋙ AsSmall.down ⋙ CategoryTheory.Prod.fst _ _ ⋙ AsSmall.up) }
  refine ⟨f, ?_, rfl⟩
  ext n x
  · exact SSet.stdSimplex.ext _ _ fun _ => rfl
  · rfl

/-- The two forms of `N(Δᵒᵖ)` are isomorphic. -/
instance isIso_asSmallDown : IsIso asSmallDown.{u} :=
  ⟨{ app := fun _ => ↾fun x => x.down ⋙ AsSmall.up }, rfl, rfl⟩

/-- The morphisms of `LM^⊗` that forget the module, as a family of arrows over `N(Δᵒᵖ)`. -/
def gammaArrows : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶
    (ihom (Δ[1] : SSet.{u})).obj (nerve (ULift.{u} LM)) :=
  curry (intervalTimesDeltaOp ≫ lcutGammaNerve ≫ lmNerveIso.hom)

theorem uncurry_gammaArrows : uncurry gammaArrows.{u} =
    (intervalTimesDeltaOp ≫ deltaOpArrowUp.hom) ≫ nerveMap lmGamma :=
  MonoidalClosed.uncurry_curry _

theorem gammaArrows_eq : gammaArrows.{u} = curry (intervalTimesDeltaOp ≫ lcutGammaNerve) ≫
    (ihom (Δ[1] : SSet.{u})).map lmNerveIso.hom := by
  rw [← MonoidalClosed.curry_natural_right, Category.assoc, gammaArrows]

/-- These morphisms end in the cuts. -/
theorem gammaArrows_arrowEnd : gammaArrows.{u} ≫ arrowEnd _ 1 =
    (asSmallDown ≫ cutNerve ≫ assToLM) ≫ lmNerveIso.hom := by
  rw [← curry_lcutGammaNerve_arrowEnd, Category.assoc, ← map_arrowEnd, gammaArrows_eq,
    Category.assoc]

variable {M : SSet.{u}} (q : M ⟶ lmNerve.{u})

/-- The part over the cylinder is the pullback along `γ`. -/
theorem isPullback_cylinder : IsPullback (pullback.fst (q ≫ lmNerveIso.hom) (uncurry gammaArrows))
    (pullback.snd (q ≫ lmNerveIso.hom) (uncurry gammaArrows) ≫
      intervalTimesDeltaOp ≫ deltaOpArrowUp.hom) (q ≫ lmNerveIso.hom) (nerveMap lmGamma) :=
  (IsPullback.of_hasPullback (q ≫ lmNerveIso.hom) (uncurry gammaArrows)).of_iso (Iso.refl _)
    (Iso.refl _) (asIso intervalTimesDeltaOp ≪≫ deltaOpArrowUp) (Iso.refl _) (by simp) (by simp)
    (by simp) (by simp [uncurry_gammaArrows])

/-- The part over the end of the cylinder is that over the cuts. -/
theorem isPullback_gammaArrows_end :
    IsPullback (pullback.fst (q ≫ lmNerveIso.hom) (gammaArrows ≫ arrowEnd _ 1)) (pullback.snd _ _) q
      ((asSmallDown ≫ cutNerve) ≫ assToLM) :=
  (IsPullback.of_hasPullback (q ≫ lmNerveIso.hom) (gammaArrows ≫ arrowEnd _ 1)).of_iso (Iso.refl _)
    (Iso.refl _) (Iso.refl _) lmNerveIso.symm (by simp) (by simp) (by simp)
    (by simp [gammaArrows_arrowEnd])

/-- The part over the end of the cylinder lies in the algebra part. -/
def lastToAlgebra :
    pullback (q ≫ lmNerveIso.hom) (gammaArrows ≫ arrowEnd _ 1) ⟶ lmAlgebraPart q :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ asSmallDown ≫ cutNerve) (by
    rw [(isPullback_gammaArrows_end q).w]
    simp only [Category.assoc])

theorem lastToAlgebra_fst : lastToAlgebra q ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

theorem isPullback_lastToAlgebra : IsPullback (lastToAlgebra q) (pullback.snd _ _)
    (lmAlgebraProj q) (asSmallDown ≫ cutNerve) :=
  IsPullback.of_right (by
    rw [lastToAlgebra_fst]
    exact isPullback_gammaArrows_end q) (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback q assToLM)

/-- It is the pullback of the algebra part along `γ`. -/
theorem isPullback_last : IsPullback (lastToAlgebra q)
    (pullback.snd (q ≫ lmNerveIso.hom) (gammaArrows ≫ arrowEnd _ 1) ≫
      deltaOpArrowEnd 1 ≫ deltaOpArrowUp.hom)
    (pullback.fst q assToLM ≫ q ≫ lmNerveIso.hom) (nerveMap lmGamma) :=
  ((isPullback_lastToAlgebra q).paste_vert isPullback_deltaOpArrowEnd.flip).of_iso (Iso.refl _)
    (Iso.refl _) deltaOpArrowUp lmNerveIso (by simp) (by simp)
    (by rw [← pullback.condition]; simp) deltaOpArrowUp_lmGamma.symm

end InfinityCat.LinearFunctors
