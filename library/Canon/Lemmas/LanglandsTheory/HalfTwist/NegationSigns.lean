import Canon.Lemmas.DerivedGeometry.PullbackHomotopyComp
import Canon.Lemmas.LanglandsTheory.HalfTwist.NegationFamily
import Canon.Lemmas.LanglandsTheory.HalfTwist.SignedGerbe

/-!
# The sign of the points with signs

The sign of each morphism is a map from the dg points of the de Rham prestack of the points with
signs to the nerve of the signs.  Minus one of the identity there goes to `-1` of the gerbe, and
along its homotopy of dg points the sign changes by the crossing of the interval.

## Main definitions and results

* `LanglandsTheory.gerbeNegBased L`, `LanglandsTheory.signedNeg X`: the transformations of minus one.
* `LanglandsTheory.deRhamHomotopy_signedNeg_comp`: their homotopies agree along the map.
* `LanglandsTheory.pointSigns X`, with `LanglandsTheory.signOf_pointSigns_homotopy`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open LanglandsTheory.SignTwist (Signs signOf crossingSigns)

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [CommRing k] (X : ClassicalPrestack k) (L : StackLine X)

/-- Minus one of the gerbe, as a transformation over the algebras. -/
def gerbeNegBased : BasedFunctor.id (squareRootGerbe L).toBasedCategory ⟶
    BasedFunctor.id (squareRootGerbe L).toBasedCategory where
  toNatTrans := (gerbeNeg L).hom
  isHomLift' P := IsHomLift.of_fac' (squareRootGerbe L).p (𝟙 _) _ rfl rfl
    ((X.p.map_id P.point).trans ((Category.id_comp _).trans (Category.id_comp _)).symm)

/-- Minus one of the points with signs, as a transformation over the algebras. -/
def signedNeg : BasedFunctor.id (signedPoints X).toBasedCategory ⟶
    BasedFunctor.id (signedPoints X).toBasedCategory where
  toNatTrans :=
    { app a := (show a.1 ⟶ a.1 from 𝟙 _, (show a.2 ⟶ a.2 from ULift.up.{u} (-1 : ℤˣ)))
      naturality _ _ _ := Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
        (ULift.ext _ _ (mul_comm _ _)) }
  isHomLift' a := IsHomLift.of_fac' (signedPoints X).p (𝟙 _) _ rfl rfl
    ((X.p.map_id a.1).trans ((Category.id_comp _).trans (Category.id_comp _)).symm)

variable {X L}

/-- The points with signs take minus one to minus one. -/
theorem signedToGerbe_map_signedNeg (e : StackLine.Iso (StackLine.trivial X) L)
    (a : (signedPoints X).obj) :
    (signedToGerbe e).map ((signedNeg X).toNatTrans.app a) =
      (gerbeNeg L).hom.app ((signedToGerbe e).obj a) := by
  change (sqrtSection e).map (𝟙 a.1) ≫ signAut (sqrtSectionPoint e a.1) (-1) = _
  exact (congrArg (fun m => m ≫ signAut (sqrtSectionPoint e a.1) (-1))
    ((sqrtSection e).toFunctor.map_id a.1)).trans ((Category.id_comp _).trans (if_neg (by decide)))

/-- The homotopies of the two transformations agree along the map. -/
theorem deRhamHomotopy_signedNeg_comp (e : StackLine.Iso (StackLine.trivial X) L) :
    deRhamHomotopy (signedNeg X) ≫ Prestack.Hom.points (deRhamMap (signedToGerbe e)) =
      Prestack.Hom.points (deRhamMap (signedToGerbe e)) ▷ Δ[1] ≫
        deRhamHomotopy (gerbeNegBased X L) := by
  have hF : InfinityCat.transformationFunctor (signedNeg X).toNatTrans ⋙
      (signedToGerbe e).toFunctor = (𝟭 (Fin 2)).prod (signedToGerbe e).toFunctor ⋙
        InfinityCat.transformationFunctor (gerbeNegBased X L).toNatTrans := by
    refine CategoryTheory.Functor.hext (fun ⟨i, a⟩ => by fin_cases i <;> rfl) ?_
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨t, f⟩
    fin_cases i <;> fin_cases j <;> refine heq_of_eq ?_
    · exact (congrArg (signedToGerbe e).map (Category.id_comp f)).trans (Category.id_comp _).symm
    · exact ((signedToGerbe e).toFunctor.map_comp _ _).trans
        (congrArg (· ≫ (signedToGerbe e).map f) (signedToGerbe_map_signedNeg e a))
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom t) (by decide)
    · exact (congrArg (signedToGerbe e).map (Category.id_comp f)).trans (Category.id_comp _).symm
  ext d ⟨z, t⟩
  refine Subtype.ext (Prod.ext ?_ rfl)
  exact congrArg (Functor.prod' (SimplexCategory.toCat.map (stdSimplex.objEquiv t)).toFunctor
    z.1.1 ⋙ ·) hF

variable (X)

/-- The sign of a morphism of points with signs, as a functor. -/
def signFunctor : (signedPoints X).obj ⥤ Signs.{u} where
  obj _ := SingleObj.star _
  map f := ULift.up.{u + 1} (signOfHom f)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The signs of the chains of points with signs. -/
def chainSigns : nerve (signedPoints X).obj ⟶ nerve Signs.{u} where
  app d := ↾fun c => ((show ComposableArrows (signedPoints X).obj d.unop.len from c) ⋙ signFunctor X :
    ComposableArrows Signs.{u} d.unop.len)
  naturality _ _ _ := rfl

/-- **The signs of the dg points.** -/
def pointSigns : (Prestack.dgPoints (signedPoints X).deRham : SSet.{u + 1}) ⟶ nerve Signs.{u} :=
  classicalPoints (signedPoints X) ≫ chainSigns X

/-- **Along the homotopy of minus one the sign changes by the crossing.** -/
theorem signOf_pointSigns_homotopy {d : SimplexCategoryᵒᵖ}
    (z : (Prestack.dgPoints (signedPoints X).deRham : SSet.{u + 1}).obj d)
    (t : (Δ[1] : SSet.{u + 1}).obj d) (i j : ULift.{u} (Fin (d.unop.len + 1))) (h : i ≤ j) :
    signOf (CoherentNerve.down.{u} _ ⋙ (show ComposableArrows Signs.{u} d.unop.len from
        (pointSigns X).app d ((Prestack.dgPointsHomotopy (deRhamHomotopy (signedNeg X))
          (deRhamHomotopy_proj _)).app d (z, t)))) h =
      signOf (CoherentNerve.down.{u} _ ⋙ (show ComposableArrows Signs.{u} d.unop.len from
        (pointSigns X).app d z)) h *
      signOf (CoherentNerve.down.{u} _ ⋙ (show ComposableArrows Signs.{u} d.unop.len from
        crossingSigns.app d t)) h := by
  let T := (SimplexCategory.toCat.map (stdSimplex.objEquiv t)).toFunctor
  let c : ComposableArrows (signedPoints X).obj d.unop.len :=
    (classicalPoints (signedPoints X)).app d z
  have key : ∀ (p q : Fin 2) (r : p ⟶ q) {a b : (signedPoints X).obj} (f : a ⟶ b),
      signOfHom ((InfinityCat.transformationFunctor (signedNeg X).toNatTrans).map
        (X := (p, a)) (Y := (q, b)) (r, f)) = signOfHom f *
        ULift.down.{u + 1} ((ComposableArrows.mk₁ (X₀ := SingleObj.star _) (X₁ := SingleObj.star _)
          (show (SingleObj.star _ : Signs.{u}) ⟶ SingleObj.star _ from ULift.up (-1))).map r) := by
    intro p q r a b f
    fin_cases p <;> fin_cases q
    · rfl
    · rfl
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom r) (by decide)
    · rfl
  exact key _ _ (T.map ((CoherentNerve.down.{u} d.unop.len).map (homOfLE h)))
    (c.map ((CoherentNerve.down.{u} d.unop.len).map (homOfLE h)))

end LanglandsTheory

end
