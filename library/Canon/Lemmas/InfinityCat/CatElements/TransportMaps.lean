import Canon.Lemmas.InfinityCat.CatElements.Classifier
import Canon.Lemmas.InfinityCat.CatColimits.ElementsRestriction

/-!
# Maps of families of transports

Let `T'` be transports of a restricted diagram along `r : K' ⟶ K` to `q' : X' ⟶ K'` and `T` transports
of the diagram to `q : X ⟶ K`.  A map `g : X' ⟶ X` over `r` that carries the transports of `T'`
to those of `T` carries the map from the elements of `T'` to the one of `T`, up to natural
equivalence over the base.

## Main results

* `InfinityCat.DiagramTransports.areNaturallyEquivalentOver_toFibration_comp`.
-/

universe u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet CoherentNerve
open InfinityCat.LeftStraighten

noncomputable section

namespace InfinityCat.DiagramTransports

variable {K K' X X' : SSet.{u}} {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}
  {r : K' ⟶ K} {q : X ⟶ K} {q' : X' ⟶ K'}
  (T : DiagramTransports p q)
  (T' : DiagramTransports (SSet.uliftFunctor.{u + 1, u}.map r ≫ p) q')
  (g : X' ⟶ X) (hg : g ≫ q = q' ≫ r)
  (h : ∀ {e : SimplexCategoryᵒᵖ} (b : K'.obj e) (c : Idx.{u} e) {d : SimplexCategoryᵒᵖ}
    (x : ((simplexValue (SSet.uliftFunctor.{u + 1, u}.map r ≫ p) b).obj ⟨c⟩).carrier.obj d)
    (I : (out.{u} c.down).obj d), g.app d (T'.map b c x I) = T.map (r.app e b) c x I)

variable {T T'} in
/-- The image of a filling. -/
def Filling.pushforward {e : SimplexCategoryᵒᵖ} (z : T'.Filling e) : T.Filling e where
  element := (elementsPull CatObj.forget r p).app e z.element
  hom := z.hom ≫ g
  hom_proj d v := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hg d) (z.hom.app d v)).trans ?_
    exact (congrArg (r.app d) (z.hom_proj d v)).trans
      (NatTrans.naturality_apply r (TopStages.maxOperator v) z.element.1)
  hom_through d v c hv :=
    (congrArg (g.app d) (z.hom_through d v c hv)).trans
      (h z.element.1 c (catValue z.element c (TopStages.left hv)) (TopStages.right hv))

/-- The map of fillings of a map of transports. -/
def mapFillings : T'.fillings ⟶ T.fillings where
  app _ := ↾fun z : T'.Filling _ => z.pushforward g hg h
  naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun z => Filling.ext
    (NatTrans.naturality_apply (elementsPull CatObj.forget r p) φ (z : T'.Filling _).element)
    (Category.assoc _ _ _)

theorem mapFillings_toElements :
    T.mapFillings T' g hg h ≫ fillings.toElements T =
      fillings.toElements T' ≫ elementsPull CatObj.forget r p :=
  rfl

theorem mapFillings_toTotal :
    T.mapFillings T' g hg h ≫ fillings.toTotal T = fillings.toTotal T' ≫ g :=
  rfl

include hg h in
/-- **A map of transports carries the maps from the elements to one another.** -/
theorem areNaturallyEquivalentOver_toFibration_comp [InnerFibration q] [InnerFibration q'] :
    AreNaturallyEquivalentOver q (T'.toFibration ≫ g)
      (elementsPull CatObj.forget r p ≫ T.toFibration) := by
  have := T.areNaturallyEquivalentOver_toTotal
    (v := T'.fillingsSection ≫ T.mapFillings T' g hg h)
    (w := elementsPull CatObj.forget r p ≫ T.fillingsSection)
    (((Category.assoc _ _ _).trans
      (congrArg (T'.fillingsSection ≫ ·) (T.mapFillings_toElements T' g hg h))).trans
      (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ elementsPull CatObj.forget r p)
        T'.fillingsSection_toElements).trans (Category.id_comp _))).trans
        (((Category.assoc _ _ _).trans
          ((congrArg (elementsPull CatObj.forget r p ≫ ·) T.fillingsSection_toElements).trans
            (Category.comp_id _))).symm)))
  exact this

end InfinityCat.DiagramTransports
