import Canon.Lemmas.InfinityCat.CatColimits.ElementsRestriction
import Canon.Lemmas.InfinityCat.CatElements.Classifier

/-!
# The fibration of a restricted diagram

A family of transports from a diagram of infinity-categories to a map over its shape gives a map
from the elements of the diagram.  When the transports of a restricted diagram go to those of the
diagram, so do the maps from the elements, up to equivalence.

## Main results

* `InfinityCat.DiagramTransports.areNaturallyEquivalentOver_toFibration`
-/

universe u

open CategoryTheory Simplicial Opposite SSet
open InfinityCat.LeftStraighten

noncomputable section

namespace InfinityCat.DiagramTransports

variable {K K' X X' : SSet.{u}} {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}} {q : X ⟶ K}
  (T : DiagramTransports p q) {r : K' ⟶ K} {q' : X' ⟶ K'} {f : X' ⟶ X}
  (T' : DiagramTransports (SSet.uliftFunctor.{u + 1, u}.map r ≫ p) q') (hf : f ≫ q = q' ≫ r)
  (hT : ∀ {e d : SimplexCategoryᵒᵖ} (b : K'.obj e) (c : Idx.{u} e)
    (x : ((simplexValue p (r.app e b)).obj ⟨c⟩).carrier.obj d) (I : (out.{u} c.down).obj d),
    f.app d (T'.map b c x I) = T.map (r.app e b) c x I)

/-- The filling of the diagram that a filling of the restricted diagram gives. -/
def Filling.push {e : SimplexCategoryᵒᵖ} (z : T'.Filling e) : T.Filling e where
  element := (elementsPull CatObj.forget r p).app e z.element
  hom := z.hom ≫ f
  hom_proj d v := (ConcreteCategory.congr_hom (NatTrans.congr_app hf d) (z.hom.app d v)).trans
    ((congrArg (r.app d) (z.hom_proj d v)).trans (NatTrans.naturality_apply r _ _))
  hom_through d v c h := (congrArg (f.app d) (z.hom_through d v c h)).trans (hT _ _ _ _)

/-- The fillings of the restricted diagram go to those of the diagram. -/
def fillings.push : T'.fillings ⟶ T.fillings where
  app _ := ↾(Filling.push T T' hf hT)
  naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun z => Filling.ext
    (NatTrans.naturality_apply (elementsPull CatObj.forget r p) φ (Filling.element z))
    (Category.assoc _ _ _)

include hf hT in
/-- **The map from the elements of a restricted diagram** is the restriction of that from the
elements of the diagram, up to equivalence. -/
theorem areNaturallyEquivalentOver_toFibration [InnerFibration q] [InnerFibration q'] :
    AreNaturallyEquivalentOver q (T'.toFibration ≫ f)
      (elementsPull CatObj.forget r p ≫ T.toFibration) := by
  let a : catElements (SSet.uliftFunctor.{u + 1, u}.map r ≫ p) ⟶ catElements p :=
    elementsPull CatObj.forget r p
  let v : T'.fillings ⟶ T.fillings := fillings.push T T' hf hT
  have hv : v ≫ fillings.toElements T = fillings.toElements T' ≫ a := rfl
  have h : (T'.fillingsSection ≫ v) ≫ fillings.toElements T =
      (a ≫ T.fillingsSection) ≫ fillings.toElements T := by
    rw [Category.assoc, Category.assoc, hv, T.fillingsSection_toElements, ← Category.assoc,
      T'.fillingsSection_toElements, Category.id_comp, Category.comp_id]
  exact T.areNaturallyEquivalentOver_toTotal h

end InfinityCat.DiagramTransports

end
