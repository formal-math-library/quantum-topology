/-
The forgetful map of modules over a monad is conservative.
-/
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.Monadicity.EvaluationTensored
import Canon.InfinityCat.Monad

/-!
# Conservativity of the forgetful map from modules over a monad

The endofunctors of a quasicategory act on it by evaluation with underlying infinity-category the
quasicategory itself, so the forgetful map of modules over a monad is that of left modules
followed by an isomorphism.

## Main results

* `InfinityCat.Monadicity.isConservative_monadModulesForget`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.Monadicity

variable (C : SSet.{u})

/-- The map to `C` of the underlying infinity-category of the action is inverse to the
inclusion. -/
theorem evaluationUnderlying_eq : evaluationUnderlying C = (underlyingIso C).inv := by
  refine (Iso.eq_inv_comp (underlyingIso C)).2 ?_ |>.trans (Category.comp_id _)
  ext k x
  exact congrArg Prod.snd (family_valueIncl (evaluationDiagram C) (pointFamily fun _ => ⦋0⦌)
    (k := k.unop) ((powerZeroProdIso C).inv.app k x))

/-- A conservative map followed by an isomorphism is conservative. -/
theorem isConservative_comp_inv {X Y Z : SSet.{u}} {f : X ⟶ Y} (hf : IsConservative f)
    (i : Z ≅ Y) : IsConservative (f ≫ i.inv) := fun x y e he => by
  refine hf e (isInvertibleEdge_of_edge_eq (f := (e.map (f ≫ i.inv)).map i.hom) ?_ (he.map _))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (show (f ≫ i.inv) ≫ i.hom = f by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id])
      (op ⦋1⦌)) e.edge

/-- The forgetful map of modules over a monad on a quasicategory is conservative. -/
theorem isConservative_monadModulesForget [Quasicategory C] (T : (monads C) _⦋0⦌) :
    IsConservative (monadModulesForget C T) := by
  rw [monadModulesForget, evaluationUnderlying_eq]
  exact isConservative_comp_inv
    (isConservative_leftModulesForget (isLeftTensored_evaluationAction C) T) (underlyingIso C)

end InfinityCat.Monadicity
