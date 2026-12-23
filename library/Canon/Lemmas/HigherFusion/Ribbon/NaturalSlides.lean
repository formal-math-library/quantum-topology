import Canon.Lemmas.HigherFusion.Ribbon.Strata.OperationMaps

/-!
# Natural slides are homotopies

Let a simplicial set consist of families over simplices.  An operation on these families that
depends on a smooth time, a function of the parameters, and is natural in the parameters, is a
homotopy from the operation at time zero to the one at time one.

## Main results

* `HigherFusion.mk_eq_of_slide`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

noncomputable section

namespace HigherFusion

open ParameterSpace (simplex)
open HigherCat (HomotopyClass homotopyOfEnds)
open Region (Operation Progress simplexMap isSmooth_simplexMap)

/-- Maps are homotopic if a natural slide leads from the one to the other. -/
theorem mk_eq_of_slide {X Y : SSet.{0}} {f g : X ⟶ Y}
    (H : ∀ L : SimplexCategoryᵒᵖ, Progress (simplex L.unop.len) → X.obj L → Y.obj L)
    (hH : ∀ {L L' : SimplexCategoryᵒᵖ} (α : L ⟶ L') (κ : Progress (simplex L.unop.len)) (x),
      H L' (κ.pull (simplexMap α.unop.toOrderHom) (isSmooth_simplexMap _)) (X.map α x) =
        Y.map α (H L κ x))
    (h₀ : ∀ (L) (κ : Progress (simplex L.unop.len)) (x), (∀ s, κ.time s = 0) →
      H L κ x = f.app L x)
    (h₁ : ∀ (L) (κ : Progress (simplex L.unop.len)) (x), (∀ s, κ.time s = 1) →
      H L κ x = g.app L x) : HomotopyClass.mk f = HomotopyClass.mk g := by
  refine HomotopyClass.mk_eq_of_homotopy (homotopyOfEnds {
    app L := TypeCat.ofHom fun z => H L (Operation.clockProgress z.2) z.1
    naturality L L' α := ?_ } ?_ ?_)
  · ext z : 3
    exact (congrArg (H L' · _) (Operation.clockProgress_map α z.2)).trans (hH α _ _)
  · ext L x : 4
    exact h₀ _ _ _ fun s => clock_const_zero s
  · ext L x : 4
    exact h₁ _ _ _ fun s => clock_const_one s

end HigherFusion

end
