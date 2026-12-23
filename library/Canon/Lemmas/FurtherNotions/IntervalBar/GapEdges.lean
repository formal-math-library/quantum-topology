import Canon.Lemmas.FactorizationHomology.GapConfiguration

/-!
# The count of gaps on inclusions of complements

The inclusion of the complement of a configuration of gaps in the complement of another one goes to
the monotone map that sends each gap of the second to the gap of the first around it.

## Main results

* `ComparisonTheorems.IntervalModules.gapsMap_toDisc`
-/

universe u

open CategoryTheory Opposite SSet Simplicial InfinityCat FactorizationHomology
  FactorizationHomology.Bridge

namespace ComparisonTheorems.IntervalModules

/-- The monotone map of the gaps of two configurations, as a morphism of the opposite of the simplex
category. -/
noncomputable def indexHom {X Y : GapData} (h : X ≤ Y) :
    (op (DeltaN.of fun _ => ⦋X.deg⦌) : (DeltaN.{u} 1)ᵒᵖ) ⟶ op (DeltaN.of fun _ => ⦋Y.deg⦌) :=
  Quiver.Hom.op (X := DeltaN.of _) (Y := DeltaN.of _) fun _ =>
    SimplexCategory.mkHom (GapData.index h)

/-- The count of gaps sends an inclusion of complements to the monotone map of the gaps. -/
theorem gapsMap_toDisc {X Y : GapData} (h : X ≤ Y)
    (f : GapData.toDisc.{u} X ⟶ GapData.toDisc Y) :
    IntervalOp.Disc.gapsMap.app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      ComposableArrows.mk₁ (indexHom h) := by
  have key : ∀ {U U' : EndsDisc.{u}} (f : U ⟶ U') {X Y : GapData} (_ : EndsDisc.data U = X)
      (_ : EndsDisc.data U' = Y) (h : X ≤ Y), IntervalOp.Disc.gapsMap.app (op ⦋1⦌)
        (ComposableArrows.mk₁ f) = ComposableArrows.mk₁ (indexHom h) := by
    rintro U U' f _ _ rfl rfl h
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine Quiver.Hom.unop_inj (funext fun _ => SimplexCategory.Hom.ext _ _ ?_)
    exact (EndsDisc.index_data f.hom.down.down h).symm
  exact key f (GapData.data_toDisc X) (GapData.data_toDisc Y) h

end ComparisonTheorems.IntervalModules
