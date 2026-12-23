import Canon.Lemmas.HigherFusion.Condensation.EdgeData
import Canon.Lemmas.HigherFusion.Condensation.WalkingRetract

/-!
# Loops through the big object are big

The functions on edges with values in the walking retract in which a composite loop at a small
vertex that passes through a big vertex has the big value.

## Main definitions

* `HigherFusion.loopRule`: the 2-uple simplicial space of these functions.
* `HigherFusion.loopRuleι`: its inclusion in all functions on edges.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace HigherFusion

/-- The functions on edges in which, at each index of the second entry, the long edge of a
triangle with small outer vertices and big middle vertex is big. -/
def loopRulePresheaf : Subfunctor (edgeDataPresheaf (nerve WalkingRetract.{u})) where
  obj K := {F | ∀ (T : ⦋2⦌ ⟶ K.unop 0) (t : Fin ((K.unop 1).len + 1)),
    (show ComposableArrows WalkingRetract.{u} _ from
        F (SimplexCategory.const ⦋1⦌ ⦋2⦌ 0 ≫ T)).obj t = .small →
      (show ComposableArrows WalkingRetract.{u} _ from
          F (SimplexCategory.const ⦋1⦌ ⦋2⦌ 1 ≫ T)).obj t = .big →
        (show ComposableArrows WalkingRetract.{u} _ from
            F (SimplexCategory.const ⦋1⦌ ⦋2⦌ 2 ≫ T)).obj t = .small →
          (show ComposableArrows WalkingRetract.{u} _ from
            F (SimplexCategory.δ (1 : Fin 3) ≫ T)).obj t = .big}
  map f _ hF T t := hF (T ≫ f.unop 0) ((f.unop 1).toOrderHom t)

/-- The 2-uple simplicial space of these functions, with discrete levels. -/
def loopRule : NUpleSimplicialSpace.{u} 2 :=
  loopRulePresheaf.{u}.toFunctor ⋙ HigherCat.discrete

/-- Its inclusion in all functions on edges. -/
def loopRuleι : loopRule.{u} ⟶ edgeData (nerve WalkingRetract.{u}) :=
  Functor.whiskerRight loopRulePresheaf.{u}.ι HigherCat.discrete

end HigherFusion
