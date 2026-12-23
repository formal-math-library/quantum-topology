import Canon.InfinityCat.StronglyInitial
import Canon.InfinityCat.SymmetricMonoidal

/-!
# Symmetric monoidal infinity-categories with an initial unit

## Main definition

* `InfinityCat.HasInitialUnit q`: some unit object of `q` is an initial object of the underlying
  infinity-category, as it is for the pointed objects of a symmetric monoidal infinity-category.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- Some *unit object* of `q : V ⟶ N(Fin_*)`, the target of a `q`-coCartesian edge over the map from
`{*}` to `{*, 1}`, is an initial object of the infinity-category underlying `q`. -/
def HasInitialUnit {V : SSet.{u}} (q : V ⟶ NFin.{u}) : Prop :=
  ∃ (e : V _⦋1⦌) (x : (underlying q : SSet.{u}) _⦋0⦌),
    q.app _ e = (NFin.fold 0).edge ∧ IsCoCartesianEdge q e ∧ V.δ 0 e = x.1 ∧ IsStronglyInitial x

end InfinityCat
