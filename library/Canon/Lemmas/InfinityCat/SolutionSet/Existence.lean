import Canon.Lemmas.InfinityCat.RightAdjointAccessible.Presentable
import Canon.Lemmas.InfinityCat.SolutionSet.CompactSolutionSet
import Canon.Lemmas.InfinityCat.SolutionSet.InitialVertex

/-!
# Left adjoints of accessible continuous functors

Every object of a presentable quasicategory is compact for some regular cardinal, so each comma
category under an accessible functor between presentable quasicategories has a small weakly
initial set.  If the functor also preserves small limits it has a left adjoint (Lurie, *Higher
topos theory*, Corollary 5.5.2.9).

## Main results

* `InfinityCat.exists_isStronglyInitial_of_isAccessibleFunctor`: initial objects.
-/

universe w u

open CategoryTheory Simplicial SSet

namespace InfinityCat

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]

/-- A functor between presentable quasicategories that is accessible and preserves small limits
has an initial object in each comma category under it. -/
theorem exists_isStronglyInitial_of_isAccessibleFunctor (hC : IsPresentable.{w} C)
    (hD : IsPresentable.{w} D) {G : D ⟶ C} (hG : PreservesSmallLimits.{w} G)
    (hGa : IsAccessibleFunctor.{w} G) (c : C _⦋0⦌) :
    ∃ v : (underObjects G c) _⦋0⦌, IsStronglyInitial v := by
  obtain ⟨κ, hκ, -, hc⟩ :=
    exists_cardinal_isCardinalCompact hC.sset (fun _ : PUnit.{1} => c) Cardinal.aleph0
  have hfill := hasSmallFillers_of_locallySmall hC.2.1
  obtain ⟨S, hS, hSx⟩ := exists_solutionSet_of_isCardinalCompact hfill hD G hGa hκ (hc PUnit.unit)
  exact exists_isStronglyInitial_of_solutionSet hfill hD hG S hSx

end InfinityCat
