import Canon.InfinityCat.LaxSymmetricMonoidalFunctor

/-!
# Two copies of every pointed finite set

The category with two isomorphic copies of every object of `Fin_*` is equivalent to `Fin_*`, and
its nerve lies over `N(Fin_*)` by forgetting the copy.

## Main definitions

* `FoundationalLemmas.InfinityOperad.doubledProj`: the map to `N(Fin_*)`.
-/

open CategoryTheory SSet Simplicial InfinityCat

noncomputable section

namespace FoundationalLemmas.InfinityOperad

/-- The pointed finite sets, each in two copies. -/
abbrev Doubled : Type :=
  InducedCategory FinPtd.{0} fun a : ℕ × Bool => FinPtd.of a.1

/-- The nerve of the doubled category over `N(Fin_*)`. -/
def doubledProj : nerve Doubled ⟶ NFin.{0} :=
  nerveMap (inducedFunctor _)

/-- The two copies of `⟨0⟩` are two vertices over `⟨0⟩`. -/
theorem exists_two_over_zero :
    ∃ x y : (nerve Doubled) _⦋0⦌, x ≠ y ∧ doubledProj.app _ x = NFin.pt 0 ∧
      doubledProj.app _ y = NFin.pt 0 :=
  ⟨ComposableArrows.mk₀ ((0, false) : Doubled), ComposableArrows.mk₀ ((0, true) : Doubled),
    fun h => Bool.noConfusion
      (congrArg (fun s : ComposableArrows Doubled 0 => (show ℕ × Bool from s.obj 0).2) h),
    ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ rfl⟩

end FoundationalLemmas.InfinityOperad
