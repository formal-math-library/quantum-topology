import Canon.HigherCat.LoopComparison
import Canon.Lemmas.HigherCat.ClosedCellsResolution

/-!
# Loops at the unit and closed cells

The loops of a target at a unit are its closed cells, up to levelwise weak equivalence.

## Main results

* `HigherCat.symmMonoidalFun.isWeakEquivalence_loopComparison_app`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace HigherCat.symmMonoidalFun

open NUpleSimplicialSpace

/-- **The loops at the unit are the closed cells of the resolution.**  The map
`HigherCat.symmMonoidalFun.loopComparison` from the `k`-fold loops at a unit to the closed cells of
dimension `k` is a weak equivalence at every level, when the levels of the target are Kan complexes
and its part over `⟨0⟩` is contractible, as in every symmetric monoidal target. -/
theorem isWeakEquivalence_loopComparison_app (k : ℕ) {n : ℕ}
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) (e : (A.obj (0 : ℕ)).Obj)
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (cA : ∀ M, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M)))
    (K : (Fin n → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((loopComparison k A e).app K) :=
  (closedCells.isWeakEquivalence_ofLoop_app k A e kA cA K).comp
    (isWeakEquivalence_closedCellsMap_app k (resolutionUnit A) kA (kanComplex_resolution_obj_obj A)
      (isWeakEquivalence_resolutionUnit_app_app A) K)

end HigherCat.symmMonoidalFun
