/-
The value of a symmetric monoidal functor at closed cells is its looping.
-/
import Canon.HigherCat.ClosedCellsValue
import Canon.Lemmas.FurtherTheory.BordismLooping.StrictModels
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.LoopToRelNatural

/-!
# The map of closed cells is the looping of a functor

A symmetric monoidal functor `Z` is only homotopy coherent, so it is equivalent to a strict one with
values in a resolution of its target. The strict one induces a map of `k`-fold loopings at the
units, and this is the map of closed cells of `Z`.

* `HigherCat.symmMonoidalFun.exists_comp_closedCellsValue_eq`: **the looping.**
-/

universe u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace FurtherTheory
open CartesianMonoidalCategory (toUnit toUnit_unique)

namespace HigherCat.symmMonoidalFun

/-- **The map of closed cells is `Ωᵏ Z`.** Followed by the equivalence of `A` with its resolution,
the symmetric monoidal functor `Z` is equivalent to a strict one, `φ`. The `k`-fold loopings of `F`
and of the resolution at the units are equivalent to the closed cells, and between them
`closedCellsValue k Z` is the map of `k`-fold loopings that `φ` induces. -/
theorem exists_comp_closedCellsValue_eq {n k : ℕ} (hk : 0 < n + k)
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)} (hF : IsSymmetricMonoidal F)
    (hA : IsSymmetricMonoidal A) (Z : (symmMonoidalFun F A).Obj) (e : (F.obj (0 : ℕ)).Obj) :
    ∃ (φ : F ⟶ resolution A) (e' : ((resolution A).obj (0 : ℕ)).Obj)
      (h : objMap (φ.app (1 : ℕ)) (gammaBase F e (1 : ℕ)) = gammaBase (resolution A) e' (1 : ℕ))
      (i : iteratedLooping k (F.obj (1 : ℕ)) (gammaBase F e (1 : ℕ)) ⟶ closedCells k F)
      (j : iteratedLooping k ((resolution A).obj (1 : ℕ)) (gammaBase (resolution A) e' (1 : ℕ)) ⟶
        closedCells k (resolution A)),
      SSet.π₀.mk (X := (symmMonoidalFun F (resolution A)).core) (postcompObj (resolutionUnit A) Z) =
        SSet.π₀.mk (ofNatTrans φ) ∧
      (∀ K, IsWeakEquivalence (i.app K)) ∧ (∀ K, IsWeakEquivalence (j.app K)) ∧
      i ≫ closedCellsValue k Z = iteratedLoopingMap k (φ.app (1 : ℕ)) h ≫ j := by
  refine ⟨strictify Z, _, _, closedCells.ofLoop k F e, closedCells.ofLoop k _ _,
    π₀_mk_postcompObj_resolutionUnit Z, closedCells.isWeakEquivalence_ofLoop_app k F e
      (fun m M => (hF.1 m).1.kanComplex_obj ⟨0, hk⟩ M.unop) hF.isWeakEquivalence_toUnit_obj_zero,
    closedCells.isWeakEquivalence_ofLoop_app k _ _ (kanComplex_resolution_obj_obj A) fun M => ?_,
    closedCells.ofLoop_comp_closedCellsMap k (strictify Z) rfl⟩
  refine (isWeakEquivalence_resolutionUnit_app_app A _ M).of_comp_left ?_
  rw [toUnit_unique (_ ≫ _) (toUnit _)]
  exact hA.isWeakEquivalence_toUnit_obj_zero M

end HigherCat.symmMonoidalFun
