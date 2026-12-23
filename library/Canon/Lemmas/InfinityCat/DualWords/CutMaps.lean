import Canon.Lemmas.InfinityCat.DualWords.Basic

/-!
# The pointed maps cut out by small maps of `Δ`

The values of the cut functor on the maps of `Δ` that occur in the triangle identities.

## Main results

* `InfinityCat.DualWords.cut_interval_two`, `InfinityCat.DualWords.cut_interval_three`: intervals.
* `InfinityCat.DualWords.cut_merge_two` and its companions: faces and degeneracies.
-/

universe u

open CategoryTheory Simplicial

namespace InfinityCat.DualWords

/-- The inclusions of the intervals of `[2]` select their points. -/
theorem cut_interval_two (i : Fin 2) :
    (DeltaN.cut.{u} 1).map (ordHom (SimplexCategory.mkOfSucc i)) = FinPtd.rho.{u} 2 i := by
  funext (j : Fin 2)
  fin_cases i <;> fin_cases j <;> rfl

/-- The inclusions of the intervals of `[3]` select their points. -/
theorem cut_interval_three (i : Fin 3) :
    (DeltaN.cut.{u} 1).map (ordHom (SimplexCategory.mkOfSucc i)) = FinPtd.rho.{u} 3 i := by
  funext (j : Fin 3)
  fin_cases i <;> fin_cases j <;> rfl

/-- The active map `[1] → [2]` folds two points. -/
theorem cut_merge_two :
    (DeltaN.cut.{u} 1).map (ordHom (SimplexCategory.δ (1 : Fin 3))) = FinPtd.fold.{u} 2 := by
  funext (j : Fin 2)
  fin_cases j <;> rfl

/-- The map `[1] → [0]` adds a point. -/
theorem cut_fold_zero :
    (DeltaN.cut.{u} 1).map (ordHom (SimplexCategory.σ (0 : Fin 1))) = FinPtd.fold.{u} 0 := by
  funext (j : Fin 0)
  exact j.elim0

/-- The first two intervals of `[3]`. -/
theorem cut_front :
    (DeltaN.cut.{u} 1).map (ordHom (SimplexCategory.δ (3 : Fin 4))) =
      ofFun.{u} ![some (0 : Fin 2), some 1, none] := by
  funext (j : Fin 3)
  fin_cases j <;> rfl

/-- The last two intervals of `[3]`. -/
theorem cut_back :
    (DeltaN.cut.{u} 1).map (ordHom (SimplexCategory.δ (0 : Fin 4))) =
      ofFun.{u} ![none, some (0 : Fin 2), some 1] := by
  funext (j : Fin 3)
  fin_cases j <;> rfl

/-- Merging the first two intervals of `[3]`. -/
theorem cut_merge_front :
    (DeltaN.cut.{u} 1).map (ordHom (SimplexCategory.δ (1 : Fin 4))) =
      ofFun.{u} ![some (0 : Fin 2), some 0, some 1] := by
  funext (j : Fin 3)
  fin_cases j <;> rfl

/-- Merging the last two intervals of `[3]`. -/
theorem cut_merge_back :
    (DeltaN.cut.{u} 1).map (ordHom (SimplexCategory.δ (2 : Fin 4))) =
      ofFun.{u} ![some (0 : Fin 2), some 1, some 1] := by
  funext (j : Fin 3)
  fin_cases j <;> rfl

/-- An empty interval before a point. -/
theorem cut_empty_before :
    (DeltaN.cut.{u} 1).map (ordHom (SimplexCategory.σ (0 : Fin 2))) =
      ofFun.{u} ![some (1 : Fin 2)] := by
  funext (j : Fin 1)
  fin_cases j; rfl

/-- An empty interval after a point. -/
theorem cut_empty_after :
    (DeltaN.cut.{u} 1).map (ordHom (SimplexCategory.σ (1 : Fin 2))) =
      ofFun.{u} ![some (0 : Fin 2)] := by
  funext (j : Fin 1)
  fin_cases j; rfl

/-- The two vertices of `[1]` go to the base point. -/
theorem cut_vertex (i : Fin 2) :
    (DeltaN.cut.{u} 1).map (ordHom (SimplexCategory.δ i)) =
      (toBase.{u} : FinPtd.of 1 ⟶ FinPtd.of 0) := by
  funext (j : Fin 1)
  fin_cases i <;> fin_cases j <;> rfl

end InfinityCat.DualWords
