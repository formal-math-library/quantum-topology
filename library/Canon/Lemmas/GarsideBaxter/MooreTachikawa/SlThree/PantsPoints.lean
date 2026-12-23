/-
The symmetries of the points of the trinion of SL₃.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Bracket
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.LegAction
import Mathlib.RingTheory.Nullstellensatz

/-!
# Moved and relabelled points of the trinion of `SL₃`

The translates of the plane are permuted by a move of a leg and by a relabelling of the legs, so
the points of the trinion, the common zeros of the ideal, are as well.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.legVar_mem_zeroLocus`: moved points.
* `GarsideBaxter.MooreTachikawa.SlThree.comp_legPerm_mem_zeroLocus`: relabelled points.
* `GarsideBaxter.MooreTachikawa.SlThree.rename_legPerm_mem`: the ideal is symmetric.
-/

noncomputable section

open MvPolynomial Function Matrix

namespace GarsideBaxter.MooreTachikawa.SlThree

/-- Moved points of the trinion are points of it. -/
theorem legVar_mem_zeroLocus {y : Var → ℂ} (hy : y ∈ zeroLocus ℂ pantsIdeal) (r : Fin 3)
    (h : SpecialLinearGroup (Fin 3) ℂ) : legVar r h.1 y ∈ zeroLocus ℂ pantsIdeal := fun p hp ↦ by
  have hq := hy _ (legAct_mem_pantsIdeal r h hp)
  rwa [← AlgHom.comp_apply,
    show (aeval y).comp (legAct r h) = aeval (legVar r h.1 y) from
      MvPolynomial.algHom_ext fun v ↦ by
        rw [AlgHom.comp_apply, algHom_legAct_X, aeval_X,
          show aeval y ∘ X = y from funext (aeval_X _), Algebra.algebraMap_self, RingHom.coe_id,
          Matrix.map_id]] at hq

/-- Relabelled legs of a translate of a point of the plane. -/
theorem orbitPoint_comp_legPerm (σ : Equiv.Perm (Fin 3))
    (g : Fin 3 → SpecialLinearGroup (Fin 3) ℂ) (s : Fin 3 → ℂ) :
    orbitPoint g s ∘ legPerm σ = orbitPoint (g ∘ σ) s := by
  funext x
  rcases x with ⟨l, i, j⟩ | u | u
  · rfl
  all_goals
    simp only [Function.comp_apply, legPerm, orbitPoint]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Equiv.prod_comp σ]
    simp

/-- Relabelling the legs preserves the ideal of the trinion. -/
theorem rename_legPerm_mem (σ : Equiv.Perm (Fin 3)) {p : VarPolynomial}
    (hp : p ∈ pantsIdeal) : rename (legPerm σ) p ∈ pantsIdeal :=
  mem_pantsIdeal.2 fun g s hs ↦ by
    rw [aeval_rename, orbitPoint_comp_legPerm]
    exact mem_pantsIdeal.1 hp _ s hs

/-- Relabelling the legs keeps the points of the trinion. -/
theorem comp_legPerm_mem_zeroLocus {y : Var → ℂ} (hy : y ∈ zeroLocus ℂ pantsIdeal)
    (σ : Equiv.Perm (Fin 3)) : y ∘ legPerm σ ∈ zeroLocus ℂ pantsIdeal := fun p hp ↦ by
  have h := hy _ (rename_legPerm_mem σ hp)
  rwa [aeval_rename] at h

end GarsideBaxter.MooreTachikawa.SlThree

end
