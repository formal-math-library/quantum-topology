/-
The cocycle of the zeros of a complex function: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Winding.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.PlaneTurn
import Canon.Published2.WindingCochain

/-!
# The cocycle of the zeros of a complex function

The proofs take singular cochains to be functions of the continuous maps from the standard simplex.
The number of turns `Canon.planeTurns a` of a complex function `a` along an edge and the cocycle
`Canon.planeCocycle a` of its zeros are the official winding cochain and its coboundary.

## Main results

* `Published2.Links.Winding.planeTurns_toMap`: the numbers of turns agree.
* `Published2.Links.Winding.planeCocycle_toMap`: the cocycles agree.
-/

open CategoryTheory Simplicial SingularSimplex

namespace Published2.Links.Winding

variable {X : Type} [TopologicalSpace X] (a : C(X, ℂ))

/-- The number of turns of a complex function along a singular 1-simplex is the value of the
official winding cochain, for every continuous function and every simplex. -/
theorem planeTurns_toMap (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) :
    Canon.planeTurns a (toMap σ) = WindingCochain.windingCochain a σ := by
  have hiff : (∀ t, a (toMap σ t) ≠ 0) ↔ ∀ t, a (edgePath σ t) ≠ 0 :=
    stdSimplexHomeomorphUnitInterval.symm.surjective.forall
  by_cases h : ∀ t, a (toMap σ t) ≠ 0
  · let L := Canon.simplexLog (⟨fun t => ⟨a (toMap σ t), h t⟩, by fun_prop⟩ :
      C(stdSimplex ℝ (Fin 2), {z : ℂ // z ≠ 0})) (ContinuousMap.id _)
    have hL (t) : Complex.exp (L t) = a (toMap σ t) := Canon.exp_simplexLog _ _ _
    have h0 : stdSimplexHomeomorphUnitInterval.symm 0 = Canon.simplexVertex (0 : Fin 2) :=
      (Homeomorph.symm_apply_eq _).2 stdSimplexHomeomorphUnitInterval_zero.symm
    have h1 : stdSimplexHomeomorphUnitInterval.symm 1 = Canon.simplexVertex (1 : Fin 2) :=
      (Homeomorph.symm_apply_eq _).2 stdSimplexHomeomorphUnitInterval_one.symm
    rw [Canon.planeTurns_eq L hL, WindingCochain.windingCochain, dif_pos (hiff.1 h),
      Published2.Winding.windingNumber_eq_of_exp
        (l := fun t => L (stdSimplexHomeomorphUnitInterval.symm t)) (by fun_prop)
        fun t => (hL _).trans (sub_zero _).symm, h0, h1]
  · rw [Canon.planeTurns, dif_neg h, WindingCochain.windingCochain, dif_neg (hiff.not.1 h)]

/-- **The cocycle of the zeros of a complex function** is the official one, for every continuous
function and every singular 2-simplex. -/
theorem planeCocycle_toMap (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) :
    Canon.planeCocycle a (toMap σ) = WindingCochain.zeroCocycle a σ := by
  change _ = ∑ i : Fin 3, ((-1) ^ (i : ℕ) : ℤ) •
    WindingCochain.windingCochain a ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)
  have hface (i : Fin 3) : toMap ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) =
      Canon.SingularSimplex.face (toMap σ) i := rfl
  simp [← planeTurns_toMap, Fin.sum_univ_three, Canon.planeCocycle, hface, sub_eq_add_neg]

end Published2.Links.Winding
