/-
The holonomy of a loop of a curve diagram in the plane determines its winding numbers.
-/
import Canon.Lemmas.CurveDiagram.MarkedPlanes
import Canon.Lemmas.Topology.WindingHom
import Canon.Skein.Bracelet.Chain

/-!
# Winding numbers and the holonomy of a loop

In the plane with marked points, the logarithm of `z - p` changes along a loop by `2πi` times the
number of turns of the loop round the marked point `p`.

* `FurtherNotions.Bracelet.logTurn`: this number.
* `FurtherNotions.Bracelet.logTurn_eq_of_loopHolonomy`: the holonomy of the loop determines it, and
  powers of the holonomy multiply it.
* `FurtherNotions.Bracelet.logTurn_pairLoop`: the circle of radius `2` about `0` turns once.
-/

open CurveDiagram Complex
open scoped Manifold Real

namespace FurtherNotions.Bracelet

/-- The change of the logarithm of `z - p` along one turn of the loop `j` of a diagram in the plane:
it is `2πi` times the winding number of the loop round `p`. -/
noncomputable def logTurn {P : Finset ℂ} (D : CurveDiagram 𝓘(ℝ, ℂ) ℂ P) (j : Fin D.nL) (p : ℂ) :
    ℂ :=
  pathLogChange (fun z : ((P : Set ℂ)ᶜ : Set ℂ) => (z : ℂ) - p) (D.loopPath j).2

variable {P : Finset ℂ} {D L : CurveDiagram 𝓘(ℝ, ℂ) ℂ P} {j : Fin D.nL} {i : Fin L.nL} {p : ℂ}

/-- The winding of a loop round a marked point is the value of a homomorphism at the holonomy. -/
theorem windingHom_loopHolonomy (hp : p ∈ P) {x : ((P : Set ℂ)ᶜ : Set ℂ)}
    (ε : Path x (D.loopPath j).1) :
    windingHom (fun z : ((P : Set ℂ)ᶜ : Set ℂ) => (z : ℂ) - p) (by fun_prop)
        (fun z h => z.2 (sub_eq_zero.1 h ▸ hp)) x (MulOpposite.op (D.loopHolonomy j ε)) =
      Multiplicative.ofAdd (logTurn D j p) := by
  have hc : Continuous fun z : ((P : Set ℂ)ᶜ : Set ℂ) => (z : ℂ) - p := by fun_prop
  have h0 : ∀ z : ((P : Set ℂ)ᶜ : Set ℂ), (z : ℂ) - p ≠ 0 := fun z h => z.2 (sub_eq_zero.1 h ▸ hp)
  change Multiplicative.ofAdd (pathLogChange _ (ε.trans ((D.loopPath j).2.trans ε.symm))) = _
  rw [pathLogChange_trans hc h0, pathLogChange_trans hc h0, pathLogChange_symm hc h0]
  congr 1
  change _ = pathLogChange _ _
  ring

/-- If the holonomy of a loop is the `k`-th power of that of another one, then the loop winds `k`
times as often round each marked point. -/
theorem logTurn_eq_of_loopHolonomy (hp : p ∈ P) {x : ((P : Set ℂ)ᶜ : Set ℂ)}
    {δ : Path x (L.loopPath i).1} {ε : Path x (D.loopPath j).1} {k : ℤ}
    (h : D.loopHolonomy j ε = L.loopHolonomy i δ ^ k) : logTurn D j p = k * logTurn L i p := by
  have h1 := windingHom_loopHolonomy hp ε
  rw [h, MulOpposite.op_zpow, map_zpow, windingHom_loopHolonomy hp δ, ← ofAdd_zsmul] at h1
  rw [← zsmul_eq_mul]
  exact (Multiplicative.ofAdd.injective h1).symm

/-- A circle about the marked point `p` winds once round it. -/
theorem logTurn_pairLoop (j : Fin pairLoop.nL) : logTurn pairLoop j 0 = 2 * π * I := by
  refine (logChange_eq (ℓ := fun t => Real.log 2 + 2 * π * I * (t : ℝ)) (by fun_prop)
    fun t => ?_).trans (by simp)
  rw [exp_add, ← ofReal_exp, Real.exp_log two_pos]
  change _ = 0 + 2 * exp (2 * π * I * (t : ℝ)) - 0
  simp

end FurtherNotions.Bracelet
