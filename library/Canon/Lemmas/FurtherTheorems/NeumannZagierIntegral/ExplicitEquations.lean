import Canon.Lemmas.FurtherTheorems.NeumannZagierIntegral.Annihilator

/-!
# The explicit q-difference equations of the figure-eight knot are all of them

The q-difference equations of a state integral are given in two ways: by an explicit formula for
each combination of the gluing equations, and as all the linear equations that the integral
satisfies.  For the figure-eight knot both have the same solutions, and on the line `l = (m, 0)`
these are the solutions of the equation `y (m + 1) - (2 - q ^ m) y m + y (m - 1) = 0` of
Garoufalidis, Gu and Mariño.

## Main results

* `FurtherTheorems.StateIntegral.FigureEight.bijOn_solutions`: the printed equation.
* `FurtherTheorems.StateIntegral.FigureEight.solutions_eq`: the two descriptions agree.
-/

namespace FurtherTheorems.StateIntegral.FigureEight

variable {D : NeumannZagierDatum Bool} (hD : HasMatrices D) {K : Type*} [Field K] {q : K}
  (hq : q ≠ 0)

include hD hq

/-- **The equations of the state integral of the figure-eight knot amount to the printed one**: a
solution is determined by its values at `l = (m, 0)`, and these can be any solution of the equation
of Garoufalidis, Gu and Mariño. -/
theorem bijOn_solutions :
    Set.BijOn (fun (y : (Bool → ℤ) → K) (m : ℤ) => y (pair m 0)) (solutions D q)
      {f | ∀ m, f (m + 1) - (2 - q ^ m) * f m + f (m - 1) = 0} :=
  ⟨fun _ hy m => recurrence hD hq hy m,
    fun _ hy _ hy' h => sub_eq_zero.1 (eq_zero_of_line hD hq (sub_mem hy hy') fun m =>
      sub_eq_zero.2 (congrFun h m)),
    fun _ hf => (exists_solution hD hq hf).imp fun _ h => ⟨h.1, funext h.2⟩⟩

/-- **The explicit equations of the state integral of the figure-eight knot are all its linear
q-difference equations**: both have the same solutions. -/
theorem solutions_eq [Algebra ℂ K] : solutions D q = NeumannZagierIntegral.solutions D q :=
  Submodule.ext fun _ => (mem_solutions_iff hD hq).trans
    (NeumannZagierIntegral.FigureEight.mem_solutions_iff hD hq).symm

end FurtherTheorems.StateIntegral.FigureEight
