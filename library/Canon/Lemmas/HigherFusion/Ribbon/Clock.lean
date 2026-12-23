/-
A smooth time on the simplices of a cylinder.
-/
import Canon.HigherFusion.Ribbon.Tube
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The clock of a simplex of the interval

A simplex of `Δ[1]` gives a function on the extended simplex with values in `[0, 1]`, natural in
the operators, zero for the first end and one for the second: the smooth transition of the
barycentric coordinate of the second end.

## Main definitions

* `HigherFusion.clock β s`: the function.
-/

open CategoryTheory Simplicial Opposite HigherBord

open scoped ContDiff

noncomputable section

namespace HigherFusion

variable {p q : ℕ}

/-- The map of vertices of a simplex of the interval. -/
def clockVertices (β : (Δ[1] : SSet.{0}) _⦋p⦌) : Fin (p + 1) →o Fin 2 :=
  (SSet.stdSimplex.objEquiv β).toOrderHom

/-- The time at a point of the simplex. -/
def clock (β : (Δ[1] : SSet.{0}) _⦋p⦌) (s : ExtSimplex p) : ℝ :=
  Real.smoothTransition ((ExtSimplex.map (clockVertices β) s).1 1)

/-- Times are at least zero. -/
theorem clock_nonneg (β : (Δ[1] : SSet.{0}) _⦋p⦌) (s : ExtSimplex p) : 0 ≤ clock β s :=
  Real.smoothTransition.nonneg _

/-- Times are at most one. -/
theorem clock_le_one (β : (Δ[1] : SSet.{0}) _⦋p⦌) (s : ExtSimplex p) : clock β s ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The time is natural in operators. -/
theorem clock_map (α : Fin (q + 1) →o Fin (p + 1)) (β : (Δ[1] : SSet.{0}) _⦋p⦌)
    (s : ExtSimplex q) :
    clock ((Δ[1] : SSet.{0}).map (SimplexCategory.mkHom α).op β) s =
      clock β (ExtSimplex.map α s) := by
  change Real.smoothTransition ((ExtSimplex.map (clockVertices β ∘ α) s).1 1) = _
  rw [ExtSimplex.map_comp]
  rfl

/-- The time at the first end. -/
theorem clock_const_zero (s : ExtSimplex p) :
    clock (SSet.stdSimplex.const 1 0 (op ⦋p⦌)) s = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (le_of_eq ?_)
  change (ExtSimplex.map (fun _ => (0 : Fin 2)) s).1 1 = 0
  simp [ExtSimplex.map, ExtSimplex.pushforward]

/-- The time at the second end. -/
theorem clock_const_one (s : ExtSimplex p) :
    clock (SSet.stdSimplex.const 1 1 (op ⦋p⦌)) s = 1 := by
  refine Real.smoothTransition.one_of_one_le (le_of_eq ?_)
  change 1 = (ExtSimplex.map (fun _ => (1 : Fin 2)) s).1 1
  simp [ExtSimplex.map, ExtSimplex.pushforward, s.2]

/-- The time is continuous. -/
theorem continuous_clock (β : (Δ[1] : SSet.{0}) _⦋p⦌) : Continuous (clock β) :=
  Real.smoothTransition.continuous.comp (((continuous_apply 1).comp' continuous_subtype_val).comp'
    (ExtSimplex.continuous_map _))

/-- The time is smooth. -/
theorem contDiff_clock (β : (Δ[1] : SSet.{0}) _⦋p⦌) :
    ContDiff ℝ ∞ fun v : Fin (p + 1) → ℝ => clock β (retractToSimplex v) :=
  Real.smoothTransition.contDiff.comp ((contDiff_apply ℝ ℝ (1 : Fin 2)).comp
    ((ExtSimplex.pushforward (clockVertices β)).contDiff.comp (contDiff_retractToSimplex _)))

end HigherFusion

end
