import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.AffinePeriod
import Canon.Lemmas.Links2.CartanForm.UnipotentPeriod

/-!
# The Cartan three-form on three matrices

The proofs compute the periods of the Cartan three-form with the number `Tr (A₀ (A₁ A₂ - A₂ A₁))` of
three matrices.  Divided by `8 π²` this number is the value of the official three-form of the
identity map of the group of matrices on three tangent vectors at the unit, and the official form of
any map is given by it.

## Main results

* `Published2.Links.CubicTrace.cubicForm_eq`: the form of a map.
* `Published2.Links.CubicTrace.cubicForm_id`: the form of the group at the unit.
-/

open Published2.CartanForm Published2.GaugeTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator Real

namespace Published2.Links.CubicTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The three-form of a map `g` is given by the values of `g⁻¹ dg` on the three vectors. -/
theorem cubicForm_eq (g : M → Matrix (Fin n) (Fin n) ℂ) (x : M) (v : Fin 3 → TangentSpace I x) :
    cubicForm I g x v = Gauge.cubicTrace (fun i => pureGauge I g x ![v i]) / (8 * π ^ 2) := by
  have hv : v = ![v 0, v 1, v 2] := by
    ext i
    fin_cases i <;> rfl
  conv_lhs => rw [hv]
  exact cubicForm_eq_trace g x (v 0) (v 1) (v 2)

/-- **The three-form of the group of matrices at the unit.** -/
theorem cubicForm_id (A : Fin 3 → Matrix (Fin n) (Fin n) ℂ) :
    cubicForm 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)
      (fun g : Matrix (Fin n) (Fin n) ℂ => g) 1 A = Gauge.cubicTrace A / (8 * π ^ 2) := by
  refine (cubicForm_eq _ _ _).trans (congrArg (Gauge.cubicTrace · / _) (funext fun i => ?_))
  have h : HasFDerivAt (fun g : Matrix (Fin n) (Fin n) ℂ => g) (.id ℝ _) 1 := hasFDerivAt_id _
  exact (pureGauge_of_hasFDerivAt h 1 rfl (A i)).trans (by simp)

end Published2.Links.CubicTrace
