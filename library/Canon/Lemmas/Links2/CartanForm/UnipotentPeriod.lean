/-
The period of the Cartan three-form for a product of unipotent matrices.
-/
import Canon.Lemmas.Links2.CartanForm.Cube
import Canon.Published2.CartanForm.Cubic

/-!
# The period of a product of unipotent matrices

## Main results

* `Published2.CartanForm.cubicForm_eq_trace`: the value of the Cartan three-form on three vectors.
* `Published2.CartanForm.cubicPeriod_unipotentProduct`: the integral of the Cartan three-form over
  the standard simplex, for a product of unipotent matrices with a parameter `c`, is `c / (96 π²)`.
-/

namespace Published2.CartanForm

open GaugeTheory
open scoped Manifold Matrix.Norms.L2Operator Real

/-- The Cartan three-form of a map `g` on three vectors is given by the values of `g⁻¹ dg`. -/
theorem cubicForm_eq_trace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {n : ℕ} (g : M → Matrix (Fin n) (Fin n) ℂ) (x : M)
    (u v w : TangentSpace I x) :
    cubicForm I g x ![u, v, w] = (pureGauge I g x ![u] *
      (pureGauge I g x ![v] * pureGauge I g x ![w] - pureGauge I g x ![w] *
        pureGauge I g x ![v])).trace / (8 * π ^ 2) := by
  refine (congrArg ((1 / (24 * π ^ 2) : ℝ) • ·)
    (trace_wedgeOne_wedgeOne (pureGauge I g) x u v w)).trans ?_
  have := Real.pi_ne_zero
  rw [Complex.real_smul]
  push_cast
  field_simp
  ring

/-- The Cartan three-form of the product of unipotent matrices on the three unit vectors. -/
theorem cubicForm_unipotentProduct (c : ℂ) (x : Fin 3 → ℝ) :
    cubicForm 𝓘(ℝ, Fin 3 → ℝ) (unipotentProduct c) x (fun j => Pi.single j 1) =
      c / (4 * π ^ 2 : ℝ) * (1 - ∑ j, x j : ℝ) := by
  have hv : (fun j => Pi.single j 1 : Fin 3 → Fin 3 → ℝ) =
      ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1] := by
    funext j
    fin_cases j <;> rfl
  refine (congrArg _ hv).trans ((cubicForm_eq_trace _ _ _ _ _).trans ((congrArg (· / _)
    (trace_unipotentProduct c x _ fun _ => rfl)).trans ?_))
  push_cast
  ring

/-- **The period** over the standard simplex is a multiple of the parameter. -/
theorem cubicPeriod_unipotentProduct (c : ℂ) :
    cubicPeriod 𝓘(ℝ, Fin 3 → ℝ) (unipotentProduct c)
      (Finsupp.single (Manifold.SmoothSimplex.standard 3) 1) = c / (96 * π ^ 2) := by
  have e : (96 * π ^ 2 : ℂ) = (96 * π ^ 2 : ℝ) := by push_cast; rfl
  refine Complex.ext ?_ ?_
  · refine (chainIntegral_standard (r := c.re / (4 * π ^ 2)) fun x =>
      (congrArg Complex.re (cubicForm_unipotentProduct c x)).trans ?_).trans ?_
    · rw [Complex.re_mul_ofReal, Complex.div_ofReal_re]
    · rw [e, Complex.div_ofReal_re]
      ring
  · refine (chainIntegral_standard (r := c.im / (4 * π ^ 2)) fun x =>
      (congrArg Complex.im (cubicForm_unipotentProduct c x)).trans ?_).trans ?_
    · rw [Complex.im_mul_ofReal, Complex.div_ofReal_im]
    · rw [e, Complex.div_ofReal_im]
      ring

end Published2.CartanForm
