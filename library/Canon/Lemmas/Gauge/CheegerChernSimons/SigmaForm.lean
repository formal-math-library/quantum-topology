/-
The integrand of the Cheeger–Chern–Simons value of a flat connection is the form `σ(P)`.
-/
import Canon.Gauge.CheegerChernSimons
import Canon.Lemmas.Gauge.ChernSimons.TraceForm

/-!
# The integrand of the Cheeger–Chern–Simons value

For the polynomial `P = trace / 2` the invariant three-form `σ(P)` of the Lie algebra is
`(X, Y, Z) ↦ -(1/2) trace (X [Y, Z])`. For a flat connection `A` the integrand of the
Cheeger–Chern–Simons value, half of `trace (A ∧ dA + (2/3) A ∧ A ∧ A)`, is `σ(P)` of the values
of `A`; on `sl(2)` it is minus the determinant of the coordinates in the basis `h, e, f`.

## Main results

* `Gauge.half_chernSimons_form_apply_of_isFlat`: the integrand is `σ(P)`.
* `Gauge.neg_half_trace_mul_lie_sl2`: its value on `sl(2)`.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SigmaCompactSpace M] in
/-- **The integrand is `σ(P)`.** -/
theorem half_chernSimons_form_apply_of_isFlat {A : Connection I M G} (hA : A.IsFlat) (x : M)
    (u v w : TangentSpace I x) :
    (1 / 2 : ℂ) * chernSimons.form A x ![u, v, w] =
      -(1 / 2) * (A x ![u] * (A x ![v] * A x ![w] - A x ![w] * A x ![v])).trace := by
  rw [show chernSimons.form A x = (2 / 3 - 1 : ℝ) • A.cubicFormOf (traceCLM n) x from
      hA.csFormOf_eq (traceCLM n) (2 / 3) x,
    ContinuousAlternatingMap.smul_apply, A.cubicFormOf_apply traceCLM_mul_comm, traceCLM_apply,
    Complex.real_smul, Complex.real_smul]
  push_cast
  ring

/-- On `sl(2)` the form is `-h* ∧ e* ∧ f*`. -/
theorem neg_half_trace_mul_lie_sl2 (a b c p q r i j k : ℂ) :
    -(1 / 2) * (!![a, b; c, -a] * (!![p, q; r, -p] * !![i, j; k, -i] -
        !![i, j; k, -i] * !![p, q; r, -p])).trace =
      -(!![a, b, c; p, q, r; i, j, k] : Matrix (Fin 3) (Fin 3) ℂ).det := by
  simp [Matrix.trace_fin_two, Matrix.det_fin_three]
  ring

end Gauge

end
