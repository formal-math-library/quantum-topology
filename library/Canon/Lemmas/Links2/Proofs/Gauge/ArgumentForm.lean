/-
The diagonal form of the angle of a complex function: the notion of the proofs and the official one.
-/
import Canon.Other.Proofs.Lemmas.Manifold.LocalGauge
import Canon.Published2.SingularModel

/-!
# The diagonal form of the angle

For a complex function `f` on a manifold, with the angle `θ`, the proofs use the matrix-valued
one-form `i diag(β) dθ`.  It is the official model connection with a singularity along the zeros of
`f`.

## Main results

* `Published2.Links.Gauge.argumentForm_eq_connectionForm`
-/

open scoped Manifold

namespace Published2.Links.Gauge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The diagonal form of the angle of `f` and the official model connection have the same value on
every tangent vector, for every function `f` and all parameters `β`. -/
theorem argumentForm_eq_connectionForm (β : Fin n → ℝ) (f : M → ℂ) (x : M) (v : TangentSpace I x) :
    Canon.argumentForm I β f x v = SingularModel.connectionForm I f β x ![v] := by
  change _ = ((f x)⁻¹ * mvfderiv I f x v).im • Matrix.diagonal (fun k => β k * Complex.I)
  rw [Canon.argumentForm_apply, Canon.argDifferential_apply, ← Matrix.diagonal_smul, div_eq_inv_mul]
  congr 1
  funext k
  rw [Pi.smul_apply, Complex.real_smul, Complex.ofReal_mul, mul_right_comm, mul_comm]
  rfl

end Published2.Links.Gauge
