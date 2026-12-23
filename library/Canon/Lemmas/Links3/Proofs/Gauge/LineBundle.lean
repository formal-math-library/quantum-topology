import Canon.Lemmas.SeibergWitten.Cylinder.NeckConvergence.AxisConnection
import Canon.Published3.Gauge.LineBundle
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The trivial line bundle over three-space

The proofs give a connection on the trivial line bundle over three-space by three functions, the
coefficients of a one-form. For this one-form their covariant derivatives along the axes, covariant
Laplacian and gradient energy are the official ones.

## Main definitions and results

* `Published3.Links.LineBundle.connectionForm`: the one-form with given coefficients.
* `Published3.Links.LineBundle.covAxis_eq`: the covariant derivative.
* `Published3.Links.LineBundle.covLap_eq`: the covariant Laplacian.
* `Published3.Links.LineBundle.covSq_eq`: the density of the gradient energy.
-/

noncomputable section

open SeibergWitten.Cylinder

namespace Published3.Links.LineBundle

variable (A : (Fin 3 → ℝ) → Fin 3 → ℝ)

/-- The one-form with given coefficients. -/
def connectionForm (y : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  (Pi.basisFun ℝ (Fin 3)).constrL (A y)

/-- The coefficients of the one-form. -/
theorem connectionForm_single (y : Fin 3 → ℝ) (k : Fin 3) :
    connectionForm A y (Pi.single k 1) = A y k := by
  rw [← Pi.basisFun_apply]
  exact (Pi.basisFun ℝ (Fin 3)).constrL_basis (A y) k

/-- **The covariant derivative** along an axis is the official one. -/
theorem covAxis_eq (k : Fin 3) :
    covAxis A k = Gauge.sectionDerivative (connectionForm A) (Pi.single k 1) := by
  funext u y
  rw [Gauge.sectionDerivative, connectionForm_single]
  rfl

/-- **The covariant Laplacian** is the official one. -/
theorem covLap_eq : covLap A = Gauge.sectionLaplacian (connectionForm A) := by
  funext u y
  simp only [covLap, Gauge.sectionLaplacian, covAxis_eq]

/-- **The square of the covariant derivative** is the official density of the gradient energy. -/
theorem covSq_eq : covSq A = Gauge.gradientEnergyDensity (connectionForm A) := by
  funext u y
  simp only [covSq, Gauge.gradientEnergyDensity, covAxis_eq, Complex.normSq_eq_norm_sq]

end Published3.Links.LineBundle
