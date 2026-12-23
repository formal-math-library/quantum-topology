import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.CubicDensity
import Canon.Published2.GaugeTheory.PureGauge
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The entries of `g⁻¹ dg` on hyperbolic space

For a map `g` of hyperbolic 3-space to `SL(n, ℂ)` the proofs write the entries of `g⁻¹ dg` as
gradients in the coordinates of the upper half-space.  This file proves that they are the entries of
the official pure gauge form `g⁻¹ dg`, the pull-back of the Maurer–Cartan form, on the coordinate
vectors.
-/

open Hyperbolic Hyperbolic.UpperHalfSpace FiniteTypeFoundations
open scoped Manifold MatrixGroups Matrix.Norms.L2Operator

namespace Published2.Links.MaurerCartan

open Published2.GaugeTheory

variable {n : ℕ}

/-- **The entries of `g⁻¹ dg`.**  For every map `f` of hyperbolic 3-space to `SL(n, ℂ)` and every
point `x` of the upper half-space at which `f` is differentiable, `mcForm f i j x` is the gradient
of the entry `(i, j)` of the official form `f⁻¹ df`: its three components are the values of this
entry on the coordinate vectors. -/
theorem mcForm_eq_pureGauge {f : UpperHalfSpace → SL(n, ℂ)} {x : ℂ × ℝ} (hx : 0 < x.2)
    (hf : DifferentiableAt ℝ (matrixEntries f) x) (i j : Fin n) (a : Fin 3) :
    mcForm f i j x a =
      pureGauge 𝓘(ℝ, ℂ × ℝ) (fun y => Matrix.of (matrixEntries f y)) x ![coordAxis a] i j := by
  let Φ : (Fin n → Fin n → ℂ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
  have h : mvfderiv 𝓘(ℝ, ℂ × ℝ) (fun y => Matrix.of (matrixEntries f y)) x (coordAxis a) =
      Matrix.of (fderiv ℝ (matrixEntries f) x (coordAxis a)) :=
    congrArg (fun T : ℂ × ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℂ => T (coordAxis a))
      (mfderiv_eq_fderiv.trans (Φ.hasFDerivAt.comp x hf.hasFDerivAt).fderiv)
  refine (inv_mul_fderiv_apply hx hf a i j).symm.trans ?_
  rw [← h, Matrix.nonsing_inv_eq_ringInverse]
  rfl

end Published2.Links.MaurerCartan
