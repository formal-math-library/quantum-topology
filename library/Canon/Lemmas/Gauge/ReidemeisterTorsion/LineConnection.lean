/-
The connection `X dt` on the real line.
-/
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Canon.Lemmas.Gauge.SpecialUnitary
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Gauge.Connection

/-!
# The connection `X dt` on the real line

A connection on the trivial bundle over the real line with constant coefficient, used in the
examples of parallel sections of the adjoint bundle.  This file does not depend on the
Reidemeister torsion.
-/

namespace Gauge

open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

section Line

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The connection `X dt` on the real line, for an element `X` of the Lie algebra of `G`: its
value on a tangent vector `v` is `v • X`. -/
noncomputable def lineConnection (X : 𝔸) (hX : X ∈ lieAlgebra G) : Connection 𝓘(ℝ, ℝ) ℝ G where
  toFun := fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ ℝ 𝔸 (0 : Fin 1)
    (ContinuousLinearMap.toSpanSingleton ℝ X)
  smooth' := (Manifold.isSmoothForm_self_iff _).2 contDiff_const
  mem_lieAlgebra' := by
    intro x v t
    have h := hX (t * (show ℝ from v 0))
    rw [mul_smul] at h
    exact h

/-- The value of the connection `X dt` on a tangent vector `v` is `v • X`. -/
theorem lineConnection_apply (X : 𝔸) (hX : X ∈ lieAlgebra G) (t v : ℝ) :
    lineConnection X hX t ![v] = v • X := by
  change ContinuousAlternatingMap.ofSubsingleton ℝ ℝ 𝔸 (0 : Fin 1)
    (ContinuousLinearMap.toSpanSingleton ℝ X) ![v] = _
  simp

end Line

/-- The diagonal matrix with entries `i` and `-i` lies in the Lie algebra of `SU(2)`. -/
theorem diagonal_mem_lieAlgebra_specialUnitaryGroup :
    !![Complex.I, 0; 0, -Complex.I] ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
  rw [mem_lieAlgebra_specialUnitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · simp [Matrix.trace_fin_two]

end Gauge
