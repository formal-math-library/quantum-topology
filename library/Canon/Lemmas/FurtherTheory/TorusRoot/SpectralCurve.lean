/-
A spectral curve in exponential variables on the square torus.
-/
import Canon.Analysis.Complex.TopologicalRecursion.EynardOrantin
import Canon.Lemmas.FurtherTheory.TorusRoot.Functions
import Canon.Lemmas.StatementNotions.EynardOrantin.Polynomial

/-!
# A spectral curve of genus one

## Main definitions

* `FurtherTheory.TorusRoot.curve`: the spectral curve.
-/

noncomputable section

open Filter Set TopologicalRecursion EynardOrantin
open scoped Topology Manifold ContDiff

namespace FurtherTheory.TorusRoot

open TopologicalRecursion.SquareTorusCurve Manifold Manifold.SquareTorus EynardOrantin.Torus
open SquareTorus

attribute [local instance] riemannSurface

/-- The point `i / 2` is a ramification point. -/
theorem proj_I_div_two_mem_ramification : proj (Complex.I / 2) ∈ ramification := by
  refine mem_ramification.2 ⟨I_div_two_notMem, fun h => ?_, ?_⟩
  · have h1 := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice (L := periods) (α := 1 / 2)
      (β := 1 / 2)).1 (by convert h using 1; simp [periods]; ring)
    norm_num at h1
  · rw [add_halves]
    exact periods.ω₂_mem_lattice

/-- The spectral curve of `u = (log x) / 2` and `v = log ℓ` with two straight cycles. -/
def curve : SpectralCurve x ℓ (cycleA (3 / 4)) (cycleB (1 / 4)) where
  meromorphic := meromorphic
  exists_finite_injOn := exists_finite_injOn
  exists_irreducible := exists_irreducible (fun p => (meromorphic p).1) fun p => (meromorphic p).2
  exists_regular := ⟨proj (Complex.I / 2), regular proj_I_div_two_mem_ramification⟩
  isMarking := isMarking _ _
  bergman p q := bergman p q + -constantC
  isNormalised := (isNormalised_iff _ _ _).2 rfl
  ramification := ramification
  mem_ramification := mem_ramification_iff
  conj q z := 2 * point q - z
  isDeckInvolution_conj _ := isDeckInvolution_reflection
  regular _ := regular
  deriv_ne_zero _ hp h := dlog_ℓ_ne_zero hp (by rw [dlog, logDeriv_apply, h, zero_div])

end FurtherTheory.TorusRoot

end
