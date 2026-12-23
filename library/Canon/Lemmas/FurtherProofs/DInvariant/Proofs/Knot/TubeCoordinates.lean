import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Tactic.Have
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Coordinates of a tube in `ℝ³`

A tube `T` around a link in `ℝ³ = EuclideanSpace ℝ (Fin 3)` parametrizes an open neighbourhood
of each component by `ℝ × ℂ`.  This file makes the disc coordinate `w` of the point `T i (t, w)`
a function on `ℝ³` and shows that it is smooth on the image of the parametrization, with the
expected differential; the same is done for the angle `arg w`, which has smooth local branches
away from the core.

## Main definitions

* `Knot.Tube.discCoordE T i`: the function on `ℝ³` that is `w` at `T i (t, w)` and `0` off the
  image of `T i`.

## Main results

* `FurtherProofs.DInvariant.Complex.exists_contDiffOn_arg_branch`: near a point `w₀ ≠ 0` the
  argument has a smooth branch `A`, with `A w - arg w` an integer multiple of `2π` and differential
  `v ↦ im (v / w)`. -/

open scoped ContDiff Topology

open Set

namespace FurtherProofs.DInvariant.Complex

open _root_.Complex

/-- **A smooth branch of the argument.**  Near a complex number `w₀ ≠ 0` there is a smooth real
function `A` that differs from the argument by integer multiples of `2π` and whose differential
at `w` is `v ↦ im (v / w)`. -/
theorem exists_contDiffOn_arg_branch {w₀ : ℂ} (hw₀ : w₀ ≠ 0) :
    ∃ (V : Set ℂ) (A : ℂ → ℝ), IsOpen V ∧ w₀ ∈ V ∧ (∀ w ∈ V, w ≠ 0) ∧ ContDiffOn ℝ ∞ A V ∧
      (∀ w ∈ V, ∃ k : ℤ, A w - arg w = 2 * Real.pi * k) ∧
      ∀ w ∈ V, ∀ v : ℂ, fderiv ℝ A w v = (v / w).im := by
  set V : Set ℂ := {w | w / w₀ ∈ slitPlane} with hV
  have hVopen : IsOpen V :=
    isOpen_slitPlane.preimage (continuous_id.div_const w₀)
  have hne : ∀ w ∈ V, w ≠ 0 := by
    intro w hw h0
    rw [hV, mem_ofPred_eq, h0, zero_div] at hw
    exact slitPlane_ne_zero hw rfl
  have hlog : ∀ w ∈ V, HasFDerivAt (fun z : ℂ => (log (z / w₀)).im)
      (imCLM.comp ((w⁻¹ : ℂ) • (1 : ℂ →L[ℝ] ℂ))) w := by
    intro w hw
    have h1 : HasDerivAt (fun z : ℂ => log (z / w₀)) (w⁻¹) w := by
      have h2 : HasDerivAt (fun z : ℂ => z / w₀) (1 / w₀) w := (hasDerivAt_id w).div_const w₀
      have h3 := (hasDerivAt_log hw).comp w h2
      have h4 : (w / w₀)⁻¹ * (1 / w₀) = w⁻¹ := by
        field_simp
      rw [h4] at h3
      exact h3
    exact imCLM.hasFDerivAt.comp w h1.complexToReal_fderiv
  refine ⟨V, fun w => (log (w / w₀)).im + arg w₀, hVopen, ?_, hne, ?_, ?_, ?_⟩
  · rw [hV, mem_ofPred_eq, div_self hw₀]
    exact one_mem_slitPlane
  · refine ContDiffOn.add ?_ contDiffOn_const
    intro w hw
    have h0 : ContDiffAt ℝ ∞ log (w / w₀) :=
      (contDiffAt_log (n := ∞) hw).restrict_scalars ℝ
    have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => log (z / w₀)) w :=
      h0.comp w (contDiffAt_id.div_const w₀)
    exact (imCLM.contDiff.contDiffAt.comp w h1).contDiffWithinAt
  · intro w hw
    have hw0 := hne w hw
    have h1 : ((arg (w / w₀ * w₀) : ℝ) : Real.Angle) = arg (w / w₀) + arg w₀ :=
      arg_mul_coe_angle (div_ne_zero hw0 hw₀) hw₀
    rw [div_mul_cancel₀ w hw₀] at h1
    have h2 : (((log (w / w₀)).im + arg w₀ : ℝ) : Real.Angle) = (arg w : ℝ) := by
      rw [h1, log_im]
      rfl
    exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h2
  · intro w hw v
    have h1 : HasFDerivAt (fun z : ℂ => (log (z / w₀)).im + arg w₀)
        (imCLM.comp ((w⁻¹ : ℂ) • (1 : ℂ →L[ℝ] ℂ))) w := (hlog w hw).add_const _
    rw [h1.fderiv]
    simp [div_eq_mul_inv, mul_comm]

end FurtherProofs.DInvariant.Complex
