/-
Constant gauge transformations of pairs.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Sum
import Canon.MonopoleFloer.Configuration
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Constant gauge transformations

A constant gauge transformation changes only the spinor of a pair.  Complex numbers which tend to a
positive one are turned to the real axis by phases which tend to one.

## Main results

* `FurtherProofs.MonopoleKnot.gaugeField_const`: constant gauge transformations.
* `FurtherProofs.MonopoleKnot.exists_phase_seq`: the phases.
-/

open scoped ContDiff Topology
open Set Manifold SeibergWitten Filter
open MonopoleFloer (IsSmoothField gradient gaugeGroup gaugeField fieldNorm HasFlatConnection)

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

namespace FurtherProofs.MonopoleKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {ξ : Y → Fin 3 → ℝ}

/-- A constant gauge transformation changes only the spinor. -/
theorem gaugeField_const (z : ℂ) (x : MonopoleFloer.Field Y) :
    gaugeField he u (fun _ => z) x =
      (x.1, fun y => spinorSMul (direction he u y) z (x.2 y)) := by
  refine Prod.ext (funext fun y => funext fun k => ?_) rfl
  simp [gaugeField, frameDeriv_fun_const]

variable [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]

/-- Numbers close to a positive one are turned to the real axis by phases close to one. -/
theorem exists_phase_seq {a b : ℕ → ℝ} {A : ℝ} (hA : 0 < A) (ha : Tendsto a atTop (𝓝 A))
    (hb : Tendsto b atTop (𝓝 0)) : ∃ θ : ℕ → ℂ, (∀ n, ‖θ n‖ = 1) ∧
      (∀ n, (θ n).re * b n + (θ n).im * a n = 0) ∧ Tendsto θ atTop (𝓝 1) := by
  set z : ℕ → ℂ := fun n => a n + b n * Complex.I
  have hz : Tendsto z atTop (𝓝 A) := by
    simpa using ((Complex.continuous_ofReal.tendsto A).comp ha).add
      (((Complex.continuous_ofReal.tendsto 0).comp hb).mul_const Complex.I)
  refine ⟨fun n => Complex.exp ((-(z n).arg : ℝ) * Complex.I),
    fun n => Complex.norm_exp_ofReal_mul_I _, fun n => ?_, ?_⟩
  · have h1 : Complex.exp ((-(z n).arg : ℝ) * Complex.I) * z n = ‖z n‖ := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (z n)]
      rw [mul_left_comm, ← Complex.exp_add]
      simp
    simpa [z] using congrArg Complex.im h1
  · have h1 := (Complex.continuousAt_arg (Complex.ofReal_mem_slitPlane.2 hA)).tendsto.comp hz
    rw [Complex.arg_ofReal_of_nonneg hA.le] at h1
    have h2 : Continuous fun t : ℝ => Complex.exp ((-t : ℝ) * Complex.I) := by fun_prop
    have h3 := (h2.tendsto 0).comp h1
    rwa [neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h3

end FurtherProofs.MonopoleKnot
