/-
Sections of a bundle divided by their norm.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SmoothAt

/-!
# Sections of length one

A section without zeros, divided by its norm, is a section of length one.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsSmoothAt.inv_norm_smul`: it is smooth.
* `FurtherProofs.InstantonKnot.MetricBundle.deriv_inv_norm_smul`: its derivatives.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {u : M → V} {x : M}

/-- A section divided by its norm is smooth. -/
theorem IsSmoothAt.inv_norm_smul (hu : F.IsSmoothAt u x) (h0 : u x ≠ 0) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y => ‖u y‖⁻¹) x ∧ F.IsSmoothAt (fun y => ‖u y‖⁻¹ • u y) x := by
  have h1 : F.read (T.index x) u x ≠ 0 := (map_ne_zero_iff _ (F.turn _ x).injective).2 h0
  have h2 : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => ‖u y‖⁻¹) x := by
    refine ((((contDiffAt_norm ℝ h1).inv (norm_ne_zero_iff.2 h1)).comp_contMDiffAt
      hu)).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    exact congrArg Inv.inv ((F.turn _ y).norm_map _).symm
  exact ⟨h2, hu.smul h2⟩

/-- The derivative of a section divided by its norm. -/
theorem deriv_inv_norm_smul (hu : F.IsSmoothAt u x) (h0 : u x ≠ 0) (i : Fin n) :
    F.deriv i (fun y => ‖u y‖⁻¹ • u y) x = ‖u x‖⁻¹ • (F.deriv i u x -
      ⟪‖u x‖⁻¹ • u x, F.deriv i u x⟫ • ‖u x‖⁻¹ • u x) := by
  obtain ⟨hφ, hg⟩ := hu.inv_norm_smul h0
  have h1 : ⟪F.deriv i (fun y => ‖u y‖⁻¹ • u y) x, ‖u x‖⁻¹ • u x⟫ = 0 := by
    have h2 : (fun y => ⟪‖u y‖⁻¹ • u y, ‖u y‖⁻¹ • u y⟫) =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [hu.continuousAt_norm.eventually_ne (norm_ne_zero_iff.2 h0)] with y hy
      rw [real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy, one_pow]
    have h3 := MetricBundle.frameDeriv_inner (i := i) hg.isDiffAt hg.isDiffAt
    have h4 : frameDeriv T.frame i (fun y => ⟪‖u y‖⁻¹ • u y, ‖u y‖⁻¹ • u y⟫) x = 0 := by
      rw [← frameDeriv_fun_const T.frame i (1 : ℝ) x]
      exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (T.frame i x)) h2.mfderiv_eq
    rw [h4, real_inner_comm, ← two_mul, eq_comm, mul_eq_zero, or_iff_right two_ne_zero] at h3
    rwa [real_inner_comm]
  have h2 := MetricBundle.deriv_smul (i := i) (hφ.mdifferentiableAt (by simp)) hu.isDiffAt
  set a := frameDeriv T.frame i (fun y => ‖u y‖⁻¹) x
  have h3 : ‖u x‖ ≠ 0 := norm_ne_zero_iff.2 h0
  rw [h2, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at h1
  have h4 : a = -(‖u x‖⁻¹ * ‖u x‖⁻¹ * ⟪‖u x‖⁻¹ • u x, F.deriv i u x⟫) := by
    rw [real_inner_comm]
    field_simp at h1 ⊢
    linarith
  rw [h2, h4]
  module

end FurtherProofs.InstantonKnot.MetricBundle
