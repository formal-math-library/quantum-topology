/-
The number of the kernel of a spectral curve on the square torus.
-/
import Canon.Lemmas.FurtherTheory.NonperturbativeKernel
import Canon.Lemmas.FurtherTheory.TorusRoot.Path
import Canon.Lemmas.TopologicalRecursion.SquareLatticeTheta

/-!
# The number of the kernel near a ramification point on the square torus

The paths lead from `i / 2 + p s` to `i / 2 + p` and from the image of the first point to that of
the second, where `s` tends to `0`.

## Main results

* `FurtherTheory.TorusRoot.exists_tendsto_kernel`: the limit of the number of the kernel, times the
  coordinate.
-/

noncomputable section

open Filter Set TopologicalRecursion
open scoped Topology Manifold

namespace FurtherTheory.TorusRoot

open TopologicalRecursion.SquareTorusCurve Manifold Manifold.SquareTorus EynardOrantin.Torus
open SquareTorus

attribute [local instance] riemannSurface

variable {p : ℝ}

/-- The integral of `v du` along the parts of the path and of its image. -/
theorem tendsto_action {v : ℝ → ℂ} (hv : IsLogBranch ℓ (path p) v) : Tendsto (fun s =>
    (∫ t in (0 : ℝ)..1, cut s v t * formAlong curve.du (cut s (path p)) t) +
      ∫ t in (0 : ℝ)..1, -cut s v t * formAlong curve.du (translation ∘ cut s (path p)) t)
    (𝓝[>] 0) (𝓝 (2 * ∫ t in (0 : ℝ)..1, v t * formAlong curve.du (path p) t)) := by
  have hc : Continuous fun t => ((deriv (potential p) t : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_iff_continuousAt.2 fun t =>
      (analyticAt_potential p t).deriv.continuousAt)
  have h0 : ContinuousOn (fun t => v t * formAlong curve.du (path p) t) (Icc 0 1) := by
    simp only [formAlong_path]
    exact hv.1.mul hc.continuousOn
  have h1 : Tendsto (fun s => ∫ t in s..1, v t * formAlong curve.du (path p) t) (𝓝[>] 0)
      (𝓝 (∫ t in (0 : ℝ)..1, v t * formAlong curve.du (path p) t)) := by
    have h2 := intervalIntegral.continuousOn_primitive_interval_left (μ := MeasureTheory.volume)
      (a := 0) (b := 1) (f := fun t => v t * formAlong curve.du (path p) t)
      (by rw [uIcc_of_le zero_le_one]; exact h0.integrableOn_Icc)
    rw [uIcc_of_le zero_le_one] at h2
    exact (h2 0 ⟨le_rfl, zero_le_one⟩).mono_left (nhdsWithin_le_iff.2 (Icc_mem_nhdsGT zero_lt_one))
  refine (h1.const_mul 2).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  have h2 := integral_mul_formAlong_cut ⟨hs.1.le, hs.2.le⟩ (fun t => -v t) curve.du
    (translation ∘ path p)
  rw [integral_mul_formAlong_cut ⟨hs.1.le, hs.2.le⟩, two_mul]
  refine congrArg _ (Eq.trans ?_ h2.symm)
  refine intervalIntegral.integral_congr fun t _ => ?_
  show _ = -v t * formAlong curve.du (translation ∘ path p) t
  rw [formAlong_translation, formAlong_path]
  ring

/-- The integral of `dz` along the parts of the path and of its image. -/
theorem integralAlong_parts {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    integralAlong (fun _ => 1) (cut s (path p)) +
      integralAlong (fun _ => 1) (translation ∘ cut s (path p)) = 2 * p * (1 - s) := by
  have h1 : integralAlong (fun _ => 1) (translation ∘ cut s (path p)) =
      ∫ t in s..1, formAlong (fun _ => 1) (loop (Complex.I / 2 + 1 / 2) p) t := by
    rw [← translation_comp_loop]
    exact integralAlong_cut ⟨hs.1.le, hs.2.le⟩ (fun _ => 1) (translation ∘ path p)
  rw [h1, integralAlong_cut ⟨hs.1.le, hs.2.le⟩, path]
  simp only [formAlong_loop, one_mul, intervalIntegral.integral_const, Complex.real_smul]
  push_cast
  ring

/-- The integral of `dz` along a straight path. -/
theorem integralAlong_loop (c : ℂ) (p : ℝ) : integralAlong (fun _ => 1) (loop c p) = p := by
  refine (intervalIntegral.integral_congr fun t _ => formAlong_loop (fun _ => 1) c p t).trans ?_
  simp

/-- The integral of `dz` along the path and its image. -/
theorem integralAlong_path (p : ℝ) :
    integralAlong (fun _ => 1) (path p) + integralAlong (fun _ => 1) (translation ∘ path p) =
      2 * p := by
  rw [path, translation_comp_loop, integralAlong_loop, integralAlong_loop, two_mul]

/-- The number of the kernel for the parts of the path and of its image, times the coordinate, has
a limit: the theta functions are taken at `ζ` and at `ζ + 2p`, and up to these and the integral of
`v du` it is a constant that depends on the path only. -/
theorem exists_tendsto_kernel (hp : 0 < p) (hp' : p < 1 / 2) : ∃ C : ℂ, C ≠ 0 ∧
    ∀ (vA vB : Fin 1 → ℝ → ℂ) (v : ℝ → ℂ)
      (h : ∀ i, IsLogBranch ℓ (cycleA (3 / 4) i) (vA i) ∧ IsLogBranch ℓ (cycleB (1 / 4) i) (vB i))
      (_ : IsLogBranch ℓ (path p) v) (hv : ∀ s k, IsLogBranch ℓ
        (![cut s (path p), translation ∘ cut s (path p)] k) (![cut s v, -cut s v] k))
      (ν : Fin 1 → ℂ) (ħ : ℂ),
      let ζ := thetaArgument !![Complex.I]
        (fun i => ∫ t in (0 : ℝ)..1, vA i t * formAlong curve.du (cycleA (3 / 4) i) t)
        (fun i => ∫ t in (0 : ℝ)..1, vB i t * formAlong curve.du (cycleB (1 / 4) i) t) ħ 0
      Tendsto (fun s => coordinate p s * (nonperturbativeKernel curve h (hv s) 0 ν ħ).1) (𝓝[>] 0)
        (𝓝 (C * Complex.exp (2 * (∫ t in (0 : ℝ)..1, v t * formAlong curve.du (path p) t) / ħ) *
          (jacobiTheta₂ (ζ + 2 * p + ν 0) Complex.I / jacobiTheta₂ (ζ + ν 0) Complex.I))) := by
  obtain ⟨C, hC, h1⟩ := exists_tendsto_coordinate_mul_primeFactor hp hp'
  refine ⟨C, hC, fun vA vB v h hv0 hv ν ħ => ?_⟩
  intro ζ
  have h2 : Tendsto (fun s : ℝ => jacobiTheta₂ (ζ + 2 * p * (1 - s) + ν 0) Complex.I) (𝓝[>] 0)
      (𝓝 (jacobiTheta₂ (ζ + 2 * p + ν 0) Complex.I)) := by
    have h3 : ContinuousAt (fun s : ℝ => jacobiTheta₂ (ζ + 2 * p * (1 - s) + ν 0) Complex.I) 0 :=
      ContinuousAt.comp (g := fun w => jacobiTheta₂ w Complex.I)
        (f := fun s : ℝ => ζ + 2 * p * (1 - (s : ℂ)) + ν 0)
        (differentiableAt_jacobiTheta₂_fst _ (by simp)).continuousAt (by fun_prop)
    simpa using h3.tendsto.mono_left nhdsWithin_le_nhds
  refine ((h1.mul ((tendsto_action hv0).div_const ħ).cexp).mul
    (h2.div_const (jacobiTheta₂ (ζ + ν 0) Complex.I))).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  rw [nonperturbativeKernel_eq _ _ _ _ _ _ (isPeriodData _ _)]
  simp only [Fin.sum_univ_two, SquareLatticeTheta.eq_jacobiTheta₂]
  rw [← integralAlong_parts hs, mul_assoc (coordinate p s), mul_assoc (coordinate p s),
    mul_comm (primeFactor _ _)]
  rfl

end FurtherTheory.TorusRoot

end
