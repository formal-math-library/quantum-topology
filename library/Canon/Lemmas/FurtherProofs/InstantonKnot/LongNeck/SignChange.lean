/-
Gauge transformations of a cylinder with different signs at both ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Transform
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Changes of sign on a cylinder

If two ends of one connected manifold are joined by a neck, the connections on the neck can be glued
in two ways, which differ by the sign at one of the ends.  If the bundle over the slice has an
imaginary section without zeros, then a gauge transformation of the cylinder is `1` at one end and
`-1` at the other: it turns from `1` to `-1` in the direction of the section.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_signChange`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} {F : QuaternionBundle T} {ν : N → ℍ[ℝ]}

/-- **Changes of sign.** -/
theorem exists_signChange (hν : F.IsSmooth ν) (h0 : ∀ y, (ν y).re = 0) (h1 : ∀ y, ‖ν y‖ = 1) :
    ∃ g ∈ F.cylinder.gaugeGroup, ∀ t y, (t ≤ 0 → g (t, y) = 1) ∧ (1 ≤ t → g (t, y) = -1) := by
  set θ : ℝ → ℝ := fun t => Real.pi * Real.smoothTransition t
  have hθ : ContDiff ℝ ∞ θ := contDiff_const.mul Real.smoothTransition.contDiff
  refine ⟨fun p => Real.cos (θ p.1) • (1 : ℍ[ℝ]) + Real.sin (θ p.1) • ν p.2, ⟨?_, fun p => ?_⟩,
    fun t y => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · have h2 : F.cylinder.IsSmooth fun p => ν p.2 := fun k =>
      (hν k).comp contMDiff_snd.contMDiffOn fun _ hp => hp
    exact (isSmooth_one.smul ((Real.contDiff_cos.comp hθ).contMDiff.comp contMDiff_fst)).add
      (h2.smul ((Real.contDiff_sin.comp hθ).contMDiff.comp contMDiff_fst))
  · have h2 : ⟪(1 : ℍ[ℝ]), ν p.2⟫ = 0 := by simp [Quaternion.inner_def, h0]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, h2, norm_smul, norm_smul,
      norm_one, h1, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, one_pow,
      mul_zero, mul_zero, mul_zero, add_zero]
    exact Real.cos_sq_add_sin_sq _
  · simp [θ, Real.smoothTransition.zero_of_nonpos ht]
  · simp [θ, Real.smoothTransition.one_of_one_le ht]

end FurtherProofs.InstantonKnot.QuaternionBundle
