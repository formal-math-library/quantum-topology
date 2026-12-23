/-
Gauge transformations as automorphisms of bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Defect
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap

/-!
# Gauge transformations as maps of bundles

Conjugation with a gauge transformation of determinant one is an automorphism of the bundle.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.isBundleMap_of_mem_gaugeGroup`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T} {u : M → ℍ[ℝ]}

/-- **Conjugation with a gauge transformation** is an automorphism of the bundle. -/
theorem isBundleMap_of_mem_gaugeGroup (hu : u ∈ F.gaugeGroup)
    {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : ∀ x q, (U x).symm q = (u x)⁻¹ * q * u x) :
    F.IsBundleMap F (.refl M) U (fun _ => 1) (F.gaugeTransform u 0) := by
  have h0 := ne_zero_of_mem_gaugeGroup hu
  have hU' (x : M) (q : ℍ[ℝ]) : U x q = u x * q * (u x)⁻¹ := by
    rw [← LinearIsometryEquiv.eq_symm_apply, hU]
    simp [mul_assoc, h0]
  refine ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun {y} i _ => ?_, fun x p q => ?_,
    fun k l x _ hk hl => contMDiffAt_clm_of_apply fun v => ?_, fun x i => ?_,
      fun {x φ} i _ hφ => ?_⟩
  · show mfderiv I I id y _ = _
    simp [Matrix.one_apply]
    rfl
  · simp [hU', mul_assoc, h0]
  · have h1 : F.IsSmoothAt (fun y => (F.turn l y).symm v) x := (MetricBundle.isSmoothAt_iff hl).2
      ((contMDiffAt_const (c := v)).congr_of_eventuallyEq (.of_forall fun y =>
        (F.turn l y).apply_symm_apply v))
    refine ((MetricBundle.isSmoothAt_iff hk).1 (isSmoothAt_mul (isSmoothAt_mul
      (hu.1.isSmoothAt x) h1) (isSmoothAt_inv (hu.1.isSmoothAt x) (h0 x)))).congr_of_eventuallyEq
        (.of_forall fun y => ?_)
    exact congrArg (F.turn k y) (hU' y _)
  · have h1 := MetricBundle.frameDeriv_inner (i := i) (hu.1.isDiffAt x) (hu.1.isDiffAt x)
    simp only [real_inner_self_eq_norm_sq, hu.2, one_pow, frameDeriv_fun_const] at h1
    have h2 : (u x)⁻¹ = star (u x) := inv_eq_of_mul_eq_one_right (by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu.2, one_mul,
        Quaternion.coe_one])
    rw [gaugeTransform_apply, Pi.zero_apply, PiLp.zero_apply, mul_zero, zero_mul, zero_add, h2]
    simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star] at h1 ⊢
    linarith
  · have h1 := (isSmoothAt_inv (hu.1.isSmoothAt x) (h0 x)).isDiffAt
    simp only [hU]
    refine (deriv_mul (isDiffAt_mul h1 hφ) (hu.1.isDiffAt x)).trans ?_
    rw [deriv_mul h1 hφ, deriv_inv (hu.1.isSmoothAt x) (h0 x), gaugeTransform_apply]
    simp [Matrix.one_apply, Ring.lie_def, mul_assoc, add_mul, h0]
    abel

end FurtherProofs.InstantonKnot.QuaternionBundle
