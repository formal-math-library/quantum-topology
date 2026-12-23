/-
The curvature of the transforms of a connection.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CurvatureForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormsParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Transform

/-!
# The curvature under gauge transformations

Gauge transformations conjugate the curvature, hence preserve its norm.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.curvature_gaugeTransform`: the curvature of the
  transform of a connection.
* `FurtherProofs.InstantonKnot.QuaternionBundle.energyDensity_gaugeTransform`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.chargeDensity_gaugeTransform`: energy and charge.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {x : M}

namespace QuaternionBundle

variable {F : QuaternionBundle T} {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : M → ℍ[ℝ]}

theorem covForm_zero (f : M → ℍ[ℝ]) : F.covForm 0 f = F.gradient f := by
  funext y
  ext i : 1
  simp [covForm_apply, Ring.lie_def]

variable [FiniteDimensional ℝ E]

/-- The transform of a connection is differentiable. -/
theorem isDiffAt_gaugeTransform (hA : F.forms.IsDiffAt A x) (hu : F.IsSmoothAt u x)
    (h0 : u x ≠ 0) : F.forms.IsDiffAt (F.gaugeTransform u A) x := by
  have h1 := (F.isParallelPairing_mul.flip.forms.isDiffAt hu.isDiffAt hA).add hu.gradient.isDiffAt
  have h2 := F.isParallelPairing_mul.forms.isDiffAt (isSmoothAt_inv hu h0).isDiffAt h1
  have h3 : F.gaugeTransform u A = fun y => (mapForm n ∘ₗ LinearMap.mul ℝ ℍ[ℝ]) (u y)⁻¹
      ((mapForm n ∘ₗ (LinearMap.mul ℝ ℍ[ℝ]).flip) (u y) (A y) + F.gradient u y) := by
    funext y
    ext i : 1
    simp [gaugeTransform_apply, mul_assoc]
  rw [h3]
  exact h2

variable [BoundarylessManifold I M]

/-- **The curvature of the transform of a connection.** -/
theorem curvature_gaugeTransform (hA : F.forms.IsDiffAt A x) (hu : F.IsSmoothAt u x)
    (h0 : u x ≠ 0) (i j : Fin n) :
    F.curvature (F.gaugeTransform u A) i j x = (u x)⁻¹ * F.curvature A i j x * u x := by
  set B := F.gaugeTransform u A with hB
  have hBd : F.forms.IsDiffAt B x := isDiffAt_gaugeTransform hA hu h0
  have h1 := F.isParallelPairing_mul.extDeriv hu.isDiffAt hBd (i := i) (j := j)
  have h2 := F.isParallelPairing_mul.flip.extDeriv hu.isDiffAt hA (i := i) (j := j)
  have h3 : F.extDeriv (F.gradient u) i j x = ⁅F.curvature 0 i j x, u x⁆ := by
    rw [← covForm_zero, ← covExtDeriv_zero]
    exact covExtDeriv_covForm (MetricBundle.isSmooth_zero.isDiffAt x) hu i j
  have h4 : (fun y => mapForm n (LinearMap.mul ℝ ℍ[ℝ] (u y)) (B y)) =ᶠ[𝓝 x]
      fun y => mapForm n ((LinearMap.mul ℝ ℍ[ℝ]).flip (u y)) (A y) + F.gradient u y := by
    filter_upwards [hu.continuousAt_norm.eventually_ne (norm_ne_zero_iff.2 h0)] with y hy
    ext i : 1
    simp [hB, gaugeTransform_apply, mul_add, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.1 hy)]
  have h5 : F.extDeriv (fun y => mapForm n (LinearMap.mul ℝ ℍ[ℝ] (u y)) (B y)) i j x =
      F.extDeriv (fun y => mapForm n ((LinearMap.mul ℝ ℍ[ℝ]).flip (u y)) (A y)) i j x +
        F.extDeriv (F.gradient u) i j x := by
    have h : F.forms.IsDiffAt (fun y => mapForm n ((LinearMap.mul ℝ ℍ[ℝ]).flip (u y)) (A y)) x :=
      F.isParallelPairing_mul.flip.forms.isDiffAt hu.isDiffAt hA
    simp only [MetricBundle.extDeriv, MetricBundle.deriv_congr_of_eventuallyEq h4]
    rw [MetricBundle.deriv_add h hu.gradient.isDiffAt, MetricBundle.deriv_add h
      hu.gradient.isDiffAt]
    exact add_sub_add_comm _ _ _ _
  have h6 (i : Fin n) : u x * B x i = A x i * u x + F.deriv i u x := congrFun
    (congrArg WithLp.ofLp h4.self_of_nhds) i
  rw [h1, h2, h3] at h5
  rw [curvature_eq hBd, curvature_eq hA, mul_assoc, ← mul_right_inj' h0, mul_inv_cancel_left₀ h0]
  simp only [LinearMap.mul_apply', LinearMap.flip_apply, Ring.lie_def] at h5 ⊢
  have h7 (i j : Fin n) : u x * (B x i * B x j) =
      A x i * (A x j * u x + F.deriv j u x) + F.deriv i u x * B x j := by
    rw [← mul_assoc, h6, add_mul, mul_assoc, h6]
  linear_combination (norm := noncomm_ring) h5 + h7 i j - h7 j i

/-- The norm of the curvature does not change. -/
theorem norm_curvature_gaugeTransform (hA : F.forms.IsDiffAt A x) (hu : F.IsSmoothAt u x)
    (h0 : u x ≠ 0) (i j : Fin n) :
    ‖F.curvature (F.gaugeTransform u A) i j x‖ = ‖F.curvature A i j x‖ := by
  rw [curvature_gaugeTransform hA hu h0, norm_mul, norm_mul, norm_inv, mul_right_comm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 h0), one_mul]

section Four

variable {T : MetricFrame I M 4} {F : QuaternionBundle T} {A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}

/-- **The self-dual curvature of the transform of a connection.** -/
theorem selfDualCurvature_gaugeTransform (hA : F.forms.IsDiffAt A x) (hu : F.IsSmoothAt u x)
    (h0 : u x ≠ 0) (i : Fin 3) : F.selfDualCurvature (F.gaugeTransform u A) i x =
      (u x)⁻¹ * F.selfDualCurvature A i x * u x := by
  simp only [selfDualCurvature, PropertyP.selfDual, curvature_gaugeTransform hA hu h0, mul_add,
    add_mul]

/-- **The energy does not change under gauge transformations.** -/
theorem energyDensity_gaugeTransform (hA : F.forms.IsDiffAt A x) (hu : F.IsSmoothAt u x)
    (h0 : u x ≠ 0) : F.energyDensity (F.gaugeTransform u A) x = F.energyDensity A x := by
  simp only [energyDensity, norm_curvature_gaugeTransform hA hu h0]

/-- **The charge does not change under gauge transformations.** -/
theorem chargeDensity_gaugeTransform (hA : F.forms.IsDiffAt A x) (hu : F.IsSmoothAt u x)
    (h0 : u x ≠ 0) : F.chargeDensity (F.gaugeTransform u A) x = F.chargeDensity A x := by
  have h (i : Fin 3) : ‖F.selfDualCurvature (F.gaugeTransform u A) i x‖ =
      ‖F.selfDualCurvature A i x‖ := by
    rw [selfDualCurvature_gaugeTransform hA hu h0, norm_mul, norm_mul, norm_inv, mul_right_comm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h0), one_mul]
  have h1 := F.energyDensity_eq (F.gaugeTransform u A) x
  rw [energyDensity_gaugeTransform hA hu h0, F.energyDensity_eq A x] at h1
  simp only [h] at h1
  linarith

end Four

end QuaternionBundle

end FurtherProofs.InstantonKnot
