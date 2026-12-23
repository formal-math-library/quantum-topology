/-
The curvature of the transforms of a connection over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Density
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CurvatureForm
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Transform

/-!
# The curvature under gauge transformations over orbifolds

Gauge transformations conjugate the curvature, hence preserve its norm.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.curvature_gaugeTransform`: the curvature of the
  transform of a connection.
* `FurtherProofs.Orbifold.QuaternionBundle.energyDensity_gaugeTransform`,
  `FurtherProofs.Orbifold.QuaternionBundle.chargeDensity_gaugeTransform`: energy and charge.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {x : X} {F : QuaternionBundle T}
  {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : X → ℍ[ℝ]}

theorem covForm_zero (f : X → ℍ[ℝ]) : F.covForm 0 f = F.gradient f := by
  funext y
  ext i : 1
  simp [covForm_apply, Ring.lie_def]

variable [I.Boundaryless]

/-- The transform of a connection is differentiable. -/
theorem isDiffAt_gaugeTransform (hA : F.forms.IsDiffAt A x) (hu : F.IsSmoothAt u x)
    (h0 : u x ≠ 0) : F.forms.IsDiffAt (F.gaugeTransform u A) x := by
  have h1 := (F.isParallelPairing_mul.flip.forms.isDiffAt hu.isDiffAt hA).add hu.gradient.isDiffAt
  have h2 := F.isParallelPairing_mul.forms.isDiffAt (isSmoothAt_inv hu h0).isDiffAt h1
  have h3 : F.gaugeTransform u A = fun y =>
      (InstantonKnot.mapForm n ∘ₗ LinearMap.mul ℝ ℍ[ℝ]) (u y)⁻¹
        ((InstantonKnot.mapForm n ∘ₗ (LinearMap.mul ℝ ℍ[ℝ]).flip) (u y) (A y) +
          F.gradient u y) := by
    funext y
    ext i : 1
    simp [gaugeTransform_apply, mul_assoc]
  rw [h3]
  exact h2

/-- **The curvature of the transform of a connection.** -/
theorem curvature_gaugeTransform (hA : F.forms.IsDiffAt A x) (hu : F.IsSmoothAt u x)
    (h0 : u x ≠ 0) (i j : Fin n) :
    F.curvature (F.gaugeTransform u A) i j x = (u x)⁻¹ * F.curvature A i j x * u x := by
  have h1 : F.gaugeTransform u A ∘ proj =ᶠ[𝓝 (lift x)]
      F.onCover.gaugeTransform (u ∘ proj) (A ∘ proj) :=
    (eventually_lift hu.eventually_isDiffAt).mono fun y hy => gaugeTransform_proj hy A
  have h2 := InstantonKnot.QuaternionBundle.curvature_gaugeTransform (F := F.onCover) (x := lift x)
    (u := u ∘ proj) hA.lift hu (by rwa [Function.comp_apply, proj_lift]) i j
  rw [← InstantonKnot.QuaternionBundle.curvature_congr h1, Function.comp_apply, proj_lift] at h2
  exact h2

/-- The norm of the curvature does not change. -/
theorem norm_curvature_gaugeTransform (hA : F.forms.IsDiffAt A x) (hu : F.IsSmoothAt u x)
    (h0 : u x ≠ 0) (i j : Fin n) :
    ‖F.curvature (F.gaugeTransform u A) i j x‖ = ‖F.curvature A i j x‖ := by
  rw [curvature_gaugeTransform hA hu h0, norm_mul, norm_mul, norm_inv, mul_right_comm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 h0), one_mul]

section Four

variable {T : MetricFrame I X 4} {F : QuaternionBundle T} {A : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}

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

end FurtherProofs.Orbifold.QuaternionBundle
