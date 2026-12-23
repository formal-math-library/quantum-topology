/-
The curvature of connections over orbifolds and covariant derivatives.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CurvatureForm
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CovariantForm
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Curvature

/-!
# The curvature and the exterior derivative over orbifolds

The curvature of a connection over an orbifold is the commutator of covariant derivatives.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.covExtDeriv_covForm`: the curvature is the commutator
  of covariant derivatives.
* `FurtherProofs.Orbifold.QuaternionBundle.re_curvature`: the curvature is imaginary.
* `FurtherProofs.Orbifold.QuaternionBundle.curvature_add`: the curvature of a sum.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {A a : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {f : X → ℍ[ℝ]} {x : X}

/-- The curvature of a connection is imaginary. -/
theorem re_curvature (hA : ∀ x i, (A x i).re = 0) (hd : F.forms.IsDiffAt A x) (i j : Fin n) :
    (F.curvature A i j x).re = 0 :=
  InstantonKnot.QuaternionBundle.re_curvature (F := F.onCover) (fun y => hA (proj y)) hd.lift i j

variable [I.Boundaryless]

/-- **The curvature as the commutator of covariant derivatives.** -/
theorem covExtDeriv_covForm (hA : F.forms.IsDiffAt A x) (hf : F.IsSmoothAt f x) (i j : Fin n) :
    F.covExtDeriv A (F.covForm A f) i j x = ⁅F.curvature A i j x, f x⁆ := by
  have h := InstantonKnot.QuaternionBundle.covExtDeriv_covForm (F := F.onCover) hA.lift hf i j
  have h1 : F.covForm A f ∘ proj =ᶠ[𝓝 (lift x)] F.onCover.covForm (A ∘ proj) (f ∘ proj) :=
    (eventually_lift hf.eventually_isDiffAt).mono fun y hy => covForm_proj A hy
  rw [covExtDeriv_eq, InstantonKnot.QuaternionBundle.covExtDeriv,
    InstantonKnot.MetricBundle.extDeriv, InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq h1,
    InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq h1, h1.self_of_nhds]
  refine h.trans ?_
  rw [Function.comp_apply, proj_lift]
  rfl

/-- **The curvature of the sum of a connection and a one-form.** -/
theorem curvature_add (hA : F.forms.IsDiffAt A x) (ha : F.forms.IsDiffAt a x) (i j : Fin n) :
    F.curvature (fun y => A y + a y) i j x =
      F.curvature A i j x + F.covExtDeriv A a i j x + ⁅a x i, a x j⁆ := by
  rw [curvature_eq (hA.add ha), curvature_eq hA, covExtDeriv, MetricBundle.extDeriv,
    MetricBundle.deriv_add hA ha, MetricBundle.deriv_add hA ha]
  simp only [PiLp.add_apply, Ring.lie_def, MetricBundle.extDeriv]
  noncomm_ring

end FurtherProofs.Orbifold.QuaternionBundle
