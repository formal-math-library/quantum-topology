/-
Smooth families of gauge transformations over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FamilyTransform
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CovariantForm
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Transform

/-!
# Smooth families of gauge transformations over an orbifold

A smooth family of gauge transformations carries a smooth family of connections to a smooth family.
Its derivative in the parameter is the transform of that of the connections, up to the covariant
derivative of a section.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.isSmoothFamily_gaugeTransform`: the family of the
  transforms.
* `FurtherProofs.Orbifold.QuaternionBundle.fderiv_gaugeTransform`: its derivatives.
-/

open scoped Manifold Quaternion Topology

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {u : P → X → ℍ[ℝ]}
  {A : P → X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {s : P}

/-- The inverses of a smooth family of gauge transformations. -/
theorem isSmoothFamily_inv (hu : F.IsSmoothFamily U u) (hu' : ∀ s ∈ U, u s ∈ F.gaugeGroup) :
    F.IsSmoothFamily U fun s x => (u s x)⁻¹ :=
  InstantonKnot.QuaternionBundle.isSmoothFamily_inv (F := F.onCover) hu fun s hs =>
    comp_proj_mem_gaugeGroup (hu' s hs)

variable [I.Boundaryless] (hU : IsOpen U) (hu : F.IsSmoothFamily U u)
  (hu' : ∀ s ∈ U, u s ∈ F.gaugeGroup) (hA : F.forms.IsSmoothFamily U A)
include hU hu hu' hA

/-- **Smooth families of gauge transformations** act on smooth families of connections. -/
theorem isSmoothFamily_gaugeTransform :
    F.forms.IsSmoothFamily U fun s => F.gaugeTransform (u s) (A s) :=
  (InstantonKnot.QuaternionBundle.isSmoothFamily_gaugeTransform (F := F.onCover) hU hu
    (fun s hs => comp_proj_mem_gaugeGroup (hu' s hs)) hA).congr fun s hs =>
      congrFun (gaugeTransform_comp_proj (hu' s hs).1 (A s))

/-- **The derivative in the parameter** of a smooth family of transforms. -/
theorem fderiv_gaugeTransform (hs : s ∈ U) (v : P) (x : X) :
    fderiv ℝ (fun s => F.gaugeTransform (u s) (A s) x) s v =
      (WithLp.toLp 2 fun i => (u s x)⁻¹ * fderiv ℝ (fun s => A s x) s v i * u s x) +
        F.covForm (F.gaugeTransform (u s) (A s))
          (fun y => (u s y)⁻¹ * fderiv ℝ (fun s => u s y) s v) x := by
  have h := InstantonKnot.QuaternionBundle.fderiv_gaugeTransform (F := F.onCover) hU hu
    (fun s hs => comp_proj_mem_gaugeGroup (hu' s hs)) hA hs v (lift x)
  have h1 : (fun s => F.onCover.gaugeTransform (u s ∘ proj) (A s ∘ proj) (lift x)) =ᶠ[𝓝 s]
      fun s => F.gaugeTransform (u s) (A s) x := by
    filter_upwards [hU.mem_nhds hs] with s hs
    rw [← gaugeTransform_comp_proj (hu' s hs).1, Function.comp_apply, proj_lift]
  have h2 : F.IsSmooth fun y => (u s y)⁻¹ * fderiv ℝ (fun s => u s y) s v :=
    isSmooth_mul (inv_mem_gaugeGroup (hu' s hs)).1 ((hu.fderiv hU v).isSmooth hs)
  have h3 := covForm_proj (F.gaugeTransform (u s) (A s)) (h2.isDiffAt (proj (lift x : Cover I X)))
  rw [h1.fderiv_eq, ← gaugeTransform_comp_proj (hu' s hs).1] at h
  refine h.trans (Eq.trans (congrArg _ h3.symm) ?_)
  simp only [Function.comp_apply, proj_lift]

end FurtherProofs.Orbifold.QuaternionBundle
