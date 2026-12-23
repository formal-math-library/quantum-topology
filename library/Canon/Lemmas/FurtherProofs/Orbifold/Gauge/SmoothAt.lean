/-
Rules for sections over orbifolds which are smooth at a point.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Product

/-!
# Smoothness at a point over orbifolds

Sums and products of sections which are smooth at a point are smooth there, and so are their images
under parallel maps.

## Main definition

* `FurtherProofs.Orbifold.IsSmoothFunctionAt`: smoothness of a function at a point.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isSmooth_iff`: smooth sections.
* `FurtherProofs.Orbifold.QuaternionBundle.isSmoothAt_mul`,
  `FurtherProofs.Orbifold.QuaternionBundle.isSmoothAt_inv`: products and inverses.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- The function `f` on an orbifold is smooth at `x`. -/
def IsSmoothFunctionAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (I : ModelWithCorners ℝ E H) [OrbifoldSpace I X] (f : X → V) (x : X) : Prop :=
  ContMDiffAt I 𝓘(ℝ, V) ∞ (f ∘ (proj : Cover I X → X)) (lift x)

theorem IsSmoothFunction.isSmoothFunctionAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → V} (hf : IsSmoothFunction I f) (x : X) : IsSmoothFunctionAt I f x :=
  ContMDiff.contMDiffAt hf

variable {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
  {V'' : Type*} [NormedAddCommGroup V''] [InnerProductSpace ℝ V'']
  {F : MetricBundle T V} {F' : MetricBundle T V'} {F'' : MetricBundle T V''} {f g : X → V}
  {h : X → V'} {x : X} {φ : X → ℝ}

namespace MetricBundle

theorem isSmoothAt_trivial : (trivial T V).IsSmoothAt f x ↔ IsSmoothFunctionAt I f x := Iff.rfl

/-- The length of a section is continuous where the section is smooth. -/
theorem IsSmoothAt.continuousAt_norm (hf : F.IsSmoothAt f x) :
    ContinuousAt (fun y => ‖f y‖) x := by
  have h := InstantonKnot.MetricBundle.IsSmoothAt.continuousAt_norm hf
  rw [ContinuousAt, Function.comp_apply, proj_lift] at h
  rwa [ContinuousAt, ← proj_lift (I := I) x, ← map_proj_nhds, tendsto_map'_iff, proj_lift]

theorem IsSmoothAt.add (hf : F.IsSmoothAt f x) (hg : F.IsSmoothAt g x) :
    F.IsSmoothAt (fun y => f y + g y) x :=
  InstantonKnot.MetricBundle.IsSmoothAt.add hf hg

variable [FiniteDimensional ℝ V]

/-- A section is smooth if it is so at each point. -/
theorem isSmooth_iff [I.Boundaryless] : F.IsSmooth f ↔ ∀ x, F.IsSmoothAt f x :=
  ⟨fun h => h.isSmoothAt, fun h => InstantonKnot.MetricBundle.isSmooth_iff.2 fun _ =>
    isSmoothAt_proj.1 (h _)⟩

theorem IsSmoothAt.smul (hφ : IsSmoothFunctionAt I φ x) (hf : F.IsSmoothAt f x) :
    F.IsSmoothAt (fun y => φ y • f y) x :=
  InstantonKnot.MetricBundle.IsSmoothAt.smul hφ hf

end MetricBundle

variable [FiniteDimensional ℝ V]

theorem IsParallel.isSmoothAt {L : V →ₗ[ℝ] V'} (hL : IsParallel F F' L) (hf : F.IsSmoothAt f x) :
    F'.IsSmoothAt (fun y => L (f y)) x :=
  InstantonKnot.IsParallel.isSmoothAt hL hf

theorem IsParallelPairing.isSmoothAt [FiniteDimensional ℝ V'] {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''}
    (hB : IsParallelPairing F F' F'' B) (hf : F.IsSmoothAt f x) (hh : F'.IsSmoothAt h x) :
    F''.IsSmoothAt (fun y => B (f y) (h y)) x :=
  InstantonKnot.IsParallelPairing.isSmoothAt hB hf hh

namespace QuaternionBundle

variable {Q : QuaternionBundle T} {f g : X → ℍ[ℝ]}

theorem isSmoothAt_mul (hf : Q.IsSmoothAt f x) (hg : Q.IsSmoothAt g x) :
    Q.IsSmoothAt (fun y => f y * g y) x := Q.isParallelPairing_mul.isSmoothAt hf hg

theorem isSmoothAt_inv (hf : Q.IsSmoothAt f x) (h0 : f x ≠ 0) :
    Q.IsSmoothAt (fun y => (f y)⁻¹) x :=
  InstantonKnot.QuaternionBundle.isSmoothAt_inv (Q := Q.onCover) hf
    (by rwa [← proj_lift (I := I) x] at h0)

end QuaternionBundle

end FurtherProofs.Orbifold
