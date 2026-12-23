/-
Derivatives of functions along the frame of a Riemannian orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Identification
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cylinder

/-!
# Derivatives of functions on Riemannian orbifolds

The derivative of a function along the frame at a point is that on the manifold at the chosen point
over it, so it obeys the same rules.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.frameDeriv_congr`: functions which agree near the point.
* `FurtherProofs.Orbifold.MetricFrame.frameDeriv_fun_bilin`: the Leibniz rule.
* `FurtherProofs.Orbifold.MetricFrame.frameDeriv_comp_real`: functions of a function.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {x : X}

theorem IsDiffFunctionAt.mdifferentiableAt {f : X → V} (hf : IsDiffFunctionAt I f x) :
    MDifferentiableAt I 𝓘(ℝ, V) (f ∘ (proj : Cover I X → X)) (lift x) :=
  ContMDiffAt.mdifferentiableAt hf one_ne_zero

namespace MetricFrame

variable (T : MetricFrame I X n) (i : Fin n)

theorem frameDeriv_congr {f g : X → V} (h : f =ᶠ[𝓝 x] g) :
    T.frameDeriv i f x = T.frameDeriv i g x := by
  have h1 : f ∘ proj =ᶠ[𝓝 (lift x : Cover I X)] g ∘ proj :=
    (continuous_proj (I := I).tendsto _).eventually (p := fun x => f x = g x) (by rwa [proj_lift])
  exact congrArg (fun L : TangentSpace I (lift x : Cover I X) →L[ℝ] V =>
    L (T.cover.frame i (lift x))) (h1.mfderiv_eq (I := I) (I' := 𝓘(ℝ, V)))

theorem frameDeriv_eq_zero_of_notMem_tsupport {f : X → V} (hx : x ∉ tsupport f) :
    T.frameDeriv i f x = 0 := by
  rw [T.frameDeriv_congr i (notMem_tsupport_iff_eventuallyEq.1 hx)]
  exact Manifold.frameDeriv_fun_const _ _ (0 : V) _

theorem frameDeriv_fun_const (c : V) (x : X) : T.frameDeriv i (fun _ => c) x = 0 :=
  Manifold.frameDeriv_fun_const _ _ c _

theorem frameDeriv_fun_add {f g : X → V} (hf : IsDiffFunctionAt I f x)
    (hg : IsDiffFunctionAt I g x) :
    T.frameDeriv i (fun y => f y + g y) x = T.frameDeriv i f x + T.frameDeriv i g x :=
  Manifold.frameDeriv_fun_add _ _ hf.mdifferentiableAt hg.mdifferentiableAt

theorem frameDeriv_finsetSum {κ : Type*} (s : Finset κ) {f : κ → X → V}
    (hf : ∀ k ∈ s, IsDiffFunctionAt I (f k) x) :
    T.frameDeriv i (fun x => ∑ k ∈ s, f k x) x = ∑ k ∈ s, T.frameDeriv i (f k) x :=
  Manifold.frameDeriv_finsetSum _ _ s fun k hk => (hf k hk).mdifferentiableAt

/-- The derivative commutes with continuous linear maps. -/
theorem frameDeriv_clm_apply (L : V →L[ℝ] W) {f : X → V} (hf : IsDiffFunctionAt I f x) :
    T.frameDeriv i (fun y => L (f y)) x = L (T.frameDeriv i f x) :=
  Manifold.frameDeriv_clm_apply _ _ L hf.mdifferentiableAt

/-- The Leibniz rule. -/
theorem frameDeriv_fun_bilin (B : V →L[ℝ] W →L[ℝ] Z) {f : X → V} {g : X → W}
    (hf : IsDiffFunctionAt I f x) (hg : IsDiffFunctionAt I g x) :
    T.frameDeriv i (fun y => B (f y) (g y)) x =
      B (T.frameDeriv i f x) (g x) + B (f x) (T.frameDeriv i g x) := by
  have h := Manifold.frameDeriv_fun_bilin T.cover.frame i B hf.mdifferentiableAt
    hg.mdifferentiableAt
  rwa [Function.comp_apply, Function.comp_apply, proj_lift] at h

theorem frameDeriv_fun_mul {f g : X → ℝ} (hf : IsDiffFunctionAt I f x)
    (hg : IsDiffFunctionAt I g x) : T.frameDeriv i (fun y => f y * g y) x =
      f x * T.frameDeriv i g x + T.frameDeriv i f x * g x :=
  (T.frameDeriv_fun_bilin i (.mul ℝ ℝ) hf hg).trans (add_comm _ _)

/-- The derivative of a field of linear maps at a vector. -/
theorem frameDeriv_fun_apply_const {A : X → V →L[ℝ] W} (hA : IsDiffFunctionAt I A x) (p : V) :
    T.frameDeriv i (fun y => A y p) x = T.frameDeriv i A x p :=
  T.frameDeriv_clm_apply i (.apply ℝ W p) hA

/-- The Leibniz rule for a field of linear maps. -/
theorem frameDeriv_fun_apply {A : X → V →L[ℝ] W} (hA : IsDiffFunctionAt I A x) {f : X → V}
    (hf : IsDiffFunctionAt I f x) : T.frameDeriv i (fun y => A y (f y)) x =
      T.frameDeriv i A x (f x) + A x (T.frameDeriv i f x) :=
  T.frameDeriv_fun_bilin i (.id ℝ _) hA hf

/-- **The derivative of a function of a function.** -/
theorem frameDeriv_comp_real {p : ℝ → ℝ} {f : X → ℝ} (hp : DifferentiableAt ℝ p (f x))
    (hf : IsDiffFunctionAt I f x) :
    T.frameDeriv i (fun y => p (f y)) x = deriv p (f x) * T.frameDeriv i f x := by
  have h0 : (f ∘ proj) (lift x : Cover I X) = f x := congrArg f (proj_lift x)
  have h := ((hasMFDerivAt_iff_hasFDerivAt.2 (h0 ▸ hp).hasFDerivAt).comp (lift x)
    hf.mdifferentiableAt.hasMFDerivAt).mfderiv
  refine (congrArg (fun L : TangentSpace I (lift x : Cover I X) →L[ℝ] ℝ =>
    L (T.cover.frame i (lift x))) h).trans ?_
  rw [h0, ← toSpanSingleton_deriv]
  exact mul_comm _ _

variable {f : ℝ × X → V} {p : ℝ × X} (hf : IsDiffFunctionAt (𝓘(ℝ, ℝ).prod I) f p)
include hf

/-- The derivative of a function on the cylinder in the direction of the line. -/
theorem frameDeriv_cylinder_zero :
    T.cylinder.frameDeriv 0 f p = deriv (fun t => f (t, p.2)) p.1 :=
  (InstantonKnot.frameDeriv_cylinderFrame_zero hf.mdifferentiableAt).trans
    (congrArg (fun x => deriv (fun t => f (t, x)) p.1) (proj_lift p.2))

/-- The derivatives of a function on the cylinder in the directions of the slices. -/
theorem frameDeriv_cylinder_succ :
    T.cylinder.frameDeriv i.succ f p = T.frameDeriv i (fun x => f (p.1, x)) p.2 :=
  InstantonKnot.frameDeriv_cylinderFrame_succ hf.mdifferentiableAt i

end MetricFrame

end FurtherProofs.Orbifold
