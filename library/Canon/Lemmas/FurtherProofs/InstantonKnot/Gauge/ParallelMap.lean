/-
Nonlinear maps between the fibres of two bundles which commute with the gauges and the connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Nonlinear parallel maps

A differentiable map between the fibres of two bundles is parallel if it commutes with the changes
of gauges and with the connections.  It carries smooth sections to smooth sections, and the chain
rule holds for covariant derivatives.  Maps of the form `v ↦ χ (‖v‖²) v` are parallel for every
bundle.

## Main definition

* `FurtherProofs.InstantonKnot.IsParallelMap F F' Ψ`: parallel maps.

## Main results

* `FurtherProofs.InstantonKnot.IsParallelMap.deriv`: the chain rule.
* `FurtherProofs.InstantonKnot.MetricBundle.isParallelMap_radial`: maps which change the length
  only.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The map `Ψ` between the fibres commutes with the changes of gauges and with the connections. -/
structure IsParallelMap (F : MetricBundle T V) (F' : MetricBundle T W) (Ψ : V → W) : Prop where
  differentiable : Differentiable ℝ Ψ
  map_turn (k : T.Index) (x : M) (p : V) : Ψ (F.turn k x p) = F'.turn k x (Ψ p)
  fderiv_form (k : T.Index) (i : Fin n) (x : M) (p : V) :
    fderiv ℝ Ψ p (F.form k i x p) = F'.form k i x (Ψ p)

namespace IsParallelMap

variable {F : MetricBundle T V} {F' : MetricBundle T W} {Ψ : V → W} (hΨ : IsParallelMap F F' Ψ)

include hΨ

theorem read_comp (k : T.Index) (f : M → V) :
    F'.read k (fun x => Ψ (f x)) = fun x => Ψ (F.read k f x) :=
  funext fun x => (hΨ.map_turn k x (f x)).symm

/-- The derivative of a parallel map commutes with the changes of gauges. -/
theorem fderiv_turn (k : T.Index) (x : M) (p v : V) :
    fderiv ℝ Ψ (F.turn k x p) (F.turn k x v) = F'.turn k x (fderiv ℝ Ψ p v) := by
  have h1 : HasFDerivAt (fun y => Ψ (F.turn k x y))
      ((fderiv ℝ Ψ (F.turn k x p)).comp (F.turn k x : V →L[ℝ] V)) p :=
    (hΨ.differentiable _).hasFDerivAt.comp p (F.turn k x : V →L[ℝ] V).hasFDerivAt
  have h2 : HasFDerivAt (fun y => F'.turn k x (Ψ y))
      ((F'.turn k x : W →L[ℝ] W).comp (fderiv ℝ Ψ p)) p :=
    (F'.turn k x : W →L[ℝ] W).hasFDerivAt.comp p (hΨ.differentiable p).hasFDerivAt
  have h3 : (fun y => Ψ (F.turn k x y)) = fun y => F'.turn k x (Ψ y) := funext (hΨ.map_turn k x)
  rw [h3] at h1
  exact congrArg (fun L : V →L[ℝ] W => L v) (h1.unique h2)

/-- Parallel maps carry smooth sections to smooth sections. -/
theorem isSmooth (hs : ContDiff ℝ ∞ Ψ) {f : M → V} (hf : F.IsSmooth f) :
    F'.IsSmooth fun x => Ψ (f x) := fun k => by
  rw [hΨ.read_comp]
  exact hs.contMDiff.comp_contMDiffOn (hf k)

/-- **The chain rule for parallel maps.** -/
theorem deriv {f : M → V} {x : M} (hf : F.IsDiffAt f x) (i : Fin n) :
    F'.deriv i (fun y => Ψ (f y)) x = fderiv ℝ Ψ (f x) (F.deriv i f x) := by
  set k := T.index x
  have h1 : frameDeriv T.frame i (F'.read k fun y => Ψ (f y)) x =
      fderiv ℝ Ψ (F.read k f x) (frameDeriv T.frame i (F.read k f) x) := by
    rw [hΨ.read_comp]
    have h2 := (hasMFDerivAt_iff_hasFDerivAt.2
      (hΨ.differentiable (F.read k f x)).hasFDerivAt).comp x hf.hasMFDerivAt
    exact congrArg (fun L : TangentSpace I x →L[ℝ] W => L (T.frame i x)) h2.mfderiv
  have h3 : F'.read k (fun y => Ψ (f y)) x = Ψ (F.read k f x) := congrFun (hΨ.read_comp k f) x
  unfold MetricBundle.deriv
  rw [h1, h3, ← hΨ.fderiv_form, ← map_add, LinearIsometryEquiv.symm_apply_eq, ← hΨ.fderiv_turn,
    LinearIsometryEquiv.apply_symm_apply]
  rfl

end IsParallelMap

namespace MetricBundle

variable (F : MetricBundle T V)

/-- The potential of a metric connection turns each vector. -/
theorem inner_form_self (k : T.Index) (i : Fin n) (x : M) (p : V) : ⟪p, F.form k i x p⟫ = 0 := by
  have h := F.inner_form k i x p p
  rw [real_inner_comm] at h
  linarith

/-- **Maps which change the length only** are parallel. -/
theorem isParallelMap_radial {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ) :
    IsParallelMap F F fun v => χ (‖v‖ ^ 2) • v := by
  have hd (p : V) : HasFDerivAt (fun v : V => χ (‖v‖ ^ 2) • v)
      (χ (‖p‖ ^ 2) • ContinuousLinearMap.id ℝ V +
        (_root_.deriv χ (‖p‖ ^ 2) • 2 • innerSL ℝ p).smulRight p) p := by
    have h : HasFDerivAt (fun v : V => χ (‖v‖ ^ 2))
        (_root_.deriv χ (‖p‖ ^ 2) • 2 • innerSL ℝ p) p :=
      (hχ _).hasDerivAt.comp_hasFDerivAt p (hasStrictFDerivAt_norm_sq p).hasFDerivAt
    exact h.fun_smul (hasFDerivAt_id p)
  refine ⟨fun p => (hd p).differentiableAt, fun k x p => ?_, fun k i x p => ?_⟩
  · rw [LinearIsometryEquiv.norm_map, map_smul]
  · rw [(hd p).fderiv, map_smul]
    simp [F.inner_form_self]

end MetricBundle

end FurtherProofs.InstantonKnot
