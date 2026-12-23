/-
The formula of Weitzenböck at a point.
-/
import Canon.Lemmas.Manifold.LeviFormMaximum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Weitzenbock
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FormsParallel
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Symbol

/-!
# The Laplacian of a section

## Main definition

* `FurtherProofs.Orbifold.laplacian`: the Laplacian of a section.

## Main results

* `FurtherProofs.Orbifold.sum_adjoint_deriv`: the formula of Weitzenböck.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (two_smul_sum_adjoint_apply)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M]

variable {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {F : MetricBundle T V} {F' : MetricBundle T W}

/-- The Laplacian of a section: the trace of the second covariant derivative. -/
def laplacian (F : MetricBundle T V) (f : M → V) (x : M) : V := F.divergence (F.gradient f) x

theorem isSmoothAt_laplacian {f : M → V} {x : M} (hf : F.IsSmoothAt f x) :
    F.IsSmoothAt (laplacian F f) x := F.isParallel_traceForm.isSmoothAt hf.gradient.gradient

/-- The formula of Weitzenböck at a point, for every parallel Dirac symbol. -/
theorem sum_adjoint_deriv {γ : Fin n → V →L[ℝ] W}
    (hγ : IsParallelSymbol F F' γ) (h : PropertyP.IsDiracSymbol γ) {f : M → V} {x : M}
    (hf : F.IsSmoothAt f x) :
    ∑ i, ContinuousLinearMap.adjoint (γ i) (F'.deriv i (fun y => ∑ j, γ j (F.deriv j f y)) x) =
      laplacian F f x + (1 / 2 : ℝ) • ∑ i, ∑ j, ContinuousLinearMap.adjoint (γ i)
        (γ j (F.curvatureMap i j x (f x))) := by
  have h1 := two_smul_sum_adjoint_apply h fun j i => F.forms.deriv j (F.gradient f) x i
  have h2 (i : Fin n) : F'.deriv i (fun y => ∑ j, γ j (F.deriv j f y)) x =
      ∑ j, γ j (F.forms.deriv i (F.gradient f) x j) := by
    have h := (isParallelSymbol_iff.1 hγ).deriv hf.gradient.isDiffAt i
    simpa using h
  have h3 (i j : Fin n) : F.forms.deriv i (F.gradient f) x j - F.forms.deriv j (F.gradient f) x i =
      F.curvatureMap i j x (f x) := MetricBundle.extDeriv_gradient hf i j
  simp only [h3, map_sum] at h1
  refine smul_right_injective V (two_ne_zero (α := ℝ)) ?_
  simp only [h2, map_sum]
  rw [h1, smul_add, smul_smul]
  norm_num
  rfl

end FurtherProofs.Orbifold
