/-
Operators of Dirac type and the covariant derivative of a metric bundle over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Symbol
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Field
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Weitzenbock

/-!
# The commutator of an operator with the covariant derivative over orbifolds

An operator `D u = ∑ i, γ i (∇ i u)` with a parallel symbol also acts on one-forms with values in
the bundle.  The image of the covariant derivative `∇ u` is the covariant derivative of `D u`, up to
the curvature of the bundle.

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.symbolCurvature`: the curvature, contracted with a symbol.

## Main results

* `FurtherProofs.Orbifold.IsParallelSymbol.forms`: the symbol on one-forms is parallel.
* `FurtherProofs.Orbifold.IsParallelSymbol.symbolMap_gradient_gradient`: the commutator.
* `FurtherProofs.Orbifold.IsParallelSymbol.norm_symbolCurvature_le`: a bound.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold
open FurtherProofs.PropertyP (IsDiracSymbol)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot (formsSymbol symbolMap)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {γ : Fin n → V →L[ℝ] W} {F : MetricBundle T V} {F' : MetricBundle T W} {N : ℝ} {u : X → V}

/-- **The symbol on one-forms is parallel.** -/
theorem IsParallelSymbol.forms [FiniteDimensional ℝ W] (h : IsParallelSymbol F F' γ) :
    IsParallelSymbol F.forms F'.forms (formsSymbol γ) :=
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  InstantonKnot.IsParallelSymbol.forms h

/-- The curvature of a bundle, contracted with a symbol. -/
def MetricBundle.symbolCurvature (F : MetricBundle T V) (γ : Fin n → V →L[ℝ] W) (x : X) :
    V →L[ℝ] PiLp 2 fun _ : Fin n => W := F.cover.symbolCurvature γ (lift x)

variable [I.Boundaryless]

/-- The contracted curvature on the manifold over the orbifold. -/
theorem MetricBundle.symbolCurvature_proj (y : Cover I X) :
    F.symbolCurvature γ (proj y) = F.cover.symbolCurvature γ y := by
  have h (i j : Fin n) : F.cover.curvatureMap i j (lift (proj y)) = F.cover.curvatureMap i j y :=
    F.curvatureMap_proj i j y
  simp only [symbolCurvature, InstantonKnot.MetricBundle.symbolCurvature, h]

/-- **The commutator** of an operator of first order with the covariant derivative. -/
theorem IsParallelSymbol.symbolMap_gradient_gradient (h : IsParallelSymbol F F' γ)
    (hu : F.IsSmooth u) (x : X) :
    symbolMap (formsSymbol γ) (F.forms.gradient (F.gradient u) x) =
      F'.gradient (fun y => symbolMap γ (F.gradient u y)) x + F.symbolCurvature γ x (u x) := by
  have h1 := InstantonKnot.IsParallelSymbol.symbolMap_gradient_gradient h hu (lift x)
  rw [← hu.gradient_comp_proj] at h1
  rwa [Function.comp_apply, proj_lift] at h1

/-- **The contracted curvature is bounded** if the curvature is. -/
theorem IsParallelSymbol.norm_symbolCurvature_le [T2Space X] [FiniteDimensional ℝ W]
    (h : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ) (hN : F.IsCurvatureBound N) (x : X) :
    ‖F.symbolCurvature γ x‖ ≤ n ^ 2 * N := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) hN.nonneg) fun p => ?_
  obtain ⟨v, hv, h1⟩ := F.cover.exists_read_eventuallyEq (T.cover.mem_source_index (lift x))
    (F.cover.turn (T.cover.index (lift x)) (lift x) p)
  have hp : v (lift x) = p := (F.cover.turn _ (lift x)).injective h1.self_of_nhds
  have hs : F'.cover.forms.IsSmooth fun y => F.cover.symbolCurvature γ y (v y) :=
    InstantonKnot.IsParallelSymbol.isSmooth_symbolCurvature h hv
  refine hp ▸ dense_regular.induction (P := fun y => ‖F.cover.symbolCurvature γ y (v y)‖ ≤
    n ^ 2 * N * ‖v y‖) (fun y hy => ?_) (isClosed_le hs.continuous_norm
      (hv.continuous_norm.const_mul _)) (lift x)
  refine InstantonKnot.MetricBundle.norm_symbolCurvature_apply_le hγ hN.nonneg fun i j => ?_
  obtain ⟨u, hu, h2⟩ := F.exists_read_eventuallyEq hy (T.cover.mem_source_index y)
    (F.cover.turn (T.cover.index y) y (v y))
  have hu' : u (proj y) = v y := (F.cover.turn _ y).injective h2.self_of_nhds
  rw [← hu', ← F.curvatureMap_proj, ← F.extDeriv_gradient (hu.isSmoothAt _)]
  exact hN.norm_extDeriv_le u hu i j _

end FurtherProofs.Orbifold
