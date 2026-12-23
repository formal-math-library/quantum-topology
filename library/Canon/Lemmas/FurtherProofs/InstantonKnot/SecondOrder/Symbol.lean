/-
Operators of Dirac type and the covariant derivative of a metric bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Weitzenbock
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Field

/-!
# The commutator of an operator with the covariant derivative

An operator `D u = ∑ i, γ i (∇ i u)` with a parallel symbol also acts on one-forms with values in
the bundle.  The image of the covariant derivative `∇ u` is the covariant derivative of `D u`, up to
the curvature of the bundle.

## Main definitions

* `FurtherProofs.InstantonKnot.formsSymbol`: the symbol on one-forms.
* `FurtherProofs.InstantonKnot.MetricBundle.symbolCurvature`: the curvature, contracted with a
  symbol.

## Main results

* `FurtherProofs.InstantonKnot.IsParallelSymbol.forms`: the symbol on one-forms is parallel.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.symbolMap_gradient_gradient`: the commutator.
* `FurtherProofs.InstantonKnot.MetricBundle.IsCurvatureBound.norm_symbolCurvature_le`: a bound.
-/

open scoped Manifold ContDiff ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (IsDiracSymbol)
open FurtherProofs.InstantonKnot.MetricBundle

noncomputable section

namespace FurtherProofs.InstantonKnot

section Algebra

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {γ : Fin n → V →L[ℝ] W}

/-- A symbol acting on the components of one-forms. -/
def formsSymbol (γ : Fin n → V →L[ℝ] W) (i : Fin n) :
    (PiLp 2 fun _ : Fin n => V) →L[ℝ] PiLp 2 fun _ : Fin n => W :=
  (mapForm n (γ i : V →ₗ[ℝ] W)).toContinuousLinearMap

@[simp]
theorem formsSymbol_apply (γ : Fin n → V →L[ℝ] W) (i : Fin n) (a : PiLp 2 fun _ : Fin n => V)
    (j : Fin n) : formsSymbol γ i a j = γ i (a j) := rfl

theorem isDiracSymbol_formsSymbol (hγ : IsDiracSymbol γ) : IsDiracSymbol (formsSymbol γ) where
  inner_add_inner i j p q := by
    simp only [PiLp.inner_apply, formsSymbol_apply, ← Finset.sum_add_distrib, hγ.inner_add_inner]
    split_ifs
    · rw [Finset.mul_sum]
    · simp
  surjective i q := by
    choose p hp using fun j => hγ.surjective i (q j)
    exact ⟨WithLp.toLp 2 p, PiLp.ext hp⟩

theorem symbolMap_formsSymbol (γ : Fin n → V →L[ℝ] W) :
    (symbolMap (formsSymbol γ) : (PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => V) →ₗ[ℝ] _) =
      mapForm n (symbolMap γ : (PiLp 2 fun _ : Fin n => V) →ₗ[ℝ] W) ∘ₗ swapForm := by
  refine LinearMap.ext fun a => PiLp.ext fun j => ?_
  simp [symbolMap_apply]

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
  {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {γ : Fin n → V →L[ℝ] W} {F : MetricBundle T V} {F' : MetricBundle T W} {N : ℝ} {u : M → V}

/-- **The symbol on one-forms is parallel.** -/
theorem IsParallelSymbol.forms [FiniteDimensional ℝ W] (h : IsParallelSymbol F F' γ) :
    IsParallelSymbol F.forms F'.forms (formsSymbol γ) :=
  isParallelSymbol_iff.2 <| by
    rw [symbolMap_formsSymbol]
    exact (isParallelSymbol_iff.1 h).forms.comp F.isParallel_swapForm

/-- The curvature of a bundle, contracted with a symbol. -/
def MetricBundle.symbolCurvature (F : MetricBundle T V) (γ : Fin n → V →L[ℝ] W) (x : M) :
    V →L[ℝ] PiLp 2 fun _ : Fin n => W :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => W).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun j => ∑ i, γ i ∘L F.curvatureMap i j x

variable [BoundarylessManifold I M]

/-- **The commutator** of an operator of first order with the covariant derivative. -/
theorem IsParallelSymbol.symbolMap_gradient_gradient (h : IsParallelSymbol F F' γ)
    (hu : F.IsSmooth u) (x : M) :
    symbolMap (formsSymbol γ) (F.forms.gradient (F.gradient u) x) =
      F'.gradient (fun y => symbolMap γ (F.gradient u y)) x + F.symbolCurvature γ x (u x) := by
  have hg := isSmooth_gradient hu
  refine PiLp.ext fun j => ?_
  have h1 : F'.gradient (fun y => symbolMap γ (F.gradient u y)) x j =
      ∑ i, γ i (F.forms.deriv j (F.gradient u) x i) :=
    ((isParallelSymbol_iff.1 h).deriv (hg.isDiffAt x) j).trans (symbolMap_apply _ _)
  have h2 : F.symbolCurvature γ x (u x) j = ∑ i, γ i (F.curvatureMap i j x (u x)) := by
    simp [symbolCurvature]
  rw [PiLp.add_apply, h1, h2, symbolMap_apply, ← Finset.sum_add_distrib]
  simp only [← extDeriv_gradient (hu.isSmoothAt x), ← map_add]
  simp [extDeriv]

/-- The contracted curvature carries smooth sections to smooth sections. -/
theorem IsParallelSymbol.isSmooth_symbolCurvature [FiniteDimensional ℝ W]
    (h : IsParallelSymbol F F' γ) (hu : F.IsSmooth u) :
    F'.forms.IsSmooth fun x => F.symbolCurvature γ x (u x) := by
  have hg := isSmooth_gradient hu
  have h1 := ((isParallelSymbol_iff.1 h.forms).isSmooth (isSmooth_gradient hg)).sub
    (isSmooth_gradient ((isParallelSymbol_iff.1 h).isSmooth hg))
  refine (congrArg F'.forms.IsSmooth (funext fun x => ?_)).mp h1
  exact sub_eq_iff_eq_add'.2 (h.symbolMap_gradient_gradient hu x)

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- A bound of the curvature on a vector is one for the contracted curvature. -/
theorem MetricBundle.norm_symbolCurvature_apply_le (hγ : IsDiracSymbol γ) (hN : 0 ≤ N) {x : M}
    {p : V} (h : ∀ i j, ‖F.curvatureMap i j x p‖ ≤ N * ‖p‖) :
    ‖F.symbolCurvature γ x p‖ ≤ n ^ 2 * N * ‖p‖ := by
  have h1 (j : Fin n) : ‖F.symbolCurvature γ x p j‖ ≤ n * (N * ‖p‖) := by
    have h2 : F.symbolCurvature γ x p j = ∑ i, γ i (F.curvatureMap i j x p) := by
      simp [symbolCurvature]
    rw [h2]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (N * ‖p‖) fun i _ => ?_).trans_eq
      (by simp))
    exact (hγ.norm_map i _).trans_le (h i j)
  rw [PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_iff.2 ⟨by positivity,
    (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => norm_nonneg _).trans ?_⟩
  refine pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => norm_nonneg _)
    ((Finset.sum_le_card_nsmul _ _ _ fun j _ => h1 j).trans_eq ?_) 2
  simp
  ring

/-- **The contracted curvature is bounded** if the curvature is. -/
theorem MetricBundle.IsCurvatureBound.norm_symbolCurvature_le [T2Space M]
    (hN : F.IsCurvatureBound N) (hγ : IsDiracSymbol γ) (x : M) :
    ‖F.symbolCurvature γ x‖ ≤ n ^ 2 * N := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) hN.nonneg) fun p =>
    norm_symbolCurvature_apply_le hγ hN.nonneg fun i j => ?_
  obtain ⟨u, hu, h⟩ := F.exists_read_eventuallyEq (T.mem_source_index x) (F.turn (T.index x) x p)
  have hp : u x = p := (F.turn (T.index x) x).injective h.self_of_nhds
  rw [← hp, ← extDeriv_gradient (hu.isSmoothAt x)]
  exact hN.norm_extDeriv_le u hu i j x

end FurtherProofs.InstantonKnot
