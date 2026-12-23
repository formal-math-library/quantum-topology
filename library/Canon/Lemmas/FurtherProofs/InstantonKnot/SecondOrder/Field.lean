/-
Smooth fields of linear maps between the fibres of metric bundles are measurable.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Field

/-!
# Fields of linear maps are measurable

A field of linear maps between the fibres of two metric bundles which carries smooth sections to
smooth sections is smooth in the gauges, so it is measurable.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.stronglyMeasurable_field`: measurability.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W} {Y : M → V →L[ℝ] W}

/-- **Fields of linear maps are measurable** if they carry smooth sections to smooth sections. -/
theorem stronglyMeasurable_field (hY : ∀ u, F.IsSmooth u → F'.IsSmooth fun x => Y x (u x)) :
    StronglyMeasurable Y := by
  classical
  let b := stdOrthonormalBasis ℝ V
  have h1 (p : V) : StronglyMeasurable fun x => Y x p := by
    refine T.stronglyMeasurable_of_forall fun k => ?_
    have h2 (j) : StronglyMeasurable ((T.source k).piecewise
        (fun x => F'.turn k x (Y x ((F.turn k x).symm (b j)))) fun _ => 0) := by
      borelize W
      exact ((contMDiffOn_turn_comp (Y := fun x => (Y x : V →ₗ[ℝ] W)) hY k (b j)).continuousOn
        |>.measurable_piecewise continuousOn_const (T.isOpen_source k).measurableSet)
        |>.stronglyMeasurable
    have h3 (j) : StronglyMeasurable fun x => ⟪b j, F.turn k x p⟫ :=
      stronglyMeasurable_const.inner (F.stronglyMeasurable_turn k stronglyMeasurable_const)
    refine ⟨_, F'.stronglyMeasurable_turn_symm k (Finset.stronglyMeasurable_fun_sum Finset.univ
      fun j _ => (h3 j).smul (h2 j)), fun x hx => ?_⟩
    simp only [Pi.smul_apply', piecewise_eq_of_mem _ _ _ hx, ← map_smul, ← map_sum,
      LinearIsometryEquiv.symm_apply_apply, ← b.repr_apply_apply, b.sum_repr]
  have h2 : Y = fun x => ∑ j, (innerSL ℝ (b j)).smulRight (Y x (b j)) := by
    funext x
    refine ContinuousLinearMap.ext fun p => ?_
    conv_lhs => rw [← b.sum_repr p, map_sum]
    simp [b.repr_apply_apply]
  rw [h2]
  exact Finset.stronglyMeasurable_fun_sum _ fun j _ => ((ContinuousLinearMap.smulRightL ℝ V W
    (innerSL ℝ (b j))).continuous.comp_stronglyMeasurable (h1 (b j)))

end FurtherProofs.InstantonKnot.MetricBundle
