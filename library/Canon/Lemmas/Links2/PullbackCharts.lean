/-
Differentials and smooth maps for the manifold structure of a covering space.
-/
import Canon.Lemmas.Bordism.Covering.Charts
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# The manifold structure of a covering space

Let `p : X → M` be a local homeomorphism to a manifold and let `X` carry the charts of `M` pulled
back along `p` (`IsLocalHomeomorph.pullbackChartedSpace`), as a covering space does.  The preferred
chart at `y` is then the preferred chart at `p y` after `p`, so that the tangent space at `y` is
the one at `p y`.

## Main results

* `Published2.PullbackCharts.mfderiv_eq_id`: the differential of `p` is the identity.
* `Published2.PullbackCharts.tangentCoordChange_eq`: the changes of coordinates of `X` have the
  same derivatives as those of `M`.
* `Published2.PullbackCharts.contMDiff_of_comp`: a continuous map to `X` is smooth if its composite
  with `p` is.
* `Published2.PullbackCharts.mfderiv_comp_eq`: the composite has the same differential.
-/

open Set Filter
open scoped Manifold Topology ContDiff

namespace Published2.PullbackCharts

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M X : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace X] {p : X → M}
  (hp : IsLocalHomeomorph p)

include hp

/-- The preferred chart of the covering space at `y` is the preferred chart of the base at `p y`,
after the projection. -/
theorem chartAt_apply (y z : X) :
    letI := hp.pullbackChartedSpace (H := H)
    chartAt H y z = chartAt H (p y) (p z) :=
  congrArg (chartAt H (p y)) (congrFun (Classical.choose_spec (hp y)).2 z).symm

/-- The projection maps the domain of the preferred chart at `y` to the domain of the preferred
chart at `p y`. -/
theorem map_mem_chart_source {y z : X}
    (hz : letI := hp.pullbackChartedSpace (H := H); z ∈ (chartAt H y).source) :
    p z ∈ (chartAt H (p y)).source := by
  have h : (Classical.choose (hp y)) z ∈ (chartAt H (p y)).source := hz.2
  rwa [← congrFun (Classical.choose_spec (hp y)).2 z] at h

/-- On the target of the extended chart at `y`, the projection carries the inverse of this chart to
the inverse of the extended chart at `p y`. -/
theorem map_extChartAt_symm (y : X) {w : E}
    (hw : letI := hp.pullbackChartedSpace (H := H); w ∈ (extChartAt I y).target) :
    letI := hp.pullbackChartedSpace (H := H)
    p ((extChartAt I y).symm w) = (extChartAt I (p y)).symm w := by
  let _ := hp.pullbackChartedSpace (H := H)
  have h1 : (extChartAt I y).symm w ∈ (chartAt H y).source := by
    rw [← extChartAt_source I]
    exact (extChartAt I y).map_target hw
  have h2 : p ((extChartAt I y).symm w) ∈ (extChartAt I (p y)).source := by
    rw [extChartAt_source]
    exact map_mem_chart_source hp h1
  have h3 : extChartAt I (p y) (p ((extChartAt I y).symm w)) = w := by
    refine Eq.trans ?_ ((extChartAt I y).right_inv hw)
    exact congrArg I (chartAt_apply hp y ((extChartAt I y).symm w)).symm
  rw [← h3, (extChartAt I (p y)).left_inv h2, h3]

/-- The changes of coordinates of the covering space have the same derivatives as those of the
base. -/
theorem tangentCoordChange_eq [IsManifold I 1 M] (x y : X) {z : X}
    (hz : letI := hp.pullbackChartedSpace (H := H); z ∈ (chartAt H x).source) :
    letI := hp.pullbackChartedSpace (H := H)
    haveI := hp.isManifold_pullbackChartedSpace I 1
    tangentCoordChange I x y z = tangentCoordChange I (p x) (p y) (p z) := by
  let _ := hp.pullbackChartedSpace (H := H)
  have := hp.isManifold_pullbackChartedSpace I 1
  rw [tangentCoordChange_def, tangentCoordChange_def]
  have hz' : z ∈ (extChartAt I x).source := by rwa [extChartAt_source]
  have h0 : extChartAt I (p x) (p z) = extChartAt I x z :=
    congrArg I (chartAt_apply hp x z).symm
  rw [h0]
  have h1 : ∀ w ∈ (extChartAt I x).target,
      (extChartAt I y ∘ (extChartAt I x).symm) w =
        (extChartAt I (p y) ∘ (extChartAt I (p x)).symm) w := fun w hw =>
    (congrArg I (chartAt_apply hp y ((extChartAt I x).symm w))).trans
      (congrArg (extChartAt I (p y)) (map_extChartAt_symm hp x hw))
  refine Filter.EventuallyEq.fderivWithin_eq ?_ (h1 _ ((extChartAt I x).map_source hz'))
  filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem
    ((extChartAt I x).map_source hz')] with w hw using h1 w hw

/-- The differential of the projection is the identity of the model vector space, which all
tangent spaces are. -/
theorem mfderiv_eq_id [IsManifold I 1 M] (y : X) :
    letI := hp.pullbackChartedSpace (H := H)
    mfderiv I I p y = ContinuousLinearMap.id 𝕜 E := by
  let _ := hp.pullbackChartedSpace (H := H)
  have hd : MDifferentiableAt I I p y :=
    ((hp.isLocalDiffeomorph_pullbackChartedSpace I 1) y).mdifferentiableAt one_ne_zero
  rw [hd.mfderiv]
  have h1 : ∀ w ∈ (extChartAt I y).target, writtenInExtChartAt I I y p w = id w := fun w hw =>
    (congrArg I (chartAt_apply hp y ((extChartAt I y).symm w)).symm).trans
      ((extChartAt I y).right_inv hw)
  have h2 : fderivWithin 𝕜 (writtenInExtChartAt I I y p) (range I) (extChartAt I y y) =
      fderivWithin 𝕜 id (range I) (extChartAt I y y) := by
    refine Filter.EventuallyEq.fderivWithin_eq ?_ (h1 _ (mem_extChartAt_target y))
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) y] with w hw using h1 w hw
  exact h2.trans (fderivWithin_id
    (I.uniqueDiffOn _ (extChartAt_target_subset_range y (mem_extChartAt_target y))))

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {n : WithTop ℕ∞}

/-- A continuous map to the covering space is of class `C^n` if its composite with the projection
is. -/
theorem contMDiff_of_comp [IsManifold I n M] {f : N → X} (hf : Continuous f)
    (h : ContMDiff J I n (p ∘ f)) :
    letI := hp.pullbackChartedSpace (H := H)
    ContMDiff J I n f := by
  let _ := hp.pullbackChartedSpace (H := H)
  intro x
  have hg := (hp.isLocalDiffeomorph_pullbackChartedSpace I n) (f x)
  have h2 : ContMDiffAt J I n (hg.localInverse ∘ (p ∘ f)) x :=
    ContMDiffAt.comp x hg.localInverse_contMDiffAt (h x)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.eventually hg.localInverse_eventuallyEq_left] with z hz
  exact hz.symm

/-- A map to the covering space that is differentiable at `x` has the same differential there as
its composite with the projection. -/
theorem mfderiv_comp_eq [IsManifold I 1 M] {f : N → X} {x : N}
    (hf : letI := hp.pullbackChartedSpace (H := H); MDifferentiableAt J I f x) :
    letI := hp.pullbackChartedSpace (H := H)
    mfderiv J I (p ∘ f) x = mfderiv J I f x := by
  let _ := hp.pullbackChartedSpace (H := H)
  rw [mfderiv_comp x
    ((hp.isLocalDiffeomorph_pullbackChartedSpace I 1).mdifferentiable one_ne_zero (f x)) hf,
    mfderiv_eq_id hp]
  exact ContinuousLinearMap.id_comp _

end Published2.PullbackCharts
