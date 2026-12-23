/-
Functions on a dense set which continue to smooth sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt

/-!
# Smooth continuation of sections

A section of a bundle with a metric connection which is given on a dense set, and which continues
smoothly to a neighbourhood of each point, continues to a smooth section.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_isSmooth_of_eventually`: the smooth section.
* `FurtherProofs.InstantonKnot.MetricBundle.isSmoothAt_tensorDeriv`: the derivative of a function
  times a section.
-/

open scoped Manifold ContDiff Topology
open Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {F : MetricBundle T V} {x : M}

/-- The length of a section is continuous where the section is differentiable. -/
theorem IsDiffAt.continuousAt_norm {f : M → V} (hf : F.IsDiffAt f x) :
    ContinuousAt (fun y => ‖f y‖) x :=
  (MDifferentiableAt.continuousAt hf).norm.congr (.of_forall fun _ => (F.turn _ _).norm_map _)

theorem isSmoothAt_sum {ι : Type*} (s : Finset ι) {u : ι → M → V}
    (hu : ∀ i ∈ s, F.IsSmoothAt (u i) x) : F.IsSmoothAt (fun y => ∑ i ∈ s, u i y) x :=
  (contMDiffAt_finsetSum hu).congr_of_eventuallyEq (.of_forall fun y => map_sum (F.turn _ y) _ _)

variable [FiniteDimensional ℝ V]

/-- **A function on a dense set** which agrees near each point with a section that is smooth there
continues to a smooth section. -/
theorem exists_isSmooth_of_eventually {D : Set M} (hD : Dense D) {u : M → V}
    (h : ∀ x, ∃ v, F.IsSmoothAt v x ∧ ∀ᶠ y in 𝓝 x, y ∈ D → v y = u y) :
    ∃ v, F.IsSmooth v ∧ ∀ x ∈ D, v x = u x := by
  choose v hv hvu using h
  refine ⟨fun y => v y y, isSmooth_iff.2 fun x => (hv x).congr_of_eventuallyEq ?_,
    fun x hx => (hvu x).self_of_nhds hx⟩
  filter_upwards [(hvu x).eventually_nhds, (hv x).eventually_isDiffAt] with y h1 h2
  have : (𝓝[D] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hD y)
  have h3 : ContinuousAt (fun z => ‖v y z + -v x z‖) y :=
    ((hv y).isDiffAt.add h2.neg).continuousAt_norm
  have h4 : Tendsto (fun z => ‖v y z + -v x z‖) (𝓝[D] y) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h1,
      mem_nhdsWithin_of_mem_nhds (hvu y)] with z hz h5 h6
    rw [h5 hz, h6 hz, add_neg_cancel, norm_zero]
  have h5 := tendsto_nhds_unique (h3.mono_left nhdsWithin_le_nhds) h4
  exact add_neg_eq_zero.1 (norm_eq_zero.1 h5)

variable [CompleteSpace E]

/-- The product of the derivative of a function with a section is smooth where both are smooth. -/
theorem isSmoothAt_tensorDeriv {φ : M → ℝ} (hφ : ContMDiffAt I 𝓘(ℝ) ∞ φ x)
    {s : M → V} (hs : F.IsSmoothAt s x) :
    F.forms.IsSmoothAt (fun y => T.tensorDeriv V φ y (s y)) x := by
  have h1 : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ) φ y :=
    (isSmoothAt_trivial (T := T).2 hφ).eventually_isDiffAt
  refine ((hs.smul hφ).gradient.add ((hs.gradient.smul hφ).smul
    (contMDiffAt_const (c := (-1 : ℝ))))).congr_of_eventuallyEq ?_
  filter_upwards [h1, hs.eventually_isDiffAt] with y h2 h3
  rw [gradient_smul h2 h3, neg_one_smul]
  abel

end FurtherProofs.InstantonKnot.MetricBundle
