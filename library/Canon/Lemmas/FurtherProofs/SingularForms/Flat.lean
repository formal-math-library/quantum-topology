/-
The bundle of a connection over the three-sphere is flat where the connection form is.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.ClosedBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.SingularForms.Curvature

/-!
# Flat bundles over the complement of a link

The curvature of a bundle is continuous.  So a bundle over a manifold above the three-sphere is flat
near a point if its connection form over a dense part of the manifold has no curvature there.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.eventually_curvatureMap_eq_zero`: bundles over
  three-manifolds.
* `FurtherProofs.InstantonKnot.IsReading.eventually_curvatureMap_eq_zero`: manifolds over the
  three-sphere.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter SingularInstanton Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N] {T : MetricFrame I N 3} {y : N}

/-- In dimension three a bundle is flat if its curvature vanishes on a dense set. -/
theorem MetricBundle.eventually_curvatureMap_eq_zero {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : MetricBundle T W} {D : Set N}
    (hD : Dense D) (h : ∀ᶠ z in 𝓝 y, z ∈ D → ∀ i, F.curvatureMap (i + 1) (i + 2) z = 0) :
    ∀ᶠ z in 𝓝 y, ∀ i j, F.curvatureMap i j z = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  filter_upwards [h.eventually_nhds] with z hz
  have h1 (l : Fin 3) : F.curvatureMap (l + 1) (l + 2) z = 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    set k := T.index z
    have hk := T.mem_source_index z
    let u (w : N) : W := (F.turn k w).symm (F.turn k z v)
    have hu {w : N} (hw : w ∈ T.source k) : F.IsSmoothAt u w :=
      (isSmoothAt_iff hw).2 ((contMDiffAt_const (c := F.turn k z v)).congr_of_eventuallyEq
        (.of_forall fun w => (F.turn k w).apply_symm_apply _))
    have h2 : F.forms.IsSmoothAt (F.curl (F.gradient u)) z := by
      rw [funext (F.curl_eq _)]
      exact F.isParallel_curlForm.isSmoothAt (hu hk).gradient.gradient
    have h3 : ‖F.curl (F.gradient u) z‖ = 0 :=
      tendsto_nhds_unique_of_frequently_eq h2.continuousAt_norm.tendsto tendsto_const_nhds
        (((mem_closure_iff_frequently.1 (hD z)).and_eventually
          (hz.and ((T.isOpen_source k).mem_nhds hk))).mono fun w ⟨hwD, hw, hwk⟩ => by
        rw [norm_eq_zero]
        refine PiLp.ext fun i => ?_
        rw [F.curl_apply, extDeriv_gradient (hu hwk), hw hwD]
        rfl)
    have h4 := congrArg (fun a : PiLp 2 fun _ : Fin 3 => W => a l) (norm_eq_zero.1 h3)
    rw [F.curl_apply, extDeriv_gradient (hu hk)] at h4
    rwa [show u z = v from (F.turn k z).symm_apply_apply v] at h4
  intro i j
  rcases (by decide : ∀ i j : Fin 3, i = j ∨ (∃ l, l + 1 = i ∧ l + 2 = j) ∨
    ∃ l, l + 2 = i ∧ l + 1 = j) i j with rfl | ⟨l, rfl, rfl⟩ | ⟨l, rfl, rfl⟩
  · exact F.curvatureMap_self i z
  · exact h1 l
  · rw [curvatureMap_swap, h1, neg_zero]

variable {V : Set ℍ[ℝ]} {G R : Gram} {A : Form} {F : QuaternionBundle T} {p : N → ℍ[ℝ]}

/-- **The bundle is flat** near a point if the connection form is so. -/
theorem IsReading.eventually_curvatureMap_eq_zero (h : IsReading V G A R F p)
    (hA : ∀ a, SmoothOn (A a) V) (hD : Dense (p ⁻¹' V))
    (h0 : ∀ᶠ z in 𝓝 y, p z ∈ V → ∀ a, curvatureForm A a (p z) = 0) :
    ∀ᶠ z in 𝓝 y, ∀ i j, F.curvatureMap i j z = 0 := by
  refine MetricBundle.eventually_curvatureMap_eq_zero hD ?_
  filter_upwards [h0] with z hz hzV i
  have h1 := h.curvature_readForm hA (b := 0) (fun a => contDiffOn_const) hzV i
  have h2 : readForm R p 0 = 0 := funext fun z => PiLp.ext fun i => by simp [readForm]
  have h3 : readForm R p (starTwo G (curvatureForm (A + 0))) z i = 0 := by
    simp [readForm, starTwo, hz hzV]
  rw [h2, h3] at h1
  refine ContinuousLinearMap.ext fun q => ?_
  rw [QuaternionBundle.curvatureMap_apply, h1, Ring.lie_def, zero_mul, mul_zero, sub_zero]
  rfl

end FurtherProofs.InstantonKnot
