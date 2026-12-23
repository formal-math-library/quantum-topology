/-
Isomorphisms of bundles off a closed set of codimension two.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Extend
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.FirstOrder

/-!
# Isomorphisms of connections off a slight set

In gauges an isomorphism of two bundles which keeps their connections solves a linear equation of
first order.  So if it is given off a slight set, then it extends near each point.

## Main results

* `FurtherProofs.Orbifold.IsSlight.exists_isCovered`
-/

open Set Manifold Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {S : Set M} {n : ℕ}
  {T : InstantonKnot.MetricFrame I M n}

/-- **Parallel isomorphisms** of two bundles over the complement of a slight set extend near each
point. -/
theorem IsSlight.exists_isCovered {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F F' : InstantonKnot.MetricBundle T V} (hS : IsSlight I S)
    {U : M → V ≃ₗᵢ[ℝ] V} (hU : ∀ y ∉ S, ∀ f, F.IsSmoothAt f y →
      F'.IsSmoothAt (fun z => U z (f z)) y ∧
        ∀ i, F'.deriv i (fun z => U z (f z)) y = U y (F.deriv i f y)) (x : M) :
    ∃ (s : Set M) (hs : IsOpen s) (W : M → V ≃ₗᵢ[ℝ] V), x ∈ s ∧
      F.IsCovered F' (.ofSet s hs) W ∧ ∀ y ∈ s \ S, W y = U y := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set k := T.index x
  set r : M → V →L[ℝ] V := F.readMap F' (.refl M) U k k
  have hr (y : M) (v : V) : r y v = F'.turn k y (U y ((F.turn k y).symm v)) := rfl
  obtain ⟨N, hN, hxN, g, hg, hgr⟩ := hS.exists_contMDiffAt (f := r) (T.isOpen_source k) subset_rfl
    (L := fun i y => (ContinuousLinearMap.compL ℝ V V V).flip (F.gaugeForm k i y) -
      ContinuousLinearMap.compL ℝ V V V (F'.gaugeForm k i y)) (b := fun _ _ => 0)
    (fun i y hy => ((contMDiffAt_const.clm_apply (F.contMDiffAt_gaugeForm hy i)).sub
      (contMDiffAt_const.clm_apply (F'.contMDiffAt_gaugeForm hy i))).contMDiffWithinAt)
    (fun _ => contMDiffOn_const) (fun y hy => by
      -- sections which are constant in the gauge
      have h1 (v : V) : F.IsSmoothAt (fun z => (F.turn k z).symm v) y :=
        (InstantonKnot.MetricBundle.isSmoothAt_iff hy.1).2 (contMDiffAt_const.congr_of_eventuallyEq
          (.of_forall fun z => (F.turn k z).apply_symm_apply v))
      have h2 (v : V) := hU y hy.2 _ (h1 v)
      have h3 (v : V) : ContMDiffAt I 𝓘(ℝ, V) ∞ (fun z => r z v) y :=
        (InstantonKnot.MetricBundle.isSmoothAt_iff hy.1).1 (h2 v).1
      have h4 : MDifferentiableAt I 𝓘(ℝ, V →L[ℝ] V) r y :=
        (InstantonKnot.contMDiffAt_clm_of_apply h3).mdifferentiableAt (by simp)
      refine ⟨h4, fun i => ContinuousLinearMap.ext fun v => ?_⟩
      set s : M → V := fun z => (F.turn k z).symm v
      have h5 : ∑ j, T.turn k y i j • F.turn k y (F.deriv j s y) = F.gaugeForm k i y v := by
        have h := F.forms_read_gradient hy.1 (h1 v).isDiffAt i
        rw [show F.read k s = fun _ => v from funext fun z => (F.turn k z).apply_symm_apply v,
          frameDeriv_fun_const, zero_add] at h
        exact h
      have h6 : ∑ j, T.turn k y i j • F'.turn k y (F'.deriv j (fun z => U z (s z)) y) =
          frameDeriv (T.gauge k) i (fun z => r z v) y + F'.gaugeForm k i y (r y v) :=
        F'.forms_read_gradient hy.1 (h2 v).1.isDiffAt i
      have h7 (j : Fin n) : F'.turn k y (F'.deriv j (fun z => U z (s z)) y) =
          r y (F.turn k y (F.deriv j s y)) := by
        rw [hr, LinearIsometryEquiv.symm_apply_apply, (h2 v).2]
      simp only [h7] at h6
      rw [← InstantonKnot.frameDeriv_fun_apply_const _ _ h4, ← sub_eq_of_eq_add h6]
      simp [← h5]) (T.mem_source_index x)
  -- the extension consists of isometries
  have hn {y : M} (hy : y ∈ N) (v : V) : ‖g y v‖ = ‖v‖ := by
    refine tendsto_nhds_unique_of_frequently_eq (((hg.contMDiffAt (hN.mem_nhds hy)).continuousAt
      |>.clm_apply continuousAt_const).norm) (tendsto_const_nhds (x := ‖v‖))
      (((mem_closure_iff_frequently.1 (hS.dense_compl y)).and_eventually
        (hN.mem_nhds hy)).mono fun z hz => ?_)
    rw [hgr ⟨hz.2, hz.1⟩, hr]
    simp only [LinearIsometryEquiv.norm_map]
  have hs : IsOpen (N ∩ T.source k) := hN.inter (T.isOpen_source k)
  let W (y : M) : V ≃ₗᵢ[ℝ] V := if hy : y ∈ N then (F.turn k y).trans
    ((LinearIsometry.toLinearIsometryEquiv ⟨(g y).toLinearMap, hn hy⟩ rfl).trans
      (F'.turn k y).symm) else .refl ℝ V
  have hW {y : M} (hy : y ∈ N) (v : V) : W y v = (F'.turn k y).symm (g y (F.turn k y v)) := by
    simp only [W, dif_pos hy]
    rfl
  refine ⟨_, hs, W, ⟨hxN, T.mem_source_index x⟩, fun k' l' y hy hk' hl' => ?_, fun y hy => ?_⟩
  · refine ((F'.contMDiffAt_change hk' hy.2).clm_comp ((hg.contMDiffAt (hN.mem_nhds hy.1)).clm_comp
      (F.contMDiffAt_change hy.2 hl'))).congr_of_eventuallyEq ?_
    filter_upwards [hN.mem_nhds hy.1] with z hz
    refine ContinuousLinearMap.ext fun v => ?_
    show F'.turn k' z (W z ((F.turn l' z).symm v)) = _
    rw [hW hz]
    simp [InstantonKnot.MetricBundle.change_apply]
  · refine LinearIsometryEquiv.ext fun v => ?_
    rw [hW hy.1.1, hgr ⟨hy.1.1, hy.2⟩, hr]
    simp

end FurtherProofs.Orbifold
