/-
Sections which are constant in a chart of a bundle with a flat connection.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Monodromy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Forms

/-!
# Constant sections

If the form zero is a connection of a bundle, then the changes of frames are locally constant, and
the sections which are constant in a chart are parallel.

## Main result

* `FurtherProofs.InstantonKnot.Official.isParallelAt_chartTurn_symm`: these sections.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Manifold InstantonWeb

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] {A : BifoldAtlas n I M (∅ : Set M)}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}

/-- **Constant sections are parallel** for the connection zero. -/
theorem isParallelAt_chartTurn_symm (hP : P.IsConnection (0 : FrameOneForm A)) {i : A.Index} {p : M}
    (hi : p ∈ A.chart i '' A.domain i) (q : ℍ[ℝ]) :
    (quaternionBundle (I := I) g ho hA hP).IsParallelAt
      (fun x => (chartTurn (I := I) g ho hA P i x).symm q) p := by
  set F := quaternionBundle (I := I) g ho hA hP
  set k := (frameCover (I := I) g ho hA).toMetricFrame.index p
  have hk : p ∈ A.chart k.1 '' A.domain k.1 :=
    (frameCover (I := I) g ho hA).toMetricFrame.mem_source_index p
  have hc := contMDiffAt_change (I := I) P hA hk hi
  have h0 (j : A.Index) (v : TangentSpace I p) : formValue (0 : FrameOneForm A) j p v = 0 := by
    rw [formValue_apply]
    exact Finset.sum_eq_zero fun μ _ => FlatModel.smul_zero_end _
  have h1 : F.read k (fun x => (chartTurn (I := I) g ho hA P i x).symm q) =ᶠ[𝓝 p]
      fun x => (q.re : ℍ[ℝ]) + imAction (change (I := I) P hA k.1 i x) q := by
    filter_upwards [(A.isOpen_image i _ (A.isOpen_domain i) Subset.rfl).mem_nhds hi,
      (A.isOpen_image k.1 _ (A.isOpen_domain k.1) Subset.rfl).mem_nhds hk] with x hxi hxk
    refine (turn_eq_chartTurn g ho hA hP hxk _).trans ?_
    rw [← quaternionTurn_chartTurn g ho hA hxk hxi, LinearIsometryEquiv.apply_symm_apply,
      quaternionTurn_eq (isRotation_change P hA hxk hxi)]
  have hL := (imAction.flip q).toContinuousLinearMap.contMDiff (n := ∞)
  have hs : F.IsSmoothAt (fun x => (chartTurn (I := I) g ho hA P i x).symm q) p :=
    (contMDiffAt_const.add (hL.contMDiffAt.comp p hc)).congr_of_eventuallyEq h1
  refine ⟨hs, PiLp.ext fun j => (F.turn k p).injective ?_⟩
  set e := (frameCover (I := I) g ho hA).toMetricFrame.frame
  have h2 (q : ℍ[ℝ]) : F.form k j p q = 0 := by
    show imAction (formValue (0 : FrameOneForm A) k.1 p (e j p)) q = 0
    rw [h0, map_zero, LinearMap.zero_apply]
  have h3 : frameDeriv e j (change (I := I) P hA k.1 i) p = 0 := by
    have h := change_mul_formValue hP hA hi hk e j
    rwa [h0, h0, mul_zero, zero_mul, add_zero, eq_comm] at h
  refine (MetricBundle.turn_deriv hk hs.isDiffAt j).trans ?_
  rw [h2, add_zero]
  have hd := hc.mdifferentiableAt (by simp)
  rw [frameDeriv, h1.mfderiv_eq]
  refine (frameDeriv_fun_add e j mdifferentiableAt_const
    ((imAction.flip q).toContinuousLinearMap.mdifferentiableAt.comp p hd)).trans ?_
  rw [frameDeriv_fun_const, zero_add]
  refine (frameDeriv_clm_apply e j (imAction.flip q).toContinuousLinearMap hd).trans ?_
  rw [h3, map_zero]
  exact (map_zero _).symm

end FurtherProofs.InstantonKnot.Official
