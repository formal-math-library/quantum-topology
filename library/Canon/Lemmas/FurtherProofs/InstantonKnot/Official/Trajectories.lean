/-
The trajectories of the instanton complex of a marked three-manifold.
-/
import Canon.Lemmas.InstantonFloer.Admissible.TrajectoryEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Classes
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Trajectory

/-!
# Trajectories between generators

The trajectories which the instanton complex counts between two generators are those of the slice
term of the quaternion bundle which start at the representative of the first and end in the class of
the second.

## Main result

* `FurtherProofs.InstantonKnot.mem_trajectories_iff`.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold InstantonWeb InstantonFloer.Admissible GaugeAnalysis GaugeAnalysis.Marking

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] {w : Set M}
  {o : Manifold.Orientation I M} {a : InstantonFloer.Admissible.FloerData o w}

/-- **The trajectories between two generators** are those of the slice term. -/
theorem mem_trajectories_iff {θ : M → ℂ} (hw : IsTransverseCurve I θ w)
    {c : MarkedConnection a.atlas univ w} (hA : ∀ i, Convex ℝ (a.atlas.domain i))
    {S : SliceTerm (Official.quaternionBundle (I := I) a.metric a.isOriented hA c.isConnection)}
    (hS : Official.IsTermOf a.metric a.isOriented hA a.perturbation c.spin c.isConnection S)
    {d : OrientationData a} {x y : a.CriticalClass} {B₀ : FrameOneForm a.atlas}
    {hB₀ : c.bundle.IsConnection B₀} (hd : d.rep x = ⟨c.bundle, B₀, hB₀, c.spin, c.isMarking⟩)
    {C : ℝ → FrameOneForm a.atlas} {k : ℤ} :
    C ∈ d.trajectories x y k ↔ HasIndex a.metric a.perturbation c.spin C k ∧
      (∀ t, c.bundle.IsConnection (C t)) ∧ ∃ Y : {b // S.IsCritical b},
        Official.classEquiv a.toWebData hA hw c hS ⟦Y⟧ = y ∧
          S.IsTrajectory (Official.toForm (I := I) a.metric a.isOriented hA (B₀ - c.form)) Y.1
            fun t => Official.toForm (I := I) a.metric a.isOriented hA (C t - c.form) := by
  have hy : (Quot.mk _ (d.representative y).1 : a.CriticalClass) = y := (d.representative y).2
  have h0 {β : FrameOneForm a.atlas} (hβ : c.bundle.IsConnection β) :
      c.form + Official.ofForm (I := I) a.metric a.isOriented hA c.bundle
        (Official.toForm (I := I) a.metric a.isOriented hA (β - c.form)) = β := by
    rw [Official.ofForm_toForm _ _ _ c.isConnection (isOneForm_sub hβ c.isConnection),
      add_sub_cancel]
  simp only [OrientationData.trajectories, OrientationData.isEnd_iff_of_rep_eq hd rfl]
  rw [hd]
  refine ⟨fun ⟨τ, β, ⟨hβ, hτ, hc, hL⟩, h, hk⟩ => ⟨hk, h.1, ?_⟩, fun ⟨hk, hC, Y, hY, h⟩ => ?_⟩
  · have h1 : (d.rep y).IsIso ⟨c.bundle, β, hβ, c.spin, c.isMarking⟩ τ := ⟨hτ, hc, hL⟩
    have h2 := mem_criticalSet_of_isIso a.metric a.perturbation h1 (d.representative y).1.2
    refine ⟨⟨_, (Official.isCritical_toForm_iff _ _ hA c.isConnection hS hβ).2 h2⟩, ?_,
      Official.isTrajectory_of_isFlowLine a.metric a.isOriented hA c.isConnection hS hB₀ hβ h⟩
    exact ((criticalClass_eq_iff a.toWebData _ _).2
      ⟨τ, hτ, (congrArg (Carries τ (d.rep y).form) (h0 hβ)).mpr hc, hL⟩).symm.trans hy
  · obtain ⟨τ, hτ, hc, hL⟩ := (criticalClass_eq_iff a.toWebData _ _).1 (hy.trans hY.symm)
    have h2 := Official.isFlowLine_of_isTrajectory a.metric a.isOriented hA c.isConnection hS h
    simp only [h0 hB₀, h0 (hC _)] at h2
    exact ⟨τ, _, ⟨(Official.ofCritical a.toWebData hA c hS Y).1.isConnection, hτ, hc, hL⟩, h2, hk⟩

end FurtherProofs.InstantonKnot
