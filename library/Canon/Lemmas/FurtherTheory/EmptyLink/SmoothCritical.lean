/-
Smooth flat connections among the flat connections of Sobolev class.
-/
import Canon.Lemmas.FurtherTheory.EmptyLink.SmoothGauge
import Canon.Lemmas.InstantonFloer.Closed.ChernSimonsGauge

/-!
# Smooth flat connections of the trivial bundle and the empty link

On a closed three-manifold a smooth connection lies in the space of flat singular connections for
the empty link exactly when its curvature vanishes.

* `FurtherTheory.EmptyLink.mem_flatConnections_iff`: this comparison.
-/

open Set MeasureTheory Module Manifold InstantonFloer.Closed
open InstantonFloer (flatConnections)
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherTheory.EmptyLink

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {B₀ A : Form M} {k : ℕ}

/-- **A smooth connection is a flat singular connection for the empty link exactly when it is
flat.** -/
theorem mem_flatConnections_iff (hB₀ : IsConnection B₀) (hA : IsConnection A) :
    A ∈ flatConnections e.isFrame B₀ k ↔ starCurvature e A = 0 := by
  have := isOpenPosMeasure_frameVolume e.isFrame
  have hd : ∀ a b, IsWeakFrameDeriv e.isFrame a (A b) (e.deriv a (A b)) := fun a b =>
    isWeakFrameDeriv_frameDeriv e.isFrame a ((hA b).1.of_le (by simp))
  constructor
  · rintro ⟨-, D, hD, hF⟩
    refine funext fun i => ((continuous_starCurvature e hA i).ae_eq_iff_eq (frameVolume e.toFun)
      continuous_const).1 ?_
    filter_upwards [hF i, (hD (i + 1) (i + 2)).ae_eq (hd (i + 1) (i + 2)),
      (hD (i + 2) (i + 1)).ae_eq (hd (i + 2) (i + 1))] with x hx h1 h2
    rw [InstantonFloer.starCurvature, h1, h2] at hx
    exact hx
  · intro h
    refine ⟨⟨fun i => ae_of_all _ (hA i).2, (memCovariantL2Sobolev_iff (fun a => (hB₀ a).1) k).2
      fun J => memFrameL2Sobolev_of_contMDiff e.isFrame k ((hA _).1.sub (hB₀ _).1)⟩, _, hd,
      fun i => ae_of_all _ fun x => congrFun (congrFun h i) x⟩

end FurtherTheory.EmptyLink
