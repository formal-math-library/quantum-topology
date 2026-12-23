/-
Official trajectories on the bundle of their start.
-/
import Canon.InstantonFloer.Admissible.Operators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Classes
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Trajectory

/-!
# Trajectories from the representative of a generator

The trajectories of the instanton complex from one generator to another start at the representative
of the first one and end at any connection of the second class.  They are the trajectories of a
slice term from zero to the gauge transforms of one connection.

## Main result

* `FurtherProofs.InstantonKnot.Official.exists_mem_trajectories_iff`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open GaugeAnalysis.BifoldConnection InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [I.Boundaryless] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] {o : Manifold.Orientation I M} {w : Set M}
  {a : InstantonFloer.Admissible.FloerData o w} (d : OrientationData a) (x y : a.CriticalClass)
  {θ : M → ℂ}

/-- The connections of the class `y` on the bundle of `x` are the transforms of one of them. -/
theorem exists_isEnd_iff (hw : IsTransverseCurve I θ w) :
    ∃ Y, ∀ β, (d.rep x).bundle.IsConnection β → ((∃ τ, d.IsEnd x y τ β) ↔
      (quaternionBundle (I := I) a.metric a.isOriented (fun i => (a.isPositive i).1)
        (d.rep x).isConnection).IsGaugeEquivalent Y
          (toForm (I := I) a.metric a.isOriented (fun i => (a.isPositive i).1)
            (β - (d.rep x).form))) := by
  obtain ⟨τ₀, hτ₀, hL₀⟩ :=
    exists_isBundleIso_of_isTransverseCurve hw (d.rep y).isMarking (d.rep x).isMarking
  have hβ₀ := isConnection_carriedForm hτ₀ (d.rep y).isConnection
  let c (β : FrameOneForm a.atlas) (hβ : (d.rep x).bundle.IsConnection β) :
      MarkedConnection a.atlas univ w := ⟨_, β, hβ, (d.rep x).spin, (d.rep x).isMarking⟩
  have h0 : (d.rep y).IsIso (c _ hβ₀) τ₀ := ⟨hτ₀, carries_carriedForm hτ₀, hL₀⟩
  refine ⟨_, fun β hβ => Iff.trans ⟨fun ⟨τ, h⟩ => ?_, fun ⟨τ, h⟩ => ?_⟩ (isGaugeEquivalent_iff
    a.metric a.isOriented (fun i => (a.isPositive i).1) hw (d.rep x) hβ hβ₀).symm⟩
  · have h1 : (d.rep y).IsIso (c β hβ) τ := h.2
    exact ⟨_, isIso_trans (isIso_symm h1) h0⟩
  · have h1 : (c β hβ).IsIso (c _ hβ₀) τ := h
    exact ⟨_, hβ, isIso_trans h0 (isIso_symm h1)⟩

variable {d x y} [MeasurableSpace M] [BorelSpace M]
  {S : SliceTerm (quaternionBundle (I := I) a.metric a.isOriented (fun i => (a.isPositive i).1)
    (d.rep x).isConnection)}
  (hS : IsTermOf a.metric a.isOriented (fun i => (a.isPositive i).1) a.perturbation (d.rep x).spin
    (d.rep x).isConnection S)

include hS

/-- **Official trajectories** are trajectories of the slice term on the bundle of their start. -/
theorem exists_mem_trajectories_iff (hw : IsTransverseCurve I θ w) :
    ∃ Y, ∀ (n : ℤ) (B : ℝ → FrameOneForm a.atlas), B ∈ d.trajectories x y n ↔
      HasIndex a.metric a.perturbation (d.rep x).spin B n ∧
        (∀ t, (d.rep x).bundle.IsConnection (B t)) ∧
          ∃ g ∈ (quaternionBundle (I := I) a.metric a.isOriented (fun i => (a.isPositive i).1)
            (d.rep x).isConnection).gaugeGroup, S.IsTrajectory 0
              ((quaternionBundle (I := I) a.metric a.isOriented (fun i => (a.isPositive i).1)
                (d.rep x).isConnection).gaugeTransform g Y)
              fun t => toForm (I := I) a.metric a.isOriented (fun i => (a.isPositive i).1)
                (B t - (d.rep x).form) := by
  obtain ⟨Y, hY⟩ := exists_isEnd_iff d x y hw
  refine ⟨Y, fun n B => ⟨fun ⟨τ, β, he, hB, hn⟩ => ?_, fun ⟨hn, hc, g, hg, h⟩ => ?_⟩⟩
  · obtain ⟨g, hg, hgY⟩ := (hY β he.1).1 ⟨τ, he⟩
    have h1 := isTrajectory_of_isFlowLine a.metric a.isOriented (fun i => (a.isPositive i).1)
      (d.rep x).isConnection hS (d.rep x).isConnection he.1 hB
    rw [toForm_sub, sub_self, ← hgY] at h1
    exact ⟨hn, hB.1, g, hg, h1⟩
  · have hA := fun i => (a.isPositive i).1
    have h1 := isFlowLine_of_isTrajectory a.metric a.isOriented hA (d.rep x).isConnection hS h
    obtain ⟨hZ, -⟩ := h.exists_orderSize_right_le finrank_euclideanSpace_fin
    have hβ := isConnection_add (d.rep x).isConnection
      (isOneForm_ofForm a.metric a.isOriented hA (d.rep x).isConnection hZ.1.1)
    obtain ⟨τ, hτ⟩ := (hY _ hβ).2 ⟨g, hg, by
      rw [add_sub_cancel_left, toForm_ofForm _ _ _ _ hZ.1.2]⟩
    have h2 {β : FrameOneForm a.atlas} (hβ : (d.rep x).bundle.IsConnection β) :
        (d.rep x).form + ofForm (I := I) a.metric a.isOriented hA (d.rep x).bundle
          (toForm (I := I) a.metric a.isOriented hA (β - (d.rep x).form)) = β := by
      rw [ofForm_toForm a.metric a.isOriented hA (d.rep x).isConnection
        (isOneForm_sub hβ (d.rep x).isConnection), add_sub_cancel]
    have h3 := h2 (d.rep x).isConnection
    rw [toForm_sub, sub_self] at h3
    simp only [h2 (hc _), h3] at h1
    exact ⟨τ, _, hτ, h1, hn⟩

end FurtherProofs.InstantonKnot.Official
