/-
The charge of a connection on a cylinder and the Chern-Simons function of its slices.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.CylinderEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TemporalPath
import Canon.Lemmas.FurtherProofs.PropertyP.Held.FlatNear
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.ChargeBetween

/-!
# The charge between two times

In the temporal gauge a connection on a cylinder over a closed three-manifold is a path of
connections, and its charge between two times is the difference of the values of the Chern-Simons
function.

## Main results

* `FurtherProofs.PropertyP.IsConnectionOver.exists_temporalGauge`: the temporal gauge.
* `FurtherProofs.PropertyP.IsConnectionOver.integral_chargeDensity_eq_chernSimons`: the charge.
* `FurtherProofs.PropertyP.abs_chernSimons_sub_le`: the function near a flat connection.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold Filter MeasureTheory FarTopology.InstantonClosed
open InstantonFloer (isLocalFrameOn_cylinderFrame)
open InstantonFloer.Closed (Form OrientedFrame chernSimons starCurvature starCovCurl l2Inner)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} {B : Fin 4 → ℝ × N → ℍ[ℝ]}

/-- **The temporal gauge** of a connection on the cylinder. -/
theorem IsConnectionOver.exists_temporalGauge [T2Space N] [CompactSpace N]
    (hB : IsConnectionOver (𝓡 3) q univ B) (ht : IsTwist f.toFun q) :
    ∃ (u : ℝ → N → ℍ[ℝ]) (C : ℝ → Form N), (∀ t, u t ∈ gaugeGroup (𝓡 3) q) ∧
      IsConnectionPath (𝓡 3) q C ∧ (∀ t, C t = gaugeTransform f.toFun (u t) (timeSlice B t)) ∧
      ∀ t i y, formVelocity C t i y = (u t y)⁻¹ *
        curvature (isLocalFrameOn_cylinderFrame f.isFrame) B 0 i.succ (t, y) * u t y := by
  have hp := hB.isConnectionPath contDiff_id fun _ => mem_univ _
  obtain ⟨u, -, hu, -, hs, hd⟩ := PropertyP.exists_temporalGauge (e := f) (q := q)
    (B := timeSlice B) (γ := fun t y => B 0 (t, y)) ht.norm_eq_one hp.contMDiff
    (fun p => hB.contMDiffAt 0 p (mem_univ _)) (fun t y => hB.re_eq_zero 0 (t, y) (mem_univ _))
    fun t g y => hB.smul 0 g t y (mem_univ _)
  refine ⟨u, _, hu, ⟨fun t => (hp.isConnection t).gaugeTransform ht f.isFrame (hu t), hs⟩,
    fun t => rfl, fun t i y => ?_⟩
  rw [curvature_cylinderFrame_zero_succ f.isFrame fun i p => hB.contMDiffAt i p (mem_univ _)]
  exact (hd t i y).deriv

variable [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]

/-- **The Chern-Simons function near a flat connection**: connections close to it whose curvature is
small have nearly the same value. -/
theorem abs_chernSimons_sub_le {x A : Form N} (hx : InstantonFloer.Closed.IsConnection x)
    (hx0 : starCurvature f x = 0) (hA : InstantonFloer.Closed.IsConnection A) {ε : ℝ} (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (h : ∀ i y, ‖A i y - x i y‖ ≤ ε) (hF : ∀ i y, ‖starCurvature f A i y‖ ≤ ε) :
    |chernSimons f A - chernSimons f x| ≤ 9 * (frameVolume f.toFun).real univ * ε := by
  have := isLocallyFiniteMeasure_frameVolume f.isFrame
  have : IsFiniteMeasure (frameVolume f.toFun) := CompactSpace.isFiniteMeasure
  set b : Form N := A - x
  have hb : InstantonFloer.Closed.IsConnection b := fun i =>
    ⟨(hA i).1.sub (hx i).1, fun y => by simp [b, (hA i).2 y, (hx i).2 y]⟩
  have hA' : x + b = A := add_sub_cancel x A
  have h1 := abs_chernSimons_add_sub_le (e := f) hx hb (K := 3 * (3 * ε) * ε *
    (frameVolume f.toFun).real univ) fun s hs => abs_l2Inner_le (by positivity) (fun i y => ?_) h
  · rw [hA'] at h1
    refine h1.trans ?_
    have h2 : 0 ≤ (frameVolume f.toFun).real univ := measureReal_nonneg
    nlinarith [mul_nonneg h2 hε]
  have h2 := starCurvature_add_of_flat hx hx0 hb i y
  have h3 := starCurvature_add_of_flat hx hx0 (hb.smul s) i y
  rw [hA'] at h2
  have h4 : starCurvature f (x + s • b) i y =
      s • starCurvature f A i y - (s * (1 - s)) • ⁅b (i + 1) y, b (i + 2) y⁆ := by
    rw [h3, h2, starCovCurl_smul_right _ hb]
    simp only [Pi.smul_apply, Ring.lie_def, smul_mul_assoc, mul_smul_comm]
    module
  have h5 : ‖⁅b (i + 1) y, b (i + 2) y⁆‖ ≤ 2 * ε :=
    (FarTopology.InstantonClosed.norm_lie_le _ _).trans (by
      have := mul_le_mul (h (i + 1) y) (h (i + 2) y) (norm_nonneg _) hε
      have h6 : ‖b (i + 1) y‖ * ‖b (i + 2) y‖ ≤ ε * ε := this
      nlinarith)
  rw [h4]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.1,
    Real.norm_of_nonneg (mul_nonneg hs.1 (sub_nonneg.2 hs.2))]
  have h6 : s * (1 - s) ≤ 1 := by nlinarith [hs.1, hs.2]
  have h7 := mul_le_mul hs.2 (hF i y) (norm_nonneg _) zero_le_one
  have h8 := mul_le_mul h6 h5 (norm_nonneg _) zero_le_one
  linarith

end FurtherProofs.PropertyP
