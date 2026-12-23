/-
The crossing of the longitude and the meridian of a surgery triangle.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleTransverse

/-!
# The axes of a surgery triangle

The longitude and the meridian of the frame of a surgery triangle cross in one point, at their
parameters `1`, and the meridian crosses from the right to the left.

## Main results

* `FurtherProofs.ContactClass.longitude_eq_meridian_iff`: the common point.
* `FurtherProofs.ContactClass.im_longitude_meridian_pos`: the sign of the crossing.
-/

open Set Function Topology HeegaardFloer FloerAnalysis FloerAnalysis.Surgery
open scoped Manifold ContDiff ComplexConjugate Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)

/-- The points of the longitude. -/
theorem longitude_exp (s : ℝ) :
    graphCircle F.longitudeChart 0 (Circle.exp s) = F.torus (s / (2 * π), 0) :=
  Manifold.circleDescent_exp (F.periodic_longitudeChart (h := fun _ => 0) fun _ => ⟨0, by simp⟩) s

/-- The points of the meridian. -/
theorem meridian_exp (s : ℝ) :
    graphCircle F.meridianChart 0 (Circle.exp s) = F.torus (0, s / (2 * π)) :=
  Manifold.circleDescent_exp F.periodic_meridianChart s

/-- The longitude and the meridian have one common point. -/
theorem longitude_eq_meridian_iff (s u : Circle) :
    graphCircle F.longitudeChart 0 s = graphCircle F.meridianChart 0 u ↔ s = 1 ∧ u = 1 := by
  have hp := Real.two_pi_pos
  constructor
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective s
    obtain ⟨u, rfl⟩ := Circle.exp_surjective u
    rw [longitude_exp, meridian_exp, Circle.exp_eq_one, Circle.exp_eq_one]
    intro h
    obtain ⟨⟨m, hm⟩, n, hn⟩ := F.torus_injective _ (F.longitude_mem_cross _) _
      (F.meridian_mem_cross _) h
    refine ⟨⟨m, ?_⟩, -n, ?_⟩
    · field_simp at hm
      linarith
    · push_cast
      field_simp at hn
      linarith
  · rintro ⟨rfl, rfl⟩
    rw [← Circle.exp_zero, longitude_exp, meridian_exp, zero_div]

/-- The longitude is an embedded circle. -/
theorem isSmoothEmbedding_longitude [RiemannSurface S] :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (graphCircle F.longitudeChart 0) :=
  F.isSmoothEmbedding_longitudeChart (h := fun _ => 0) contDiff_const (fun _ => ⟨0, by simp⟩)
    F.longitude_mem_cross

/-- **The sign of the crossing of longitude and meridian.** -/
theorem im_longitude_meridian_pos [RiemannSurface S] :
    0 < (conj (velocity (graphCircle F.longitudeChart 0) 1) *
      velocity (graphCircle F.meridianChart 0) 1).im := by
  have hp := Real.two_pi_pos
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ cross F.radius := by simpa using F.longitude_mem_cross 0
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) F.torus (0, 0) :=
    (F.torus_isLocalDiffeomorphAt _ h0).mdifferentiableAt (by simp)
  have h1 : velocity (graphCircle F.longitudeChart 0) 1 =
      Isotopy.bandDeriv F.torus (0, 0) (1 / (2 * π), 0) := by
    have := TriangleFrame.velocity_eq_bandDeriv (c := graphCircle F.longitudeChart 0)
      (G := F.torus) (q := fun s => (s / (2 * π), 0)) (θ := 0) (v := (1 / (2 * π), 0))
      (((isSmoothEmbedding_longitude F).contMDiff.comp contMDiff_circleExp).of_le (by simp))
      (by simpa using hd) (((hasDerivAt_id _).div_const _).prodMk (hasDerivAt_const _ _))
      (longitude_exp F)
    simpa using this
  have h2 : velocity (graphCircle F.meridianChart 0) 1 =
      Isotopy.bandDeriv F.torus (0, 0) (0, 1 / (2 * π)) := by
    have := TriangleFrame.velocity_eq_bandDeriv (c := graphCircle F.meridianChart 0)
      (G := F.torus) (q := fun s => (0, s / (2 * π))) (θ := 0) (v := (0, 1 / (2 * π)))
      ((F.isSmoothEmbedding_meridianChart.contMDiff.comp contMDiff_circleExp).of_le (by simp))
      (by simpa using hd) ((hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).div_const _))
      (meridian_exp F)
    simpa using this
  have h3 : 0 < signedArea (Isotopy.bandDeriv F.torus (0, 0) (1, 0))
    (Isotopy.bandDeriv F.torus (0, 0) (0, 1)) := F.torus_pos (0, 0) h0
  rw [im_conj_mul_eq_signedArea, h1, h2, Isotopy.signedArea_map]
  have h4 : 0 < 1 / (2 * π) := by positivity
  refine (mul_pos (mul_pos h4 h4) h3).trans_eq ?_
  simp

end FurtherProofs.ContactClass

end
