/-
Regions of the plane and a diffeomorphism between them.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.GlueMap
import Canon.Lemmas.FurtherProofs.SingularDetection.PlaneMap
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The plane without two discs

The diffeomorphism of the plane in `PlaneMap` carries the part between a large circle, a small
circle about `-1` and the disc of radius `1 / 2` to the part between a large and a small circle
about the origin and the core of the square.

## Main definitions and results

* `SingularDetection.IsPlaneMap`: these diffeomorphisms.
* `SingularDetection.IsPlaneMap.norm_mem_Ioo`: the annulus.
-/

open GaugeAnalysis.KnotClosure Set Real
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SingularDetection

/-- The norms of the points of the core of the square. -/
theorem norm_mem_Icc_of_mem_core {m : ℝ} (hm : 0 < m) {η : ℂ} (hη : η ∈ planePoint m '' core) :
    rexp (-(m / 2)) ≤ ‖η‖ ∧ ‖η‖ ≤ rexp (m / 2) := by
  obtain ⟨z, hz, rfl⟩ := hη
  have h1 : z.im ^ 2 ≤ (1 / 2) ^ 2 := by
    have := hz.2.2
    simp only [squareLevel] at this
    nlinarith [mul_nonneg (sq_nonneg z.re) (sub_nonneg.2 hz.2.1)]
  obtain ⟨h2, h3⟩ := abs_le.1 (abs_le_of_sq_le_sq h1 (by norm_num))
  rw [norm_planePoint]
  exact ⟨Real.exp_le_exp.2 (by nlinarith), Real.exp_le_exp.2 (by nlinarith)⟩

/-- The diffeomorphism `G` of the plane is the identity far out, a translation near `-1` and the
glueing map near the circle of radius `1 / 2`. -/
structure IsPlaneMap (m δ : ℝ) (G : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) : Prop where
  pos : 0 < m
  delta_pos : 0 < δ
  det_pos ξ : 0 < (fderiv ℝ G ξ).det
  eq_self ξ : rexp m - δ ≤ ‖ξ‖ → G ξ = ξ
  eq_add_one ξ : ‖ξ + 1‖ ≤ rexp (-m) + δ → G ξ = ξ + 1
  halfLine (ξ : ℂ) : (∃ x : ℝ, 1 ≤ x ∧ ξ = -x) ↔ ∃ y : ℝ, 0 ≤ y ∧ G ξ = -y
  eq_planePoint ξ : 1 / 2 ≤ ‖ξ‖ → ‖ξ‖ ≤ 1 / 2 + δ →
    G ξ = planePoint m (squarePoint (‖ξ‖ ^ 2) (ξ / (‖ξ‖ : ℂ)))
  core ξ : ‖ξ‖ ≤ 1 / 2 ↔ G ξ ∈ planePoint m '' core

/-- There are such diffeomorphisms. -/
theorem exists_isPlaneMap : ∃ m δ G, IsPlaneMap m δ G :=
  let ⟨m, δ, G, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_planeMap
  ⟨m, δ, G, h1, h2, h3, h4, h5, h6, h7, h8⟩

namespace IsPlaneMap

variable {m δ : ℝ} {G : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ} (h : IsPlaneMap m δ G) {ξ : ℂ}
include h

/-- The disc about `-1` does not meet the far part. -/
theorem norm_lt_of_norm_add_one_le (hξ : ‖ξ + 1‖ ≤ rexp (-m) + δ) : ‖ξ‖ < rexp m - δ := by
  by_contra! h1
  have h2 := (h.eq_self ξ h1).symm.trans (h.eq_add_one ξ hξ)
  simp at h2

/-- The disc about `-1` does not meet the disc of radius `1 / 2`. -/
theorem half_lt_norm (h1 : ‖ξ + 1‖ ≤ rexp (-m) + δ) (h2 : ‖ξ + 1‖ < rexp (-(m / 2))) :
    1 / 2 < ‖ξ‖ := by
  by_contra! h3
  have h4 := (norm_mem_Icc_of_mem_core h.pos ((h.core ξ).1 h3)).1
  rw [h.eq_add_one ξ h1] at h4
  exact h2.not_ge h4

/-- The part of the plane between the two circles goes to the annulus. -/
theorem norm_mem_Ioo (h1 : ‖ξ‖ < rexp m) (h2 : rexp (-m) < ‖ξ + 1‖) :
    ‖G ξ‖ ∈ Ioo (rexp (-m)) (rexp m) := by
  refine ⟨not_le.1 fun h3 => ?_, not_le.1 fun h3 => ?_⟩
  · have h4 : G (G ξ - 1) = G ξ := by
      rw [h.eq_add_one _ (by simpa using h3.trans (le_add_of_nonneg_right h.delta_pos.le)),
        sub_add_cancel]
    rw [← G.injective h4, sub_add_cancel] at h2
    exact h2.not_ge h3
  · have h4 : G ξ = ξ := G.injective (h.eq_self _ (by linarith [h.delta_pos]))
    rw [h4] at h3
    exact h1.not_ge h3

/-- The shell outside the core lies in the annulus. -/
theorem exp_neg_le_norm (h1 : 1 / 2 ≤ ‖ξ‖) (h2 : ‖ξ‖ ≤ 1 / 2 + δ) (h3 : ‖ξ‖ ≤ 1) :
    rexp (-m) ≤ ‖G ξ‖ := by
  have h0 : 0 < ‖ξ‖ := lt_of_lt_of_le (by norm_num) h1
  have h4 := circle_re_sq_add (phase ξ)
  rw [coe_phase (norm_pos_iff.1 h0)] at h4
  have h5 := (squarePoint_mem (pow_pos h0 2) (by nlinarith) h4).2.1
  have h6 := (abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h5)).2
  rw [h.eq_planePoint ξ h1 h2, norm_planePoint]
  exact Real.exp_le_exp.2 (by nlinarith [h.pos])

end IsPlaneMap

end FurtherProofs.SingularDetection
