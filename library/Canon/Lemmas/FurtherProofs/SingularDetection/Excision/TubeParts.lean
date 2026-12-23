/-
A knot with its meridian and an arc in the coordinates of the tube.
-/
import Canon.Lemmas.FurtherTheory.MeridianCircle.Disks
import Canon.Lemmas.FurtherProofs.SingularDetection.Excision.TubeCharts
import Canon.Lemmas.FurtherProofs.SingularDetection.TwistedLinks
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# A knot with its meridian in the coordinates of the tube

The fibre disc of the tube of a knot over a half turn gives a meridian of the knot and an arc
between them.  In the meridian coordinate the meridian is at `-1` and the arc is the half line to
`-∞`.

## Main definitions and results

* `SingularDetection.meridianLink`: the knot with its meridian and the arc.
* `SingularDetection.meridianPoint_mem_link_iff`, `SingularDetection.meridianPoint_mem_curve_iff`:
  their points.
-/

open GaugeAnalysis.KnotClosure FarTopology.Excision Set Metric Real
open scoped Manifold ContDiff ComplexOrder

noncomputable section

namespace FurtherProofs.SingularDetection

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)

/-- The knot with its meridian over a half turn and the arc between them. -/
abbrev meridianLink : TwistedLink := (FurtherTheory.fibreDisk T 0 π).arcLink.toTwistedLink

/-- The points of the link. -/
theorem mem_meridianLink_link_iff {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    y ∈ (meridianLink T).link ↔ (∃ t, T 0 (t, 0) = y) ∨ ∃ p : Circle, T 0 (π, p) = y := by
  show y ∈ (FurtherTheory.fibreDisk T 0 π).arcLink.link.carrier ↔ _
  have h0 (j : Fin 1) (t : ℝ) : K j t = T 0 (t, 0) := by
    rw [Subsingleton.elim j 0, T.core]
  rw [Knot.Link.carrier, mem_iUnion]
  constructor
  · rintro ⟨i, t, rfl⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact Or.inr ⟨Circle.exp t, by
        rw [SingularInstanton.MeridianDisk.arcLink_link_last]
        rfl⟩
    · exact Or.inl ⟨t, by rw [SingularInstanton.MeridianDisk.arcLink_link_castSucc, h0]⟩
  · rintro (⟨t, rfl⟩ | ⟨p, rfl⟩)
    · exact ⟨Fin.castSucc 0, t, by
        rw [SingularInstanton.MeridianDisk.arcLink_link_castSucc, h0]⟩
    · obtain ⟨t, rfl⟩ := Circle.exp_surjective p
      exact ⟨Fin.last 1, t, by
        rw [SingularInstanton.MeridianDisk.arcLink_link_last]
        rfl⟩

/-- The points of the arc. -/
theorem mem_meridianLink_curve_iff {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    y ∈ (meridianLink T).curve ↔ ∃ s ∈ Icc (0 : ℝ) 1, T 0 (π, s) = y := Iff.rfl

variable {T}

/-- The coordinates of the tube are determined. -/
theorem tubePoint_injective {a b : Circle} {w v : ℂ} (h : tubePoint T a w = tubePoint T b v) :
    a = b ∧ w = v := by
  obtain ⟨-, h1, k, h2⟩ := T.apply_eq_iff.1 h
  refine ⟨?_, h1⟩
  rw [← Circle.exp_arg a, ← Circle.exp_arg b]
  exact Circle.exp_eq_exp.2 ⟨k, le_antisymm (sub_le_iff_le_add'.1 h2.le)
      (le_sub_iff_add_le'.1 h2.ge)⟩

/-- The point of the tube at an angle. -/
theorem apply_eq_tubePoint (t : ℝ) (w : ℂ) : T 0 (t, w) = tubePoint T (Circle.exp t : ℂ) w := by
  rw [← one_mul (Circle.exp t : ℂ), ← Complex.ofReal_one, tubePoint_exp T one_pos]

/-- The link in the coordinates of the tube. -/
theorem tubePoint_mem_link_iff {a : Circle} {w : ℂ} (hw : ‖w‖ < 1) :
    tubePoint T a w ∈ (meridianLink T).link ↔ w = 0 := by
  rw [mem_meridianLink_link_iff]
  constructor
  · rintro (⟨t, h⟩ | ⟨p, h⟩)
    · rw [apply_eq_tubePoint] at h
      exact (tubePoint_injective h).2.symm
    · rw [apply_eq_tubePoint] at h
      rw [← (tubePoint_injective h).2, Circle.norm_coe] at hw
      exact absurd hw (lt_irrefl 1)
  · rintro rfl
    exact Or.inl ⟨Complex.arg a, rfl⟩

/-- A half turn of the circle. -/
theorem circleExp_pi : Circle.exp π = -1 := Circle.ext (by simp)

/-- The arc in the coordinates of the tube. -/
theorem tubePoint_mem_curve_iff {a : Circle} {w : ℂ} (hw : ‖w‖ < 1) :
    tubePoint T a w ∈ (meridianLink T).curve ↔ a = -1 ∧ 0 ≤ w := by
  rw [mem_meridianLink_curve_iff]
  constructor
  · rintro ⟨s, hs, h⟩
    rw [apply_eq_tubePoint] at h
    obtain ⟨rfl, rfl⟩ := tubePoint_injective h
    exact ⟨circleExp_pi, Complex.zero_le_real.2 hs.1⟩
  · rintro ⟨rfl, h⟩
    refine ⟨‖w‖, ⟨norm_nonneg w, hw.le⟩, ?_⟩
    rw [apply_eq_tubePoint, circleExp_pi, ← Complex.eq_coe_norm_of_nonneg h]

/-- The points of the fibre disc over a half turn in the meridian coordinate. -/
theorem apply_pi_eq_meridianPoint {r : ℝ} (hr : 0 < r) (p : Circle) :
    T 0 (π, (r : ℂ) * p) = meridianPoint T p (-(r⁻¹ : ℝ)) := by
  have h : ‖(r : ℂ) * p‖ = r := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  rw [apply_eq_meridianPoint T π (norm_pos_iff.1 (h.symm ▸ hr)), phase_ofReal_mul hr, h,
    circleExp_pi]
  simp

/-- The link in the meridian coordinate. -/
theorem meridianPoint_mem_link_iff {p : Circle} {ξ : ℂ} (hξ : ξ ≠ 0) :
    meridianPoint T p ξ ∈ (meridianLink T).link ↔ ξ = -1 := by
  have h0 (p : Circle) : T 0 (π, p) = meridianPoint T p (-1) := by
    simpa using apply_pi_eq_meridianPoint (T := T) one_pos p
  rw [mem_meridianLink_link_iff]
  constructor
  · rintro (⟨t, h⟩ | ⟨q, h⟩)
    · have h1 := T.disc_eq_of_apply_eq h
      exact absurd h1.symm (by simp [hξ])
    · rw [h0] at h
      exact (meridianPoint_injective T (by simp) hξ h).2.symm
  · rintro rfl
    exact Or.inr ⟨p, h0 p⟩

/-- The arc in the meridian coordinate. -/
theorem meridianPoint_mem_curve_iff {p : Circle} {ξ : ℂ} (hξ : ξ ≠ 0) :
    meridianPoint T p ξ ∈ (meridianLink T).curve ↔ p = 1 ∧ ∃ x : ℝ, 1 ≤ x ∧ ξ = -x := by
  rw [mem_meridianLink_curve_iff]
  constructor
  · rintro ⟨s, hs, h⟩
    rcases hs.1.eq_or_lt with rfl | hs0
    · have h1 := T.disc_eq_of_apply_eq h
      exact absurd h1.symm (by simp [hξ])
    · have h1 := apply_pi_eq_meridianPoint (T := T) hs0 1
      rw [Circle.coe_one, mul_one, h] at h1
      obtain ⟨h2, h3⟩ := meridianPoint_injective T hξ (by simp [hs0.ne']) h1
      exact ⟨h2, s⁻¹, (one_le_inv₀ hs0).2 hs.2, h3⟩
  · rintro ⟨rfl, x, hx, rfl⟩
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    refine ⟨x⁻¹, ⟨by positivity, inv_le_one_of_one_le₀ hx⟩, ?_⟩
    simpa using apply_pi_eq_meridianPoint (T := T) (inv_pos.2 hx0) 1

/-- The link and the arc lie in the tube. -/
theorem notMem_meridianLink {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∉ T 0 '' (univ ×ˢ ball 0 2)) :
    y ∉ (meridianLink T).link ∧ y ∉ (meridianLink T).curve := by
  rw [mem_meridianLink_link_iff, mem_meridianLink_curve_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨t, rfl⟩ | ⟨p, rfl⟩)
    · exact hy ⟨_, ⟨trivial, by simp⟩, rfl⟩
    · exact hy ⟨_, ⟨trivial, by simp [Circle.norm_coe]⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    refine hy ⟨_, ⟨trivial, ?_⟩, rfl⟩
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact hs.2.trans_lt one_lt_two

end FurtherProofs.SingularDetection
