import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Existence.Standard.Curves
import Mathlib.Order.CompletePartialOrder

/-!
# The chart about infinity in the standard layout

The chart of the standard surface at infinity is the inverse of the coordinate.  A small closed
disc of it of radius `r` about infinity consists of infinity and of the points of the cut surface
whose coordinate is at least `r⁻¹` far, and its rim is drawn at that distance.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel.mem_cutDomain_of_mem_disc`: the
  points of a small disc.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel.mem_disc_of_le_norm_coord`: the
  converse. -/

noncomputable section

open Set Metric

open scoped Manifold Topology

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel

open FurtherProofs.DInvariant

variable {n : ℕ}

/-- The chart at infinity is the inverse coordinate. -/
theorem chartAt_infinity : chartAt ℂ (infinity : Point n) = chart .puncture :=
  (chartAt_eq _).trans (congrArg chart patchAt_infinity)

/-- Its centre goes to zero. -/
theorem chartAt_infinity_self : chartAt ℂ (infinity : Point n) infinity = 0 := by
  rw [chartAt_infinity]
  simpa [param, infPoint_zero] using
    chart_param (k := .puncture) (mem_ball_self (by positivity) : (0 : ℂ) ∈ infDom n)

/-- Its inverse is the parametrisation. -/
theorem chartAt_infinity_symm (u : ℂ) : (chartAt ℂ (infinity : Point n)).symm u = infPoint u := by
  rw [chartAt_infinity]
  rfl

/-- Small radii are in the domain. -/
theorem closedBall_subset_target {R : ℝ} (hR : R ≤ (4 * (n : ℝ) + 4)⁻¹) :
    closedBall (chartAt ℂ (infinity : Point n) infinity) R ⊆
      (chartAt ℂ (infinity : Point n)).target := by
  rw [chartAt_infinity_self, chartAt_infinity]
  exact (closedBall_subset_closedBall hR).trans closedBall_subset_infDom

/-- **A small disc about infinity** consists, besides infinity, of far points of the cut
surface. -/
theorem mem_cutDomain_of_mem_disc {r : ℝ} (hr : r ≤ (4 * (n : ℝ) + 4)⁻¹) {x : Point n}
    (hx : x ∈ (chartAt ℂ (infinity : Point n)).symm ''
      closedBall (chartAt ℂ (infinity : Point n) infinity) r) (h : x ≠ infinity) :
    x ∈ cutDomain infinity circleAt ∧ r⁻¹ ≤ ‖coord x‖ := by
  obtain ⟨u, hu, rfl⟩ := hx
  rw [chartAt_infinity_self, mem_closedBall_zero_iff] at hu
  rw [chartAt_infinity_symm] at h ⊢
  have h0 : u ≠ 0 := fun e => h (by rw [e, infPoint_zero])
  have ho := inv_mem_openPlane
    (closedBall_subset_infDom (mem_closedBall_zero_iff.2 (hu.trans hr))) h0
  rw [infPoint_of_ne h0, coord_point (isPlanePoint_of_mem_openPlane ho), cutDomain_eq, norm_inv]
  exact ⟨⟨_, ho, rfl⟩, inv_anti₀ (norm_pos_iff.2 h0) hu⟩

/-- The rim of a small disc is drawn at the inverse radius. -/
theorem norm_coord_rim {r : ℝ} (hr0 : 0 < r) (hr : r ≤ (4 * (n : ℝ) + 4)⁻¹) (u : Circle) :
    ‖coord ((chartAt ℂ (infinity : Point n)).symm
      (chartAt ℂ (infinity : Point n) infinity + r * u))‖ = r⁻¹ := by
  have hn : ‖(r : ℂ) * u‖ = r := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have h0 : (r : ℂ) * u ≠ 0 := norm_pos_iff.1 (hn.symm ▸ hr0)
  rw [chartAt_infinity_self, zero_add, chartAt_infinity_symm, infPoint_of_ne h0,
    coord_point (isPlanePoint_of_mem_openPlane (inv_mem_openPlane
      (closedBall_subset_infDom (mem_closedBall_zero_iff.2 (hn.le.trans hr))) h0)), norm_inv, hn]

/-- **The far points of the cut surface lie in the disc.** -/
theorem mem_disc_of_le_norm_coord {r : ℝ} (hr0 : 0 < r) {x : Point n}
    (hx : x ∈ cutDomain infinity circleAt) (h : r⁻¹ ≤ ‖coord x‖) :
    x ∈ (chartAt ℂ (infinity : Point n)).symm ''
      closedBall (chartAt ℂ (infinity : Point n) infinity) r := by
  rw [cutDomain_eq] at hx
  obtain ⟨w, hw, rfl⟩ := hx
  rw [coord_point (isPlanePoint_of_mem_openPlane hw)] at h
  have h0 : w ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hr0).trans_le h)
  refine ⟨w⁻¹, ?_, ?_⟩
  · rw [chartAt_infinity_self, mem_closedBall_zero_iff, norm_inv]
    exact inv_le_of_inv_le₀ hr0 h
  · rw [chartAt_infinity_symm, infPoint_of_ne (inv_ne_zero h0), inv_inv]

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel
