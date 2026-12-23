/-
Coordinates at a crossing.
-/
import Canon.Lemmas.FloerLinks.SameLink.CrossParam

/-!
# Coordinates at a crossing

Two independent vectors give coordinates at a point; a quadrilateral with its corners on the two
lines through the point is the region of a box that meets the sides of the box in corners only.

## Main results

* `FloerLinks.SameLink.coordinates_unique`: coordinates are unique.
* `FloerLinks.SameLink.exists_coordinates_of_mem_hull`: the quadrilateral of a crossing.
-/

open Set AffineMap GlFoam

noncomputable section

namespace FloerLinks.SameLink

variable {v w X : ℝ × ℝ}

/-- Independent vectors give unique coordinates. -/
theorem coordinates_unique (h : det2 v w ≠ 0) {a b a' b' : ℝ}
    (he : X + a • v + b • w = X + a' • v + b' • w) : a = a' ∧ b = b' := by
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ h₂
  simp only [det2] at h
  have k₁ : (a - a') * (v.1 * w.2 - v.2 * w.1) = 0 := by linear_combination w.2 * h₁ - w.1 * h₂
  have k₂ : (b - b') * (v.1 * w.2 - v.2 * w.1) = 0 := by linear_combination v.1 * h₂ - v.2 * h₁
  exact ⟨sub_eq_zero.1 ((mul_eq_zero.1 k₁).resolve_right h),
    sub_eq_zero.1 ((mul_eq_zero.1 k₂).resolve_right h)⟩

/-- Every vector has coordinates. -/
theorem eq_smul_add_smul (h : det2 v w ≠ 0) (u : ℝ × ℝ) :
    u = (det2 u w / det2 v w) • v + (det2 v u / det2 v w) • w := by
  have key : det2 v w • u = det2 u w • v + det2 v u • w := by
    ext <;> simp [det2] <;> ring
  calc u = (det2 v w)⁻¹ • det2 v w • u := (inv_smul_smul₀ h u).symm
    _ = _ := by rw [key, smul_add, smul_smul, smul_smul, inv_mul_eq_div, inv_mul_eq_div]

/-- The points of the quadrilateral on two lines through its centre: inside the box, and on its
sides only at the corners. -/
theorem exists_coordinates_of_mem_hull {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) {z : ℝ × ℝ}
    (hz : z ∈ convexHull ℝ
      ({X + (-ρ) • v, X + ρ • v, X + (-η) • w, X + η • w} : Set (ℝ × ℝ))) :
    ∃ a b : ℝ, z = X + a • v + b • w ∧ |a| ≤ ρ ∧ |b| ≤ η ∧ (|a| = ρ → b = 0) ∧
      (|b| = η → a = 0) := by
  rw [← convexJoin_segments, mem_convexJoin] at hz
  obtain ⟨x, hx, y, hy, hz⟩ := hz
  rw [segment_eq_image] at hx hy hz
  obtain ⟨i, hi, rfl⟩ := hx
  obtain ⟨j, hj, rfl⟩ := hy
  obtain ⟨l, hl, rfl⟩ := hz
  set p := (1 - i) * (-ρ) + i * ρ with hp
  set q := (1 - j) * (-η) + j * η with hq
  have hp' : |p| ≤ ρ := abs_le.2 ⟨by nlinarith [hi.1, hi.2], by nlinarith [hi.1, hi.2]⟩
  have hq' : |q| ≤ η := abs_le.2 ⟨by nlinarith [hj.1, hj.2], by nlinarith [hj.1, hj.2]⟩
  have ha : |(1 - l) * p| ≤ (1 - l) * ρ := by
    rw [abs_mul, abs_of_nonneg (by linarith [hl.2] : (0 : ℝ) ≤ 1 - l)]
    exact mul_le_mul_of_nonneg_left hp' (by linarith [hl.2])
  have hb : |l * q| ≤ l * η := by
    rw [abs_mul, abs_of_nonneg hl.1]
    exact mul_le_mul_of_nonneg_left hq' hl.1
  refine ⟨(1 - l) * p, l * q, ?_, ha.trans (by nlinarith [hl.1]), hb.trans (by nlinarith [hl.2]),
    fun h => ?_, fun h => ?_⟩
  · simp only [hp, hq]
    module
  · obtain rfl : l = 0 := by nlinarith [hl.1, h ▸ ha]
    exact zero_mul q
  · obtain rfl : l = 1 := by nlinarith [hl.2, h ▸ hb]
    simp

end FloerLinks.SameLink
