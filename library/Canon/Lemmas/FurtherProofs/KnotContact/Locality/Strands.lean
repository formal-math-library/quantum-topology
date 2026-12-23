/-
Parts of thin knots over intervals of angles.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Chords

/-!
# Parts of thin knots

The discs over a thin knot have their boundaries over short intervals of angles, or over half of the
circle.

## Main definition

* `KnotContact.Thin.strandsOver r z ε I`: the points of the strands over the angles in `I`.

## Main result

* `KnotContact.Thin.mem_strandsOver_of_dist_lt`: near points lie over near angles.
-/

open Set Braid Braid.ClosedBraid

noncomputable section

namespace KnotContact.Thin

variable {n : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} {ε : ℝ} {I J : Set ℝ}

/-- The points of the strands, shrunk by `ε`, over the angles in `I`. -/
def strandsOver (r z : Fin n → ℝ → ℝ) (ε : ℝ) (I : Set ℝ) : Set Space :=
  ⋃ i, point r z ε i '' I

theorem mem_strandsOver {q : Space} :
    q ∈ strandsOver r z ε I ↔ ∃ i, ∃ θ ∈ I, point r z ε i θ = q := by
  simp [strandsOver]

theorem strandsOver_mono (h : I ⊆ J) : strandsOver r z ε I ⊆ strandsOver r z ε J :=
  iUnion_mono fun _ => image_mono h

/-- Over a compact set of angles the part is closed. -/
theorem isClosed_strandsOver (h : IsConfLoop ρ r z) (hI : IsCompact I) :
    IsClosed (strandsOver r z ε I) :=
  isClosed_iUnion_of_finite fun i => (hI.image (continuous_iff_continuousAt.2 fun θ =>
    (hasDerivAt_point h ε i θ).continuousAt)).isClosed

/-- Full turns do not change the part. -/
theorem strandsOver_add (h : IsConfLoop ρ r z) (k : ℤ) :
    strandsOver r z ε ((· + k * (2 * Real.pi)) '' I) = strandsOver r z ε I := by
  ext q
  simp only [mem_strandsOver, exists_mem_image, point_add h]
  exact ⟨fun ⟨i, hi⟩ => ⟨_, hi⟩, fun ⟨i, hi⟩ => ⟨(ρ ^ k).symm i, by simpa using hi⟩⟩

/-- **Near points of the strands lie over near angles.** -/
theorem mem_strandsOver_of_dist_lt (h : IsConfLoop ρ r z) (hε : 0 ≤ ε) {η : ℝ} {q q' : Space}
    (hq : q ∈ strandsOver r z ε I) (hq' : q' ∈ strandsOver r z ε univ) (hqq' : dist q q' < η / 2) :
    q' ∈ strandsOver r z ε (Metric.thickening η I) := by
  obtain ⟨i, θ, hθ, rfl⟩ := mem_strandsOver.1 hq
  obtain ⟨j, θ', -, rfl⟩ := mem_strandsOver.1 hq'
  set k := round ((θ - θ') / (2 * Real.pi))
  set α := θ - (θ' + k * (2 * Real.pi))
  have hα : |α| ≤ Real.pi := by
    have h1 := abs_sub_round ((θ - θ') / (2 * Real.pi))
    have h2 : α = ((θ - θ') / (2 * Real.pi) - k) * (2 * Real.pi) := by
      field_simp
      ring
    rw [h2, abs_mul, abs_of_pos Real.two_pi_pos]
    nlinarith [Real.pi_pos]
  have h2 : point r z ε j θ' = point r z ε ((ρ ^ (-k)) j) (θ' + k * (2 * Real.pi)) := by
    rw [point_add h, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
      Equiv.Perm.one_apply]
  have h1 : |2 * Real.sin (α / 2)| ≤ dist (point r z ε i θ) (point r z ε j θ') := by
    have h3 := mul_nonneg hε (h.pos i θ).le
    have h4 := mul_nonneg hε (h.pos ((ρ ^ (-k)) j) (θ' + k * (2 * Real.pi))).le
    have h5 := Real.cos_sub θ (θ' + k * (2 * Real.pi))
    have h6 : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
      have h7 := Real.cos_two_mul (α / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at h7
      linarith [Real.sin_sq_add_cos_sq (α / 2)]
    rw [h2, EuclideanSpace.dist_eq, Fin.sum_univ_three]
    refine Real.abs_le_sqrt ?_
    simp only [Real.dist_eq, sq_abs, point, cyl]
    set φ := θ' + k * (2 * Real.pi)
    set a := ε * r i θ
    set b := ε * r ((ρ ^ (-k)) j) φ
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h7 := Real.sin_sq_add_cos_sq θ
    have h8 := Real.sin_sq_add_cos_sq φ
    have h9 : ((1 + a) * Real.cos θ - (1 + b) * Real.cos φ) ^ 2 +
        ((1 + a) * Real.sin θ - (1 + b) * Real.sin φ) ^ 2 =
          (a - b) ^ 2 + 4 * (1 + a) * (1 + b) * Real.sin (α / 2) ^ 2 := by
      linear_combination (1 + a) ^ 2 * h7 + (1 + b) ^ 2 * h8 + 2 * (1 + a) * (1 + b) * h5 -
        2 * (1 + a) * (1 + b) * h6
    nlinarith [sq_nonneg (a - b), sq_nonneg (Real.sin (α / 2)), mul_nonneg h3 h4,
      sq_nonneg (ε * z i θ - ε * z ((ρ ^ (-k)) j) φ)]
  refine mem_strandsOver.2 ⟨(ρ ^ (-k)) j, θ' + k * (2 * Real.pi),
    Metric.mem_thickening_iff.2 ⟨θ, hθ, ?_⟩, h2.symm⟩
  have h3 := Real.mul_abs_le_abs_sin (x := α / 2) (by
    rw [abs_div, abs_two]
    linarith)
  rw [abs_mul, abs_two] at h1
  rw [abs_div, abs_two, div_mul_div_comm, div_le_iff₀ (by positivity)] at h3
  rw [dist_comm, Real.dist_eq]
  change |α| < η
  nlinarith [Real.pi_le_four, abs_nonneg (Real.sin (α / 2))]

end KnotContact.Thin

end
