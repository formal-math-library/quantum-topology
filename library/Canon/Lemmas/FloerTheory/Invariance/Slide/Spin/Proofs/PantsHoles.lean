/-
Lemmas only: where the thin circles lie among the holes of the enlarged pants.
-/
import Canon.Lemmas.FloerTheory.Invariance.Slide.Index.ThinPlane
import Canon.Lemmas.FloerTheory.Invariance.Slide.Spin.Proofs.ProfileTurns
import Canon.Lemmas.FloerAnalysis.SpinClass.SlideTurns

/-!
# Distances from the centres on the pants

The enlarged pants are a closed disc less two discs about the centres of the kept and the old
circle.  Near one of these circles one is on them and far from the other, and so is the thin slid
circle.  A point is inside the thin slid circle when its preimage under the scaling of the heights
is inside the round circle on the same diameter.

## Main results

* `FloerTheory.Slide.mem_enlarge_of_dist`, `pants_dist`: the pants by distances.
* `FloerTheory.Slide.thinForm_eq_zero_dist`: the thin slid circle on the pants.
* `FloerTheory.Slide.dist_preimage_iff`: inside and on it.
-/

open Set Metric Function FloerAnalysis FloerAnalysis.HS FarFloer.Signs
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.Slide

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {K : Set S} (B : SlideFrame S d K)

omit [CompactSpace S] in
/-- The enlarged pants by distances from the centres. -/
theorem mem_enlarge_of_dist {z : ℂ}
    (h₁ : dist z (((B.shape.outLeft + B.shape.outRight) / 2 : ℝ) : ℂ) ≤
      (B.shape.outRight - B.shape.outLeft) / 2 + 8 * B.δ)
    (h₂ : (B.shape.keptRight - B.shape.keptLeft) / 2 - 8 * B.δ ≤
      dist z (((B.shape.keptLeft + B.shape.keptRight) / 2 : ℝ) : ℂ))
    (h₃ : (B.shape.oldRight - B.shape.oldLeft) / 2 - 8 * B.δ ≤
      dist z (((B.shape.oldLeft + B.shape.oldRight) / 2 : ℝ) : ℂ)) :
    z ∈ (B.shape.enlarge B.small).pants := by
  obtain ⟨-, h4, h5, h6, h7, h8⟩ := B.small
  simp only [dist_eq_norm] at h₁ h₂ h₃
  simp only [PantsShape.pants, PantsShape.enlarge, roundPants, mem_ofPred_eq, roundForm_eq_norm]
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_nonpos, show (B.shape.outLeft - 8 * B.δ + (B.shape.outRight + 8 * B.δ)) / 2 =
      (B.shape.outLeft + B.shape.outRight) / 2 by ring]
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  · rw [sub_nonneg, show (B.shape.oldLeft + 8 * B.δ + (B.shape.oldRight - 8 * B.δ)) / 2 =
      (B.shape.oldLeft + B.shape.oldRight) / 2 by ring]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  · rw [sub_nonneg, show (B.shape.keptLeft + 8 * B.δ + (B.shape.keptRight - 8 * B.δ)) / 2 =
      (B.shape.keptLeft + B.shape.keptRight) / 2 by ring]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- Near the kept or the old circle one is in the outer circle and far from the other. -/
theorem pants_dist (z : ℂ) :
    (dist z (((B.shape.keptLeft + B.shape.keptRight) / 2 : ℝ) : ℂ) ≤
        (B.shape.keptRight - B.shape.keptLeft) / 2 + 5 * B.δ →
      dist z (((B.shape.outLeft + B.shape.outRight) / 2 : ℝ) : ℂ) <
        (B.shape.outRight - B.shape.outLeft) / 2 + 8 * B.δ ∧
      (B.shape.oldRight - B.shape.oldLeft) / 2 + 5 * B.δ <
        dist z (((B.shape.oldLeft + B.shape.oldRight) / 2 : ℝ) : ℂ)) ∧
    (dist z (((B.shape.oldLeft + B.shape.oldRight) / 2 : ℝ) : ℂ) ≤
        (B.shape.oldRight - B.shape.oldLeft) / 2 + 5 * B.δ →
      dist z (((B.shape.outLeft + B.shape.outRight) / 2 : ℝ) : ℂ) <
        (B.shape.outRight - B.shape.outLeft) / 2 + 8 * B.δ ∧
      (B.shape.keptRight - B.shape.keptLeft) / 2 + 5 * B.δ <
        dist z (((B.shape.keptLeft + B.shape.keptRight) / 2 : ℝ) : ℂ)) := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  set ck := (B.shape.keptLeft + B.shape.keptRight) / 2 with hck
  set co := (B.shape.oldLeft + B.shape.oldRight) / 2 with hco
  set c₀ := (B.shape.outLeft + B.shape.outRight) / 2 with hc₀
  have e₁ := dist_triangle z (ck : ℂ) (c₀ : ℂ)
  have e₂ := dist_triangle z (co : ℂ) (c₀ : ℂ)
  have e₃ := dist_triangle_left (ck : ℂ) (co : ℂ) z
  rw [dist_ofReal_ofReal] at e₁ e₂ e₃
  have e₄ : |ck - co| = ck - co := abs_of_nonneg (by linarith)
  have e₅ : |ck - c₀| < (B.shape.outRight - B.shape.outLeft) / 2 + 8 * B.δ -
      ((B.shape.keptRight - B.shape.keptLeft) / 2 + 5 * B.δ) := abs_lt.2 ⟨by linarith, by linarith⟩
  have e₆ : |co - c₀| < (B.shape.outRight - B.shape.outLeft) / 2 + 8 * B.δ -
      ((B.shape.oldRight - B.shape.oldLeft) / 2 + 5 * B.δ) := abs_lt.2 ⟨by linarith, by linarith⟩
  rw [e₄] at e₃
  exact ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩

variable {B} {ν η : ℝ} (P : IsThinParam B ν η)
include P

/-- The thin slid circle is inside the outer circle and off the shrunk holes. -/
theorem thinForm_eq_zero_dist {z : ℂ} (h : thinForm B ν η z = 0) :
    dist z (((B.shape.outLeft + B.shape.outRight) / 2 : ℝ) : ℂ) <
        (B.shape.outRight - B.shape.outLeft) / 2 + 8 * B.δ ∧
      (B.shape.keptRight - B.shape.keptLeft) / 2 - 8 * B.δ <
        dist z (((B.shape.keptLeft + B.shape.keptRight) / 2 : ℝ) : ℂ) ∧
      (B.shape.oldRight - B.shape.oldLeft) / 2 - 8 * B.δ <
        dist z (((B.shape.oldLeft + B.shape.oldRight) / 2 : ℝ) : ℂ) := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have := P.η_le; have := P.η_pos
  refine ⟨?_, lt_of_not_ge fun hle => ?_, lt_of_not_ge fun hle => ?_⟩
  · have hf := roundForm_le_of_thinForm P h.le
    rw [roundForm_eq_norm, sub_nonpos, ← dist_eq_norm] at hf
    have h1 := (sq_le_sq₀ dist_nonneg (by linarith)).1 hf
    have h2 := dist_triangle z (((B.shape.oldLeft + η + (B.shape.keptRight + η)) / 2 : ℝ) : ℂ)
      (((B.shape.outLeft + B.shape.outRight) / 2 : ℝ) : ℂ)
    rw [dist_ofReal_ofReal] at h2
    have h3 : |(B.shape.oldLeft + η + (B.shape.keptRight + η)) / 2 -
        (B.shape.outLeft + B.shape.outRight) / 2| <
          (B.shape.outRight - B.shape.outLeft) / 2 + 8 * B.δ -
            (B.shape.keptRight + η - (B.shape.oldLeft + η)) / 2 :=
      abs_lt.2 ⟨by linarith, by linarith⟩
    linarith
  · have hf : roundForm (B.shape.keptLeft + 8 * B.δ) (B.shape.keptRight - 8 * B.δ) z ≤ 0 := by
      rw [roundForm_eq_norm, ← dist_eq_norm, sub_nonpos,
        show (B.shape.keptLeft + 8 * B.δ + (B.shape.keptRight - 8 * B.δ)) / 2 =
          (B.shape.keptLeft + B.shape.keptRight) / 2 by ring]
      exact pow_le_pow_left₀ dist_nonneg (by linarith) 2
    rw [roundForm_eq] at hf
    have hI := mem_Icc_of_form_nonpos (by linarith) hf
    have := P.lt_slid_of_kept (p := B.shape.keptLeft + 8 * B.δ) (q := B.shape.keptRight - 8 * B.δ)
      (by linarith) (by linarith) (by linarith) hI
    rw [thinForm] at h
    linarith
  · have hf : roundForm (B.shape.oldLeft + 8 * B.δ) (B.shape.oldRight - 8 * B.δ) z ≤ 0 := by
      rw [roundForm_eq_norm, ← dist_eq_norm, sub_nonpos,
        show (B.shape.oldLeft + 8 * B.δ + (B.shape.oldRight - 8 * B.δ)) / 2 =
          (B.shape.oldLeft + B.shape.oldRight) / 2 by ring]
      exact pow_le_pow_left₀ dist_nonneg (by linarith) 2
    rw [roundForm_eq] at hf
    have := P.lt_slid_of_old (mem_Icc_of_form_nonpos (by linarith) hf)
    rw [thinForm] at h
    linarith

/-- A point is inside the thin slid circle when its preimage is inside the round one, and on it
when the preimage is on that. -/
theorem dist_preimage_iff (z : ℂ) :
    (dist (profileMap (fun x => (slidProfile B ν η x)⁻¹) z)
        (((B.shape.oldLeft + η + (B.shape.keptRight + η)) / 2 : ℝ) : ℂ) <
      (B.shape.keptRight + η - (B.shape.oldLeft + η)) / 2 ↔ thinForm B ν η z < 0) ∧
    (dist (profileMap (fun x => (slidProfile B ν η x)⁻¹) z)
        (((B.shape.oldLeft + η + (B.shape.keptRight + η)) / 2 : ℝ) : ℂ) =
      (B.shape.keptRight + η - (B.shape.oldLeft + η)) / 2 ↔ thinForm B ν η z = 0) := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have hk := P.slidProfile_pos
  have e : thinForm B ν η z = slidProfile B ν η z.re *
      roundForm (B.shape.oldLeft + η) (B.shape.keptRight + η)
        (profileMap (fun x => (slidProfile B ν η x)⁻¹) z) := by
    rw [mul_roundForm_profileMap_inv hk, thinForm]
  have hneg : ∀ X, slidProfile B ν η z.re * X < 0 ↔ X < 0 := fun X =>
    ⟨fun h => neg_of_mul_neg_right h (hk _).le, fun h => mul_neg_of_pos_of_neg (hk _) h⟩
  rw [e, roundForm_eq_norm, ← dist_eq_norm, hneg, mul_eq_zero, or_iff_right (hk _).ne', sub_neg,
    sub_eq_zero]
  exact ⟨(sq_lt_sq₀ dist_nonneg (by linarith)).symm, (sq_eq_sq₀ dist_nonneg (by linarith)).symm⟩

end FloerTheory.Slide

end
