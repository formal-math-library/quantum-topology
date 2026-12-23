/-
Shears of the plane along a segment.
-/
import Canon.Lemmas.FurtherNotions.Column.OffCocores
import Canon.Lemmas.FurtherNotions.Column.Slide.Turn

/-!
# Shears of the plane along a segment

The general position of a relative framed link over a segment of the disc of a column is reached by
a shear along the segment, by an amount which grows with the height.  This file has the parts of the
argument which concern the plane alone.

## Main results

* `FurtherNotions.Column.subsingleton_setOf_not_injective_add_smulRight`: all shears but one tilt a band
  off the vertical.
* `FurtherNotions.Column.add_smul_mem_segment_iff`: a small shear along a segment keeps the points over
  it.
* `FurtherNotions.Column.exists_shear_cutoff`: the cut-off of the shear.
-/

open Set Function
open scoped ContDiff Topology NNReal RealInnerProductSpace

noncomputable section

namespace FurtherNotions.Column

/-- **All shears but one tilt a band off the vertical.**  Let `A` be the differential of the
shadow of a band in the plane and `c` the differential of its height, at a point at which the
shadow of the centre line is not parallel to the vector `e ≠ 0` and the band is immersed.  Then
`A + ν c e` is injective for all `ν` but at most one. -/
theorem subsingleton_setOf_not_injective_add_smulRight {e : EuclideanSpace ℝ (Fin 2)}
    (he : e ≠ 0) {A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)} {c : ℝ × ℝ →L[ℝ] ℝ}
    (hA : ∀ x : ℝ, A (1, 0) ≠ x • e) (hker : ∀ q : ℝ × ℝ, q ≠ 0 → A q ≠ 0 ∨ c q ≠ 0) :
    {ν : ℝ | ¬ Injective (A + c.smulRight (ν • e))}.Subsingleton := by
  have hee : ⟪e, e⟫ ≠ 0 := fun h0 => he (inner_self_eq_zero.1 h0)
  have hα : ⟪A (1, 0), turn e⟫ ≠ 0 := fun h0 => by
    obtain ⟨x, hx⟩ := (exists_eq_smul_iff he).2 h0
    exact hA x hx
  -- the vector `q₀` spans the directions whose image under `A` is parallel to `e`
  set q₀ : ℝ × ℝ := (-⟪A (0, 1), turn e⟫, ⟪A (1, 0), turn e⟫) with hq₀
  have hq₀ne : q₀ ≠ 0 := fun h0 => hα (congrArg Prod.snd h0)
  have hdec : ∀ q : ℝ × ℝ, q = q.1 • ((1, 0) : ℝ × ℝ) + q.2 • ((0, 1) : ℝ × ℝ) := fun q => by
    ext <;> simp
  have hAq : ∀ q : ℝ × ℝ,
      ⟪A q, turn e⟫ = q.1 * ⟪A (1, 0), turn e⟫ + q.2 * ⟪A (0, 1), turn e⟫ := fun q => by
    conv_lhs => rw [hdec q]
    rw [map_add, map_smul, map_smul, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hAq₀ : ⟪A q₀, turn e⟫ = 0 := by
    rw [hAq]
    simp only [hq₀]
    ring
  have hbad : ∀ ν : ℝ, ¬ Injective (A + c.smulRight (ν • e)) →
      ⟪A q₀, e⟫ + ν * c q₀ * ⟪e, e⟫ = 0 := by
    intro ν hν
    obtain ⟨q, hq0, hq⟩ : ∃ q : ℝ × ℝ, (A + c.smulRight (ν • e)) q = 0 ∧ q ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hν ((injective_iff_map_eq_zero _).2 hcon)
    have h1 : ⟪A q, turn e⟫ = 0 := by
      have h2 : A q = -((c q * ν) • e) := by
        rw [eq_neg_iff_add_eq_zero]
        simpa [smul_smul] using hq0
      rw [h2, inner_neg_left, real_inner_smul_left, inner_turn, mul_zero, neg_zero]
    rw [hAq] at h1
    have h3 : ⟪A (1, 0), turn e⟫ • q = q.2 • q₀ := by
      ext
      · simp only [Prod.smul_fst, smul_eq_mul, hq₀]
        linarith
      · simp only [Prod.smul_snd, smul_eq_mul, hq₀]
        ring
    have hq2 : q.2 ≠ 0 := fun h0 => by
      rw [h0, zero_smul] at h3
      exact hq ((smul_eq_zero.1 h3).resolve_left hα)
    have h4 : (A + c.smulRight (ν • e)) q₀ = 0 := by
      have h5 : q.2 • (A + c.smulRight (ν • e)) q₀ = 0 := by
        rw [← map_smul, ← h3, map_smul, hq0, smul_zero]
      exact (smul_eq_zero.1 h5).resolve_left hq2
    have h6 := congrArg (fun z => ⟪z, e⟫) h4
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      inner_add_left, real_inner_smul_left, inner_zero_left] at h6
    linarith
  intro ν hν ν' hν'
  have h1 := hbad ν hν
  have h2 := hbad ν' hν'
  by_contra hne
  have h3 : c q₀ = 0 := by
    have h4 : (ν - ν') * c q₀ * ⟪e, e⟫ = 0 := by linarith
    rcases mul_eq_zero.1 h4 with h5 | h5
    · rcases mul_eq_zero.1 h5 with h6 | h6
      · exact absurd (sub_eq_zero.1 h6) hne
      · exact h6
    · exact absurd h5 hee
  have h4 : ⟪A q₀, e⟫ = 0 := by
    rw [h3] at h1
    linarith
  rcases hker q₀ hq₀ne with h5 | h5
  · exact h5 (eq_zero_of_inner_eq_zero he h4 hAq₀)
  · exact h5 h3

/-- The differential of a map of the plane with period `1` in the first variable has the same
values at parameters whose first coordinates differ by an integer. -/
theorem fderiv_add_int_of_periodic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ × ℝ → X} (hper : ∀ s t, f (s + 1, t) = f (s, t)) (k : ℤ) (s t : ℝ) :
    fderiv ℝ f (s + k, t) = fderiv ℝ f (s, t) := by
  have h1 : f = fun p : ℝ × ℝ => f (p + ((k : ℝ), 0)) := by
    funext p
    have h2 : Function.Periodic (fun s : ℝ => f (s, p.2)) 1 := fun s => hper s p.2
    have h3 := (h2.int_mul k) p.1
    have h4 : p + ((k : ℝ), (0 : ℝ)) = (p.1 + k * 1, p.2) := by ext <;> simp
    rw [h4]
    exact h3.symm
  conv_rhs => rw [h1]
  rw [fderiv_comp_add_right]
  simp

/-- **A small shear along a segment keeps the points over it.**  Let the point `z` of the plane
keep the distance `η` from the two ends of the segment from `w` to `w'` if it lies on the line
through them, and let `c` be small against `η`.  Then `z + c (w' - w)` lies on the segment if
and only if `z` does, and it is then neither of its ends. -/
theorem add_smul_mem_segment_iff {w w' z : EuclideanSpace ℝ (Fin 2)} (hne : w ≠ w') {η c : ℝ}
    (hc : |c| * ⟪w' - w, w' - w⟫ < η)
    (hz : ⟪z - w, turn (w' - w)⟫ = 0 →
      η ≤ |⟪z - w, w' - w⟫| ∧ η ≤ |⟪z - w, w' - w⟫ - ⟪w' - w, w' - w⟫|) :
    (z + c • (w' - w) ∈ segment ℝ w w' ↔ z ∈ segment ℝ w w') ∧
      (z ∈ segment ℝ w w' → z + c • (w' - w) ≠ w ∧ z + c • (w' - w) ≠ w') := by
  have h1 : ⟪z + c • (w' - w) - w, turn (w' - w)⟫ = ⟪z - w, turn (w' - w)⟫ := by
    rw [add_sub_right_comm, inner_add_left, real_inner_smul_left, inner_turn, mul_zero, add_zero]
  have h2 : ⟪z + c • (w' - w) - w, w' - w⟫ = ⟪z - w, w' - w⟫ + c * ⟪w' - w, w' - w⟫ := by
    rw [add_sub_right_comm, inner_add_left, real_inner_smul_left]
  have hee : 0 ≤ ⟪w' - w, w' - w⟫ := real_inner_self_nonneg
  have hc' : |c * ⟪w' - w, w' - w⟫| < η := by rwa [abs_mul, abs_of_nonneg hee]
  obtain ⟨hc1, hc2⟩ := abs_lt.1 hc'
  have key : z ∈ segment ℝ w w' →
      η ≤ ⟪z - w, w' - w⟫ ∧ ⟪z - w, w' - w⟫ ≤ ⟪w' - w, w' - w⟫ - η := by
    intro hzs
    obtain ⟨h3, h4, h5⟩ := (mem_segment_iff hne).1 hzs
    obtain ⟨h6, h7⟩ := hz h3
    rw [abs_of_nonneg h4] at h6
    rw [abs_of_nonpos (by linarith)] at h7
    exact ⟨h6, by linarith⟩
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
  · obtain ⟨h3, h4, h5⟩ := (mem_segment_iff hne).1 h
    rw [h1] at h3
    rw [h2] at h4 h5
    obtain ⟨h6, h7⟩ := hz h3
    refine (mem_segment_iff hne).2 ⟨h3, ?_, ?_⟩
    · by_contra hneg
      rw [abs_of_neg (not_le.1 hneg)] at h6
      linarith
    · by_contra hneg
      rw [abs_of_pos (by linarith [not_le.1 hneg])] at h7
      linarith
  · obtain ⟨h3, h4⟩ := key h
    refine (mem_segment_iff hne).2 ⟨?_, ?_, ?_⟩
    · rw [h1]
      exact ((mem_segment_iff hne).1 h).1
    · rw [h2]
      linarith
    · rw [h2]
      linarith
  · obtain ⟨h3, h4⟩ := key h
    have h5 : ⟪z + c • (w' - w) - w, w' - w⟫ = 0 := by rw [h0, sub_self, inner_zero_left]
    rw [h2] at h5
    linarith
  · obtain ⟨h3, h4⟩ := key h
    have h5 : ⟪z + c • (w' - w) - w, w' - w⟫ = ⟪w' - w, w' - w⟫ := by rw [h0]
    rw [h2] at h5
    linarith

/-- **The cut-off of the shear.**  For radii `0 < r₁ < r₂` and a margin `0 < δ ≤ 1/8` there is
a smooth Lipschitz function `β` of a point of the plane and a height which is the height over
the closed disc of radius `r₁` at the heights from `3/4 + δ` to `1`, is bounded by `1` at the
heights in `[0, 1]`, and vanishes up to the height `3/4` and outside the closed disc of radius
`r₂`. -/
theorem exists_shear_cutoff {r₁ r₂ δ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 8) :
    ∃ (β : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (C : ℝ≥0), ContDiff ℝ ∞ β ∧ LipschitzWith C β ∧
      (∀ z t, t ∈ Icc (0 : ℝ) 1 → |β (z, t)| ≤ 1) ∧
      (∀ z t, ‖z‖ ≤ r₁ → 3 / 4 + δ ≤ t → t ≤ 1 → β (z, t) = t) ∧
      (∀ z t, t ≤ 3 / 4 → β (z, t) = 0) ∧
      ∀ z t, z ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₂ → β (z, t) = 0 := by
  obtain ⟨β₀, -, hsm, -, h0, h1, hone, hlow, hK, hcs⟩ := exists_cutoff hr₁ hr hδ hδ'
  have hβsm : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.2 * β₀ p :=
    contDiff_snd.mul hsm
  obtain ⟨C, hC⟩ := hβsm.lipschitzWith_of_hasCompactSupport hcs.mul_left (by simp)
  refine ⟨fun p => p.2 * β₀ p, C, hβsm, hC, fun z t ht => ?_, fun z t hz ht ht' => ?_,
    fun z t ht => ?_, fun z t hz => ?_⟩
  · rw [abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (h0 _)]
    exact mul_le_one₀ ht.2 (h0 _) (h1 _)
  · simp [hone z t hz ht ht']
  · simp [hlow z t (by linarith)]
  · simp [hK z t hz]

end FurtherNotions.Column
