/-
The turning meridian seen from its centre.
-/
import Canon.Lemmas.FoamCategories.SweepMeridian

/-!
# The rays through the turning meridian

Seen from the centre, the outer arc of the turning meridian has no double point, and during one turn
every direction off the axis is met exactly once.
-/

open Real Set Metric

noncomputable section

namespace FoamCat.SweepAround.Witnesses

/-- The rays from the centre through the points of the outer arc are distinct. -/
theorem injOn_ray (φ : ℝ) :
    InjOn (fun θ => (2 / dist (point φ θ) 0) • point φ θ) (Icc 0 π) := by
  intro θ hθ θ' hθ' h
  have hd := dist_point_pos φ θ hθ
  have hd' := dist_point_pos φ θ' hθ'
  have hc : 0 < dist (point φ θ) 0 / dist (point φ θ') 0 := div_pos (by linarith) (by linarith)
  have h' : point φ θ = (dist (point φ θ) 0 / dist (point φ θ') 0) • point φ θ' := by
    have := congrArg (fun v => (dist (point φ θ) 0 / 2) • v) h
    simp only [smul_smul] at this
    rw [show dist (point φ θ) 0 / 2 * (2 / dist (point φ θ) 0) = 1 by field_simp, one_smul] at this
    convert this using 2
    field_simp
  obtain ⟨hw, hh, -⟩ := coords_of_ray hc h'
  exact eq_of_ray hθ hθ' hc hw hh

/-- During the motion every point of the sphere of radius `2` off the axis is met exactly once by a
ray through the outer arc. -/
theorem existsUnique_ray {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 2) (hn : u ≠ point 0 0) (hs : u ≠ point 0 π) :
    ∃! p : ℝ × ℝ, p.1 ∈ Ico (1 / 4 : ℝ) (3 / 4) ∧ p.2 ∈ Ioo 0 π ∧
      (2 / dist (point (angle p.1) p.2) 0) • point (angle p.1) p.2 = u := by
  have hpi := pi_pos
  have hu2 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 4 := by
    rw [mem_sphere_iff_norm, sub_zero] at hu
    have := EuclideanSpace.norm_sq_eq u
    rw [hu, Fin.sum_univ_three] at this
    simp at this
    linarith
  have hr : 0 < u 0 ^ 2 + u 1 ^ 2 := by
    by_contra h
    have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have h2 : (u 2 - 2) * (u 2 + 2) = 0 := by nlinarith
    rcases mul_eq_zero.1 h2 with h2 | h2
    · refine hn (PiLp.ext fun i => ?_)
      fin_cases i <;> simp [point, width, height, h0, h1]
      linarith
    · refine hs (PiLp.ext fun i => ?_)
      fin_cases i <;> simp [point, width, height, h0, h1]
      linarith
  set ρ := Real.sqrt (u 0 ^ 2 + u 1 ^ 2) with hρdef
  have hρ : 0 < ρ := Real.sqrt_pos.2 hr
  have hρ2 : ρ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := Real.sq_sqrt hr.le
  obtain ⟨α, hα, hαc, hαs⟩ := exists_angle (x := u 0 / ρ) (y := u 1 / ρ)
    (by field_simp; linarith)
  obtain ⟨t, ⟨ht, hta⟩, hun⟩ := existsUnique_angle hα
  obtain ⟨θ, hθ, hroot⟩ := intermediate_value_Icc hpi.le
    (show ContinuousOn (fun x => u 2 * width x - ρ * height x) (Icc 0 π) from
      ((continuous_const.mul contDiff_width.continuous).sub
        (continuous_const.mul contDiff_height.continuous)).continuousOn)
    (show (0 : ℝ) ∈ Icc _ _ by simp [width, height]; linarith)
  simp only at hroot
  have hθ' : θ ∈ Ioo 0 π := by
    refine ⟨lt_of_le_of_ne hθ.1 ?_, lt_of_le_of_ne hθ.2 ?_⟩ <;> rintro rfl <;>
      simp [width, height] at hroot <;> linarith
  have hw := width_pos (sin_pos_of_mem_Ioo hθ')
  have hlam : point (angle t) θ = (width θ / ρ) • u := by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [point, hta, hαc, hαs]
    · ring
    · ring
    · field_simp
      linarith
  refine ⟨(t, θ), ⟨ht, hθ', ?_⟩, ?_⟩
  · have hnu : ‖u‖ = 2 := by rw [← sub_zero u]; exact mem_sphere_iff_norm.1 hu
    simp only
    rw [hlam, dist_zero_right, norm_smul, hnu, Real.norm_eq_abs, abs_of_pos (div_pos hw hρ),
      smul_smul]
    convert one_smul ℝ u using 2
    field_simp
  · rintro ⟨t', θ'⟩ ⟨ht', hθ'', hu'⟩
    simp only at ht' hθ'' hu'
    have hd := dist_point_pos (angle t') θ' ⟨hθ''.1.le, hθ''.2.le⟩
    set κ := 2 / dist (point (angle t') θ') 0 with hκdef
    have hκ : 0 < κ := div_pos two_pos (by linarith)
    have hray : point (angle t') θ' = (ρ / (κ * width θ)) • point (angle t) θ := by
      rw [hlam, smul_smul, show ρ / (κ * width θ) * (width θ / ρ) = κ⁻¹ by field_simp, ← hu',
        smul_smul, inv_mul_cancel₀ hκ.ne', one_smul]
    obtain ⟨h1, h2, h3⟩ := coords_of_ray (by positivity) hray
    obtain ⟨hc, hsn⟩ := h3 hw
    have ha : angle t' ∈ Ico 0 (2 * π) := by
      refine ⟨mul_nonneg (by positivity) (Real.smoothTransition.nonneg _), ?_⟩
      have := smoothTransition_strictMonoOn
        (show 2 * t' - 1 / 2 ∈ Icc (0 : ℝ) 1 from ⟨by linarith [ht'.1], by linarith [ht'.2]⟩)
        (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩) (by linarith [ht'.2])
      rw [Real.smoothTransition.one_of_one_le le_rfl] at this
      rw [angle]
      exact mul_lt_of_lt_one_right (by positivity) this
    have htt : t' = t := hun t' ⟨ht', eq_of_cos_sin ha hα (by rw [hc, hta]) (by rw [hsn, hta])⟩
    have hθθ := eq_of_ray ⟨hθ''.1.le, hθ''.2.le⟩ ⟨hθ'.1.le, hθ'.2.le⟩ (by positivity) h1 h2
    exact Prod.ext htt hθθ

end FoamCat.SweepAround.Witnesses

end
