/-
Segments along which the distance from a point increases.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Twist
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Segments in polar coordinates

A segment that leaves a point `P` not towards `c` meets every circle about `c` between its ends
once.  Its angle is a continuous function of the radius, between those of the two ends.

## Main definitions and results

* `FloerLinks.MovePlacement.radialAngle`: the angle as a function of the radius.
* `FloerLinks.MovePlacement.mem_segment_iff_radialAngle`: the segment is its graph.
* `FloerLinks.MovePlacement.radialAngle_mem_uIcc`: it lies between the angles of the ends.
-/

noncomputable section

open Real Set FoamCat

namespace FloerLinks.MovePlacement

/-- The scalar product of two vectors of the plane. -/
def dot2 (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- The parameter at which the segment from `P` to `Q` is at distance `σ` from `c`, moved into
`[0, 1]`. -/
def radialParam (c P Q : ℝ × ℝ) (σ : ℝ) : ℝ :=
  min 1 ((-dot2 (P - c) (Q - P) + √(dot2 (P - c) (Q - P) ^ 2 +
    dot2 (Q - P) (Q - P) * ((max σ ‖planeVector c P‖) ^ 2 - dot2 (P - c) (P - c)))) /
      dot2 (Q - P) (Q - P))

/-- The tangent of the angle from `P` to the point at `τ` on the segment from `P` to `Q`. -/
def radialSlope (c P Q : ℝ × ℝ) (τ : ℝ) : ℝ :=
  τ * GlFoam.det2 (P - c) (Q - P) / (dot2 (P - c) (P - c) + τ * dot2 (P - c) (Q - P))

/-- The angle of the point of the segment from `P` to `Q` at distance `σ` from `c`, where `φ` is
that of `P`. -/
def radialAngle (c P Q : ℝ × ℝ) (φ σ : ℝ) : ℝ :=
  φ + arctan (radialSlope c P Q (radialParam c P Q σ))

variable {c P Q : ℝ × ℝ}

theorem dot2_self (x : ℝ × ℝ) : dot2 (x - c) (x - c) = ‖planeVector c x‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [dot2, planeVector]

theorem dot2_lineMap (τ : ℝ) :
    ‖planeVector c (AffineMap.lineMap P Q τ)‖ ^ 2 = dot2 (P - c) (P - c) +
      2 * τ * dot2 (P - c) (Q - P) + τ ^ 2 * dot2 (Q - P) (Q - P) := by
  rw [← dot2_self]
  simp [dot2, AffineMap.lineMap_apply_module]
  ring

theorem dot2_pos (h : P ≠ Q) : 0 < dot2 (Q - P) (Q - P) := by
  rcases not_and_or.1 (fun e => h (Prod.ext e.1 e.2)) with h' | h'
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.2 (sub_ne_zero.2 (Ne.symm h')))
      (mul_self_nonneg _)
  · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _)
      (mul_self_pos.2 (sub_ne_zero.2 (Ne.symm h')))

section

variable (hd : 0 ≤ dot2 (P - c) (Q - P)) (hne : P ≠ Q)
include hd hne

omit hd in
theorem radialParam_mem (σ : ℝ) : radialParam c P Q σ ∈ Icc (0 : ℝ) 1 := by
  refine ⟨le_min zero_le_one (div_nonneg ?_ (dot2_pos hne).le), min_le_left _ _⟩
  have h₁ : dot2 (P - c) (P - c) ≤ max σ ‖planeVector c P‖ ^ 2 := by
    rw [dot2_self]
    exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
  have : dot2 (P - c) (Q - P) ≤ √(dot2 (P - c) (Q - P) ^ 2 + dot2 (Q - P) (Q - P) *
      (max σ ‖planeVector c P‖ ^ 2 - dot2 (P - c) (P - c))) :=
    le_sqrt_of_sq_le (le_add_of_nonneg_right (mul_nonneg (dot2_pos hne).le (sub_nonneg.2 h₁)))
  linarith

theorem norm_lineMap_strictMono :
    StrictMonoOn (fun τ : ℝ => ‖planeVector c (AffineMap.lineMap P Q τ)‖) (Icc 0 1) := by
  intro s hs t _ hst
  refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [dot2_lineMap, dot2_lineMap]
  have := mul_le_mul_of_nonneg_right hst.le hd
  have := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hst hs.1 two_ne_zero) (dot2_pos hne)
  linarith

theorem radialParam_norm {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    radialParam c P Q ‖planeVector c (AffineMap.lineMap P Q τ)‖ = τ := by
  have hle : ‖planeVector c P‖ ≤ ‖planeVector c (AffineMap.lineMap P Q τ)‖ := by
    have := (norm_lineMap_strictMono hd hne).monotoneOn ⟨le_rfl, zero_le_one⟩ hτ hτ.1
    simpa using this
  have hA := dot2_pos hne
  have hsq : dot2 (P - c) (Q - P) ^ 2 + dot2 (Q - P) (Q - P) *
      (‖planeVector c (AffineMap.lineMap P Q τ)‖ ^ 2 - dot2 (P - c) (P - c)) =
      (dot2 (P - c) (Q - P) + τ * dot2 (Q - P) (Q - P)) ^ 2 := by
    rw [dot2_lineMap]; ring
  rw [radialParam, max_eq_left hle, hsq,
    sqrt_sq (add_nonneg hd (mul_nonneg hτ.1 hA.le)), neg_add_cancel_left,
    mul_div_cancel_right₀ _ hA.ne', min_eq_right hτ.2]

theorem radialParam_of_le {σ : ℝ} (hσ : σ ≤ ‖planeVector c P‖) : radialParam c P Q σ = 0 := by
  have h := radialParam_norm hd hne (τ := 0) ⟨le_rfl, zero_le_one⟩
  rw [AffineMap.lineMap_apply_zero] at h
  rwa [radialParam, max_eq_right hσ, ← max_self ‖planeVector c P‖, ← radialParam]

theorem radialParam_of_ge {σ : ℝ} (hσ : ‖planeVector c Q‖ ≤ σ) : radialParam c P Q σ = 1 := by
  refine le_antisymm (radialParam_mem hne σ).2 ?_
  have h := radialParam_norm hd hne (τ := 1) ⟨zero_le_one, le_rfl⟩
  rw [AffineMap.lineMap_apply_one] at h
  rw [← h]
  have hA := dot2_pos hne
  unfold radialParam
  gcongr

omit hne in
theorem slope_denom_pos {R φ τ : ℝ} (hR : 0 < R) (hP : P = polarPoint c R φ)
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    0 < dot2 (P - c) (P - c) + τ * dot2 (P - c) (Q - P) := by
  refine add_pos_of_pos_of_nonneg ?_ (mul_nonneg hτ.1 hd)
  rw [dot2_self, hP, norm_planeVector_polarPoint c hR.le]
  positivity

omit hne in
theorem lineMap_eq_polarPoint {R φ τ : ℝ} (hR : 0 < R) (hP : P = polarPoint c R φ)
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap P Q τ = polarPoint c ‖planeVector c (AffineMap.lineMap P Q τ)‖
      (φ + arctan (radialSlope c P Q τ)) := by
  set x := AffineMap.lineMap P Q τ with hx
  have hD := slope_denom_pos hd hR hP hτ
  set D := dot2 (P - c) (P - c) + τ * dot2 (P - c) (Q - P) with hDdef
  set E := τ * GlFoam.det2 (P - c) (Q - P) with hEdef
  set s := √(1 + (E / D) ^ 2) with hs
  have hs0 : 0 < s := sqrt_pos.2 (by positivity)
  have hsD : D * s = ‖planeVector c x‖ * R := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, hs, sq_sqrt (by positivity), mul_pow, hx, dot2_lineMap, mul_add, mul_one,
      div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hD.ne'), hDdef, hEdef]
    have hR2 : R ^ 2 = dot2 (P - c) (P - c) := by
      rw [dot2_self, hP, norm_planeVector_polarPoint c hR.le]
    rw [hR2]
    simp only [dot2, GlFoam.det2]
    ring
  have hc : (P - c).1 = R * cos φ := by simp [hP, polarPoint]
  have hsn : (P - c).2 = R * sin φ := by simp [hP, polarPoint]
  have hcs := sin_sq_add_cos_sq φ
  have hslope : radialSlope c P Q τ = E / D := rfl
  have e₁ : cos φ * D - sin φ * E = R * (x.1 - c.1) := by
    simp only [hDdef, hEdef, hx, AffineMap.lineMap_apply_module, dot2, GlFoam.det2, Prod.fst_add,
      Prod.smul_fst, smul_eq_mul, hc, hsn, Prod.fst_sub]
    have : P.1 - c.1 = R * cos φ := by simpa using hc
    linear_combination (R ^ 2 * cos φ + τ * R * (Q.1 - P.1)) * hcs - R * this
  have e₂ : sin φ * D + cos φ * E = R * (x.2 - c.2) := by
    simp only [hDdef, hEdef, hx, AffineMap.lineMap_apply_module, dot2, GlFoam.det2, Prod.snd_add,
      Prod.smul_snd, smul_eq_mul, hc, hsn, Prod.snd_sub]
    have : P.2 - c.2 = R * sin φ := by simpa using hsn
    linear_combination (R ^ 2 * sin φ + τ * R * (Q.2 - P.2)) * hcs - R * this
  rw [hslope, polarPoint, cos_add, sin_add, cos_arctan, sin_arctan, ← hs]
  refine Prod.ext ?_ ?_
  · show x.1 = c.1 + ‖planeVector c x‖ * (cos φ * (1 / s) - sin φ * (E / D / s))
    rw [show ‖planeVector c x‖ = D * s / R by field_simp; linear_combination -hsD]
    field_simp
    linear_combination -e₁
  · show x.2 = c.2 + ‖planeVector c x‖ * (sin φ * (1 / s) + cos φ * (E / D / s))
    rw [show ‖planeVector c x‖ = D * s / R by field_simp; linear_combination -hsD]
    field_simp
    linear_combination -e₂

theorem mem_segment_iff_radialAngle {R φ : ℝ} (hR : 0 < R) (hP : P = polarPoint c R φ)
    (x : ℝ × ℝ) :
    x ∈ segment ℝ P Q ↔ ∃ σ ∈ Icc ‖planeVector c P‖ ‖planeVector c Q‖,
      x = polarPoint c σ (radialAngle c P Q φ σ) := by
  rw [segment_eq_image_lineMap]
  have hmono := norm_lineMap_strictMono hd hne
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨‖planeVector c (AffineMap.lineMap P Q τ)‖, ⟨?_, ?_⟩,
      (lineMap_eq_polarPoint hd hR hP hτ).trans ?_⟩
    · simpa using hmono.monotoneOn ⟨le_rfl, zero_le_one⟩ hτ hτ.1
    · simpa using hmono.monotoneOn hτ ⟨zero_le_one, le_rfl⟩ hτ.2
    · rw [radialAngle, radialParam_norm hd hne hτ]
  · rintro ⟨σ, hσ, rfl⟩
    have hc : ContinuousOn (fun τ : ℝ => ‖planeVector c (AffineMap.lineMap P Q τ)‖) (Icc 0 1) :=
      ((continuous_planeVector c).norm.comp (f := fun τ : ℝ => AffineMap.lineMap P Q τ) (by
        simp only [AffineMap.lineMap_apply_module]; fun_prop)).continuousOn
    obtain ⟨τ, hτ, rfl⟩ := intermediate_value_Icc zero_le_one hc (by simpa using hσ)
    refine ⟨τ, hτ, (lineMap_eq_polarPoint hd hR hP hτ).trans ?_⟩
    rw [radialAngle, radialParam_norm hd hne hτ]

theorem radialAngle_of_le {φ σ : ℝ} (hσ : σ ≤ ‖planeVector c P‖) :
    radialAngle c P Q φ σ = φ := by
  rw [radialAngle, radialParam_of_le hd hne hσ]
  simp [radialSlope]

theorem radialAngle_mem_uIcc {R φ : ℝ} (hR : 0 < R) (hP : P = polarPoint c R φ) (σ : ℝ) :
    radialAngle c P Q φ σ ∈ uIcc φ (radialAngle c P Q φ ‖planeVector c Q‖) := by
  have hτ := radialParam_mem (c := c) hne σ
  have h1 := radialParam_of_ge hd hne (le_refl ‖planeVector c Q‖)
  set τ := radialParam c P Q σ with hτdef
  have hD := slope_denom_pos hd hR hP hτ
  have hD1 := slope_denom_pos hd hR hP (τ := 1) ⟨zero_le_one, le_rfl⟩
  rw [one_mul] at hD1
  have key : radialSlope c P Q τ ∈ uIcc 0 (radialSlope c P Q 1) := by
    have hA : 0 ≤ dot2 (P - c) (P - c) := by rw [dot2_self]; positivity
    have hfrac : τ / (dot2 (P - c) (P - c) + τ * dot2 (P - c) (Q - P)) ≤
        1 / (dot2 (P - c) (P - c) + dot2 (P - c) (Q - P)) := by
      rw [div_le_div_iff₀ hD hD1]
      have := mul_le_mul_of_nonneg_right hτ.2 hA
      linarith
    have h0 : 0 ≤ τ / (dot2 (P - c) (P - c) + τ * dot2 (P - c) (Q - P)) :=
      div_nonneg hτ.1 hD.le
    simp only [radialSlope, one_mul]
    rw [mul_div_right_comm, ← one_div_mul_eq_div _ (GlFoam.det2 _ _)]
    rcases le_total 0 (GlFoam.det2 (P - c) (Q - P)) with h | h
    · exact mem_uIcc_of_le (mul_nonneg h0 h) (mul_le_mul_of_nonneg_right hfrac h)
    · exact mem_uIcc_of_ge (mul_le_mul_of_nonpos_right hfrac h)
        (mul_nonpos_of_nonneg_of_nonpos h0 h)
  show φ + arctan (radialSlope c P Q τ) ∈ _
  rw [radialAngle, h1]
  rcases le_total 0 (radialSlope c P Q 1) with h | h
  · rw [uIcc_of_le h] at key
    refine mem_uIcc_of_le ?_ (by linarith [arctan_strictMono.monotone key.2])
    linarith [arctan_zero ▸ arctan_strictMono.monotone key.1]
  · rw [uIcc_of_ge h] at key
    refine mem_uIcc_of_ge (by linarith [arctan_strictMono.monotone key.1]) ?_
    linarith [arctan_zero ▸ arctan_strictMono.monotone key.2]

theorem continuous_radialAngle {R φ : ℝ} (hR : 0 < R) (hP : P = polarPoint c R φ) :
    Continuous (radialAngle c P Q φ) := by
  have hp : Continuous (radialParam c P Q) := by
    unfold radialParam; fun_prop
  refine continuous_const.add (continuous_arctan.comp ?_)
  exact (hp.mul continuous_const).div (continuous_const.add (hp.mul continuous_const))
    fun σ => (slope_denom_pos hd hR hP (radialParam_mem hne σ)).ne'

theorem radialAngle_end {R R' φ φ' : ℝ} (hR : 0 < R) (hR' : 0 < R') (hP : P = polarPoint c R φ)
    (hQ : Q = polarPoint c R' φ') (hφ : |φ' - φ| < π / 2) :
    radialAngle c P Q φ ‖planeVector c Q‖ = φ' := by
  rw [radialAngle, radialParam_of_ge hd hne le_rfl, radialSlope]
  have e₁ : 1 * GlFoam.det2 (P - c) (Q - P) = R * R' * sin (φ' - φ) := by
    rw [sin_sub, hP, hQ]; simp [GlFoam.det2, polarPoint]; ring
  have e₂ : dot2 (P - c) (P - c) + 1 * dot2 (P - c) (Q - P) = R * R' * cos (φ' - φ) := by
    rw [cos_sub, hP, hQ]; simp [dot2, polarPoint]; ring
  rw [e₁, e₂, mul_div_mul_left _ _ (by positivity), ← tan_eq_sin_div_cos,
    arctan_tan (abs_lt.1 hφ).1 (abs_lt.1 hφ).2]
  ring

end

end FloerLinks.MovePlacement

end
