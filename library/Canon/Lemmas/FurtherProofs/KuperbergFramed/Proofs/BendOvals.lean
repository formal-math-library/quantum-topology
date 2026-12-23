/-
The new circles of a bend of a Heegaard surface.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BendOvals
import Canon.Lemmas.FurtherProofs.KuperbergFramed.BendFrame

/-!
# The ovals of a bend

In the coordinates of the wall of a neck the new circles of a bend are round. In the coordinates of
the bend they are its two ovals.

## Main results

* `range_bendOval`: the points of the circles.
-/

open Set Canon.BirthModel
open FloerAnalysis.BendLevel (ovalLoop ovalLoop_spec mem_range_ovalLoop)
open scoped Real

namespace FurtherProofs.KuperbergFramed

variable {p : Space} {d : ℝ}

/-- The function of the bend near the origin. -/
theorem height_of_norm_le (h : ‖p‖ ^ 2 ≤ 1024) :
    height 1 (-1) 0 p = p 0 ^ 3 / 3 - p 0 + p 1 ^ 2 - p 2 ^ 2 := by
  rw [height, coeff, cutoff_eq_one h]
  ring

/-- The symmetry of the bend changes the sign of its function. -/
theorem height_bendFlip (p : Space) : height 1 (-1) 0 (bendFlip p) = -height 1 (-1) 0 p := by
  have h1 : cutoff (bendFlip p) = cutoff p := by
    rw [cutoff, cutoff, bendFlip.norm_map]
  rw [height, height, coeff, coeff, h1]
  simp
  ring

/-- The coordinates of the points of the oval. -/
theorem bendMorse_bendOval (hd : d ^ 2 = 1) (z : Circle) :
    bendOval d z ∈ bendMorse.source ∧
      bendMorse (bendOval d z) = !₂[d * (z : ℂ).im, -(z : ℂ).re, 0] := by
  have h1 : !₂[d * (z : ℂ).im, -(z : ℂ).re, 0] ∈ bendMorse.target := by
    rw [bendMorse_target]
    have h2 : (z : ℂ).im ^ 2 ≤ 1 := by
      have := Complex.normSq_apply (z : ℂ)
      rw [Circle.normSq_coe] at this
      nlinarith [sq_nonneg (z : ℂ).re]
    have h3 : (d * (z : ℂ).im) ^ 2 ≤ 1 := by rwa [mul_pow, hd, one_mul]
    change -√2 < d * (z : ℂ).im
    have h4 : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    nlinarith [abs_le_of_sq_le_sq' (h3.trans_eq (one_pow 2).symm) zero_le_one]
  exact ⟨bendMorse.map_target h1, bendMorse.right_inv h1⟩

/-- The ovals of the bend are the same. -/
theorem range_bendOval_eq (hd : d ^ 2 = 1) : range (bendOval d) = range (ovalLoop 1 1) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    obtain ⟨h1, h2⟩ := bendMorse_bendOval hd z
    set p := bendOval d z
    rw [bendMorse_source] at h1
    have h1' : -1 < p 0 := h1
    have h3 := neck_bendMorse (p := p) (by linarith)
    have h4 : neck (bendMorse p) = 0 := by
      have h5 := Complex.normSq_apply (z : ℂ)
      rw [Circle.normSq_coe] at h5
      simp only [h2, neck, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      linear_combination (z : ℂ).im ^ 2 * hd - h5
    have h5 : p 2 = 0 := by
      have h6 : bendMorse p 2 = 0 := by rw [h2]; simp
      rw [bendMorse_apply] at h6
      simpa using h6
    rw [h5] at h3
    have h6 : p 1 ^ 2 = p 0 - p 0 ^ 3 / 3 := by linarith
    have h7 : 0 ≤ p 0 := by
      by_contra h7
      nlinarith [sq_nonneg (p 1), sq_nonneg (p 0)]
    have h8 : p 0 ^ 2 ≤ 3 := by
      by_contra h8
      nlinarith [sq_nonneg (p 1)]
    have h9 : p 0 ≤ √3 := Real.le_sqrt_of_sq_le h8
    have h10 : ‖p‖ ^ 2 ≤ 1024 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, h5, h6]
      nlinarith [mul_nonneg h7 (sq_nonneg (p 0))]
    refine mem_range_ovalLoop (.inl ⟨rfl, rfl⟩) ?_ (fun j h0 h1 => ?_) ⟨by linarith, by linarith⟩
    · rw [height_of_norm_le h10, h5]
      linarith
    · fin_cases j <;> simp_all
  · rintro _ ⟨u, rfl⟩
    obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := ovalLoop_spec (.inl ⟨rfl, rfl⟩) u
    set p := ovalLoop 1 1 u
    have h5 : p 2 = 0 := h4 2 (by decide) (by decide)
    rw [one_mul] at h2 h3
    have h6 : p 0 ^ 2 ≤ 3 := (Real.le_sqrt h2 (by norm_num)).1 h3
    have h7 : ‖p‖ ^ 2 ≤ 1024 := by
      have h8 := cutoff_mem_Icc p
      rw [height, coeff, h5] at h1
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, h5]
      nlinarith [mul_nonneg h2 (sq_nonneg (p 0)), mul_le_mul_of_nonneg_right h8.2 h2]
    rw [height_of_norm_le h7, h5] at h1
    have h8 := neck_bendMorse (p := p) (by linarith)
    rw [h5] at h8
    have h9 : bendMorse p 2 = 0 := by
      rw [bendMorse_apply]
      simp [h5]
    have h10 : bendMorse p 0 ^ 2 + bendMorse p 1 ^ 2 = 1 := by
      rw [neck, h9] at h8
      linarith
    have h11 : ‖(⟨-bendMorse p 1, d * bendMorse p 0⟩ : ℂ)‖ = 1 := by
      refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      linear_combination h10 + bendMorse p 0 ^ 2 * hd
    refine ⟨⟨_, mem_sphere_zero_iff_norm.2 h11⟩, ?_⟩
    have h12 : !₂[d * (d * bendMorse p 0), - -bendMorse p 1, 0] = bendMorse p := by
      ext j
      fin_cases j
      · show d * (d * bendMorse p 0) = bendMorse p 0
        linear_combination bendMorse p 0 * hd
      · exact neg_neg _
      · exact h9.symm
    refine (congrArg bendMorse.symm h12).trans (bendMorse.left_inv ?_)
    rw [bendMorse_source]
    exact neg_one_lt_zero.trans_le h2

/-- **The new circles of a bend** are its two ovals. -/
theorem range_bendOval (hd : d = 1 ∨ d = -1) :
    Function.Injective (bendOval d) ∧ range (bendOval d) = range (ovalLoop 1 1) ∧
      range (bendFlip ∘ bendOval d) = range (ovalLoop (-1) 2) ∧
      bendOval d 1 = !₂[1, -√(2 / 3), 0] ∧ bendOval d (Circle.exp (π + d * (π / 2))) = 0 := by
  have hd2 : d ^ 2 = 1 := by rcases hd with rfl | rfl <;> norm_num
  refine ⟨fun z w hzw => ?_, range_bendOval_eq hd2, ?_, ?_, ?_⟩
  · have h1 := (bendMorse_bendOval hd2 z).2.symm.trans
      ((congrArg bendMorse hzw).trans (bendMorse_bendOval hd2 w).2)
    have h2 : d * (z : ℂ).im = d * (w : ℂ).im := congrArg (fun q : Space => q 0) h1
    have h3 : -(z : ℂ).re = -(w : ℂ).re := congrArg (fun q : Space => q 1) h1
    have hd0 : d ≠ 0 := by rcases hd with rfl | rfl <;> norm_num
    exact Circle.ext (Complex.ext (neg_inj.1 h3) (mul_left_cancel₀ hd0 h2))
  · rw [range_comp, range_bendOval_eq hd2]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      obtain ⟨h1, h2, h3⟩ := ovalLoop_spec (.inl ⟨rfl, rfl⟩) u
      refine mem_range_ovalLoop (.inr ⟨rfl, rfl⟩) (by rw [height_bendFlip, h1, neg_zero])
        (fun j h0 hj => ?_) (by simpa using h2)
      fin_cases j
      · exact absurd rfl h0
      · exact h3 2 (by decide) (by decide)
      · exact absurd rfl hj
    · rintro _ ⟨u, rfl⟩
      obtain ⟨h1, h2, h3⟩ := ovalLoop_spec (.inr ⟨rfl, rfl⟩) u
      set p := ovalLoop (-1) 2 u
      have h4 : bendFlip (bendFlip p) = p := bendFlip.apply_symm_apply p
      refine ⟨bendFlip p, mem_range_ovalLoop (.inl ⟨rfl, rfl⟩)
        (by rw [height_bendFlip, h1, neg_zero]) (fun j h0 hj => ?_) (by simpa using h2), h4⟩
      fin_cases j
      · exact absurd rfl h0
      · exact absurd rfl hj
      · exact h3 1 (by decide) (by decide)
  · have h1 : !₂[d * ((1 : Circle) : ℂ).im, -((1 : Circle) : ℂ).re, 0] =
        bendMorse !₂[1, -√(2 / 3), 0] := by
      rw [bendMorse_apply]
      ext j
      fin_cases j <;> simp [bendLine]
    refine (congrArg bendMorse.symm h1).trans (bendMorse.left_inv ?_)
    rw [bendMorse_source]
    show (-1 : ℝ) < 1
    norm_num
  · have h1 : !₂[d * (Circle.exp (π + d * (π / 2)) : ℂ).im,
        -(Circle.exp (π + d * (π / 2)) : ℂ).re, 0] = bendMorse 0 := by
      rw [bendMorse_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re,
        add_comm, Real.sin_add_pi, Real.cos_add_pi]
      ext j
      rcases hd with rfl | rfl <;> fin_cases j <;> simp [bendLine]
    refine (congrArg bendMorse.symm h1).trans (bendMorse.left_inv ?_)
    rw [bendMorse_source]
    show (-1 : ℝ) < 0
    norm_num

end FurtherProofs.KuperbergFramed
