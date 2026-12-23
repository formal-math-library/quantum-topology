import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.SaddleEquation
import Canon.Published.SixJ.MurakamiYano

/-!
# The saddle points of a spherical shape

For a spherical tetrahedron with the edge lengths `2 π a` the number
`QuantumGroup.SixJAsymptotic.saddleUnit a` is `exp (2 π i w)` at the saddle point `w` of the phase
of the quantum `6j`-symbol.  The polar tetrahedron has the dihedral angles `π - 2 π a`, and
`Published.SixJ.murakamiYanoRoot` gives the two saddle points of Murakami and Yano for them.  The
first number is the second one of these saddle points.

## Main results

* `Published.Links.SaddleUnit.saddleUnit_eq_iff`: the two formulas agree exactly for the `a` whose
  Gram determinant is not negative.
* `Published.Links.SaddleUnit.saddleUnit_eq`: they agree for every spherical tetrahedron.
-/

noncomputable section

open Complex Tetrahedron Published.SixJ QuantumGroup.SixJAsymptotic

namespace Published.Links.SaddleUnit

variable {a : Fin 6 → ℝ}

theorem exp_polar (a : Fin 6 → ℝ) (e : Fin 6) :
    exp ((Real.pi - 2 * Real.pi * a e : ℝ) * I) = -(shapeUnit a e)⁻¹ := by
  rw [shapeUnit, ← exp_neg]
  push_cast
  rw [sub_mul, sub_eq_add_neg, exp_add, exp_pi_mul_I, neg_one_mul]

/-- The saddle points of Murakami and Yano for the polar tetrahedron. -/
theorem murakamiYanoRoot_polar (ε : ℤˣ) (a : Fin 6 → ℝ) :
    murakamiYanoRoot ε (fun e => Real.pi - 2 * Real.pi * a e) = (∏ i, shapeUnit a i) *
      (markPairs (shapeUnit a) - 4 * (ε * ((shapeGram a).det : ℂ) ^ (1 / 2 : ℂ))) /
        (2 * markSum (shapeUnit a)) := by
  have h0 := shapeUnit_ne_zero a
  simp only [murakamiYanoRoot, exp_polar, Real.sin_pi_sub, sub_sub_cancel, markPairs_shapeUnit]
  rw [← shapeGram]
  generalize (ε * ((shapeGram a).det : ℂ) ^ (1 / 2 : ℂ)) = r
  have hQ : -(shapeUnit a 0)⁻¹ * -(shapeUnit a 3)⁻¹ + -(shapeUnit a 1)⁻¹ * -(shapeUnit a 4)⁻¹ +
      -(shapeUnit a 2)⁻¹ * -(shapeUnit a 5)⁻¹ +
      -(shapeUnit a 0)⁻¹ * -(shapeUnit a 1)⁻¹ * -(shapeUnit a 5)⁻¹ +
      -(shapeUnit a 0)⁻¹ * -(shapeUnit a 2)⁻¹ * -(shapeUnit a 4)⁻¹ +
      -(shapeUnit a 1)⁻¹ * -(shapeUnit a 2)⁻¹ * -(shapeUnit a 3)⁻¹ +
      -(shapeUnit a 3)⁻¹ * -(shapeUnit a 4)⁻¹ * -(shapeUnit a 5)⁻¹ + ∏ e, -(shapeUnit a e)⁻¹ =
      markSum (shapeUnit a) / ∏ i, shapeUnit a i := by
    have := h0 0; have := h0 1; have := h0 2; have := h0 3; have := h0 4; have := h0 5
    simp only [Fin.prod_univ_six, markSum]
    field_simp
    ring
  rw [hQ, div_div_eq_mul_div, ← mul_div_mul_left _ _ (two_ne_zero (α := ℂ))]
  push_cast
  ring

/-- **The two formulas for the saddle point.**  For six numbers `a` the number
`QuantumGroup.SixJAsymptotic.saddleUnit a` is the saddle point `Published.SixJ.murakamiYanoRoot`
with the sign `-1` for the dihedral angles `π - 2 π a` exactly when the Gram determinant of `a` is
not negative. -/
theorem saddleUnit_eq_iff :
    saddleUnit a = murakamiYanoRoot (-1) (fun e => Real.pi - 2 * Real.pi * a e) ↔
      0 ≤ (shapeGram a).det := by
  have hP : ∏ i, shapeUnit a i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => shapeUnit_ne_zero a i
  have key := markPairs_sq_sub_shape a
  rw [murakamiYanoRoot_polar, saddleUnit]
  set g := (shapeGram a).det
  have hr : ((g : ℂ) ^ (1 / 2 : ℂ)) ^ 2 = g := by simp
  constructor
  · intro h
    by_contra! hg
    obtain ⟨d, hd⟩ : ∃ d : ℝ, markPairs (shapeUnit a) = d := ⟨_, markPairs_shapeUnit a⟩
    rw [Real.sqrt_eq_zero_of_nonpos hg.le] at h
    rw [hd] at h key
    have hm : markSum (shapeUnit a) ≠ 0 := fun hm => by
      have : d ^ 2 = 16 * g := by
        exact_mod_cast (by simpa [hm] using key : (d : ℂ) ^ 2 = 16 * g)
      nlinarith [sq_nonneg d]
    have hdr : d * (g : ℂ) ^ (1 / 2 : ℂ) = -4 * g := by
      obtain hd0 | hd0 := eq_or_ne (d : ℂ) 0
      · have hr0 : (g : ℂ) ^ (1 / 2 : ℂ) = 0 := by simpa [hd0, hP, hm] using h.symm
        linear_combination (g : ℂ) ^ (1 / 2 : ℂ) * (hd0 + 4 * hr0) - 4 * hr
      · rw [ofReal_zero, mul_zero, sub_zero, div_eq_div_iff hd0 (mul_ne_zero two_ne_zero hm)] at h
        refine mul_left_cancel₀ hP ?_
        push_cast at h
        linear_combination (-1 / 4) * h - (∏ i, shapeUnit a i) / 4 * key
    have : d ^ 2 * g = 16 * g ^ 2 := by
      have : (d : ℂ) ^ 2 * g = 16 * g ^ 2 := by
        linear_combination (d * (g : ℂ) ^ (1 / 2 : ℂ) - 4 * g) * hdr - d ^ 2 * hr
      exact_mod_cast this
    nlinarith [mul_nonneg (sq_nonneg d) (neg_nonneg.2 hg.le), sq_pos_of_neg hg]
  · intro hg
    have hr' : (g : ℂ) ^ (1 / 2 : ℂ) = Real.sqrt g := by
      rw [Real.sqrt_eq_rpow, ofReal_cpow hg]
      norm_num
    rw [hr'] at hr ⊢
    obtain hm | hm := eq_or_ne (markSum (shapeUnit a)) 0
    · simp [hm]
    have hD : markPairs (shapeUnit a) - 4 * Real.sqrt g ≠ 0 := fun hD =>
      mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hm) ((map_ne_zero (starRingEnd ℂ)).2 hm)
        (by linear_combination (markPairs (shapeUnit a) + 4 * Real.sqrt g) * hD - key + 16 * hr)
    rw [div_eq_div_iff hD (mul_ne_zero two_ne_zero hm)]
    push_cast
    linear_combination (∏ i, shapeUnit a i) * (16 * hr - key)

/-- For the edge lengths `2 π a` of a spherical tetrahedron the number
`QuantumGroup.SixJAsymptotic.saddleUnit a` is the saddle point `Published.SixJ.murakamiYanoRoot`
with the sign `-1` for the dihedral angles `π - 2 π a` of the polar tetrahedron. -/
theorem saddleUnit_eq (h : IsShape a) :
    saddleUnit a = murakamiYanoRoot (-1) fun e => Real.pi - 2 * Real.pi * a e :=
  saddleUnit_eq_iff.2 h.det_pos.le

end Published.Links.SaddleUnit

end
