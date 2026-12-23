/-
Frames of three-space given by points of the quadric.
-/
import Canon.Lemmas.KnotContact.CappingFilling
import Canon.Lemmas.FurtherProofs.KnotContact.Quadric.Coordinates

/-!
# Spinor frames

The quadric `w ⬝ w = 1` is a product of two spheres without the diagonal.  Two complex numbers whose
quotient is the first coordinate of a point of the quadric make up a quaternion, and so a frame of
space.  The product of its first vector with the point of the quadric is `1`.  So a disc in the
quadric carries a frame over it that is nowhere opposite to the covectors.

## Main definitions

* `KnotContact.spinorFrame g h`: the frame of two complex numbers.

## Main results

* `KnotContact.spinorFrame_mul`: a common factor turns the frame.
* `KnotContact.inner_spinorVector_direction_pos`: its first vector is not opposite to the covector.
-/

open Set Filter Topology Metric Quaternion
open scoped Quaternion RealInnerProductSpace

noncomputable section

namespace KnotContact

/-- The quaternion of two complex numbers. -/
def spinor (g h : ℂ) : ℍ[ℝ] :=
  ⟨g.re + h.re, g.im + h.im, h.re - g.re, g.im - h.im⟩

open Classical in
/-- The unit quaternion of two complex numbers that are not both zero. -/
def spinorFrame (g h : ℂ) : sphere (0 : ℍ[ℝ]) 1 :=
  if hq : spinor g h = 0 then 1 else
    ⟨‖spinor g h‖⁻¹ • spinor g h, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) hq)⟩

/-- The first vector of the frame: the point of the sphere over the quotient of the numbers. -/
def spinorVector (g h : ℂ) : Space :=
  (‖g‖ ^ 2 + ‖h‖ ^ 2)⁻¹ • !₂[2 * (g.re * h.re + g.im * h.im), 2 * (g.im * h.re - g.re * h.im),
    ‖g‖ ^ 2 - ‖h‖ ^ 2]

variable {g h : ℂ}

theorem norm_spinor_sq (g h : ℂ) : ‖spinor g h‖ ^ 2 = 2 * (‖g‖ ^ 2 + ‖h‖ ^ 2) := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply, spinor]
  ring

theorem norm_sq_add_pos (hgh : g ≠ 0 ∨ h ≠ 0) : 0 < ‖g‖ ^ 2 + ‖h‖ ^ 2 := by
  rcases hgh with hg | hh
  · have := norm_pos_iff.2 hg
    positivity
  · have := norm_pos_iff.2 hh
    positivity

theorem spinor_ne_zero (hgh : g ≠ 0 ∨ h ≠ 0) : spinor g h ≠ 0 := fun h0 => by
  have h1 := norm_spinor_sq g h
  rw [h0, norm_zero] at h1
  linarith [norm_sq_add_pos hgh]

theorem coe_spinorFrame (hgh : g ≠ 0 ∨ h ≠ 0) :
    (spinorFrame g h : ℍ[ℝ]) = ‖spinor g h‖⁻¹ • spinor g h := by
  rw [spinorFrame, dif_neg (spinor_ne_zero hgh)]

theorem smul_spinorVector (hgh : g ≠ 0 ∨ h ≠ 0) : (‖g‖ ^ 2 + ‖h‖ ^ 2) • spinorVector g h =
    !₂[2 * (g.re * h.re + g.im * h.im), 2 * (g.im * h.re - g.re * h.im), ‖g‖ ^ 2 - ‖h‖ ^ 2] := by
  rw [spinorVector, smul_inv_smul₀ (norm_sq_add_pos hgh).ne']

/-- The first vector of the frame. -/
theorem adPair_spinorFrame (hgh : g ≠ 0 ∨ h ≠ 0) :
    (adPair (spinorFrame g h)).1 = imQuat (spinorVector g h) := by
  have h1 : (adPair (spinorFrame g h)).1 =
      (spinorFrame g h : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ * star (spinorFrame g h : ℍ[ℝ]) := rfl
  have h2 := norm_spinor_sq g h
  have h3 := norm_sq_add_pos hgh
  have h4 : ‖spinor g h‖⁻¹ * ‖spinor g h‖⁻¹ = (2 * (‖g‖ ^ 2 + ‖h‖ ^ 2))⁻¹ := by
    rw [← h2, sq, mul_inv]
  have h6 := smul_spinorVector hgh
  have h7 (i : Fin 3) := congrArg (fun v : Space => v i) h6
  have e0 := h7 0
  have e1 := h7 1
  have e2 := h7 2
  simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val] at e0 e1 e2
  have h8 := Complex.normSq_eq_norm_sq g
  have h9 := Complex.normSq_eq_norm_sq h
  rw [Complex.normSq_apply] at h8 h9
  have key (s i : ℍ[ℝ]) (v : ℍ[ℝ]) (a1 : s.re = g.re + h.re) (a2 : s.imI = g.im + h.im)
      (a3 : s.imJ = h.re - g.re) (a4 : s.imK = g.im - h.im) (b1 : i.re = 0) (b2 : i.imI = 1)
      (b3 : i.imJ = 0) (b4 : i.imK = 0) (c1 : v.re = 0) (c2 : v.imI = spinorVector g h 0)
      (c3 : v.imJ = spinorVector g h 1) (c4 : v.imK = spinorVector g h 2) :
      s * i * star s = (2 * (‖g‖ ^ 2 + ‖h‖ ^ 2)) • v := by
    ext <;> simp [a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, c3, c4] <;> linarith
  have h10 (r : ℝ) (s i : ℍ[ℝ]) : r • s * i * star (r • s) = (r * r) • (s * i * star s) := by
    rw [Quaternion.star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [h1, coe_spinorFrame hgh]
  refine (h10 _ _ _).trans ?_
  rw [h4, key (spinor g h) ⟨0, 1, 0, 0⟩ (imQuat (spinorVector g h)) rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl, inv_smul_smul₀ (by positivity)]

/-- A common factor turns the frame about its first vector. -/
theorem spinorFrame_mul (hgh : g ≠ 0 ∨ h ≠ 0) {c : ℂ} (hc : c ≠ 0) {φ : ℝ}
    (hφ : c = ‖c‖ * Complex.exp (φ * Complex.I)) :
    spinorFrame (g * c) (h * c) = spinorFrame g h * halfTurn (2 * φ) := by
  have h0 : g * c ≠ 0 ∨ h * c ≠ 0 := hgh.imp (mul_ne_zero · hc) (mul_ne_zero · hc)
  have h1 := norm_pos_iff.2 hc
  have hre : c.re = ‖c‖ * Real.cos φ := by
    rw [hφ]
    simp [Complex.exp_ofReal_mul_I_re]
  have him : c.im = ‖c‖ * Real.sin φ := by
    rw [hφ]
    simp [Complex.exp_ofReal_mul_I_im]
  have key (s s' t : ℍ[ℝ]) (a1 : s.re = g.re + h.re) (a2 : s.imI = g.im + h.im)
      (a3 : s.imJ = h.re - g.re) (a4 : s.imK = g.im - h.im)
      (b1 : s'.re = (g * c).re + (h * c).re) (b2 : s'.imI = (g * c).im + (h * c).im)
      (b3 : s'.imJ = (h * c).re - (g * c).re) (b4 : s'.imK = (g * c).im - (h * c).im)
      (c1 : t.re = Real.cos φ) (c2 : t.imI = Real.sin φ) (c3 : t.imJ = 0) (c4 : t.imK = 0) :
      s' = ‖c‖ • (s * t) := by
    ext <;> simp [a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, c3, c4, hre, him] <;> ring
  have h2 : 2 * φ / 2 = φ := by ring
  have h3 := key (spinor g h) (spinor (g * c) (h * c)) (halfTurn (2 * φ)) rfl rfl rfl rfl rfl rfl rfl
    rfl (congrArg Real.cos h2) (congrArg Real.sin h2) rfl rfl
  refine Subtype.ext ?_
  rw [unitSphere.coe_mul, coe_spinorFrame h0, coe_spinorFrame hgh, h3, norm_smul, norm_mul,
    norm_norm, norm_eq_of_mem_sphere, mul_one, mul_inv_rev, smul_smul, smul_mul_assoc, mul_assoc,
    inv_mul_cancel₀ h1.ne', mul_one]

theorem continuous_spinor : Continuous fun y : ℂ × ℂ => spinor y.1 y.2 := by
  have h : Continuous fun y : ℂ × ℂ => (WithLp.toLp 2 ![y.1.re + y.2.re, y.1.im + y.2.im,
      y.2.re - y.1.re, y.1.im - y.2.im] : EuclideanSpace ℝ (Fin 4)) :=
    (PiLp.continuous_toLp 2 fun _ : Fin 4 => ℝ).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop)
  exact (Quaternion.linearIsometryEquivTuple.symm.continuous.comp h).congr fun y => rfl

theorem continuousAt_spinorFrame (hgh : g ≠ 0 ∨ h ≠ 0) :
    ContinuousAt (fun y : ℂ × ℂ => spinorFrame y.1 y.2) (g, h) := by
  have h1 : ∀ᶠ y : ℂ × ℂ in 𝓝 (g, h), y.1 ≠ 0 ∨ y.2 ≠ 0 := by
    rcases hgh with hg | hh
    · filter_upwards [(continuous_fst.tendsto (g, h)).eventually_ne hg] with y hy using Or.inl hy
    · filter_upwards [(continuous_snd.tendsto (g, h)).eventually_ne hh] with y hy using Or.inr hy
  refine tendsto_subtype_rng.2 ?_
  rw [coe_spinorFrame hgh]
  refine ((continuous_spinor.norm.tendsto (g, h)).inv₀ (norm_ne_zero_iff.2 (spinor_ne_zero hgh))
    |>.smul (continuous_spinor.tendsto (g, h))).congr' ?_
  filter_upwards [h1] with y hy using (coe_spinorFrame hy).symm

/-- The first vector of the frame of a point of the quadric is not opposite to the covector. -/
theorem inner_spinorVector_direction_pos {x : Phase} (hgh : g ≠ 0 ∨ h ≠ 0)
    (h1 : h * (quadricPoint x 0 + Complex.I * quadricPoint x 1) = g * (1 - quadricPoint x 2))
    (h2 : g * (quadricPoint x 0 - Complex.I * quadricPoint x 1) = h * (1 + quadricPoint x 2)) :
    0 < ⟪spinorVector g h, direction x⟫ := by
  have h3 := norm_sq_add_pos hgh
  have hC : 0 < √(1 + ‖foot x‖ ^ 2) := by positivity
  have h4 := Complex.normSq_eq_norm_sq g
  have h5 := Complex.normSq_eq_norm_sq h
  rw [Complex.normSq_apply] at h4 h5
  have e1 := congrArg Complex.re h1
  have e2 := congrArg Complex.im h1
  have e3 := congrArg Complex.re h2
  have e4 := congrArg Complex.im h2
  simp only [quadricPoint, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im] at e1 e2 e3 e4
  have h6 : (‖g‖ ^ 2 + ‖h‖ ^ 2) * (√(1 + ‖foot x‖ ^ 2) * ⟪spinorVector g h, direction x⟫) =
      ‖g‖ ^ 2 + ‖h‖ ^ 2 := by
    rw [mul_left_comm, ← real_inner_smul_left, smul_spinorVector hgh]
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val]
    linear_combination g.re * e1 + g.im * e2 + h.re * e3 + h.im * e4 +
      (1 - √(1 + ‖foot x‖ ^ 2) * direction x 2) * h4 +
      (1 + √(1 + ‖foot x‖ ^ 2) * direction x 2) * h5
  have h7 := (mul_right_eq_self₀.1 h6).resolve_right h3.ne'
  exact pos_of_mul_pos_right (one_pos.trans_eq h7.symm) hC.le

end KnotContact

end
