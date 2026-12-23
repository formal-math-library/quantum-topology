import Canon.Lemmas.Knot.CrossingTwist.Surface
import Canon.Lemmas.Links3.Knot.TwistAngle
import Canon.Published3.Knot.RolfsenTwist
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The twist of a crossing is a Rolfsen twist

The proofs on Seifert matrices change a crossing by a twist of space off a circle that surrounds the
two strands. It is an official Rolfsen twist of order `1`, and its inverse is one of order `-1`, for
a chart of space that preserves the orientation and in which the circle is the unit circle.

## Main definitions and results

* `ballChart φ`: the chart.
* `isRolfsenTwist_ballTwist`, `isRolfsenTwist_ballUntwist`: the twist and its inverse.
* `isTwistedAlong_twistKnot`: the twisted knot arises by one full twist.
-/

open Complex Knot.CrossingTwist OpenPartialHomeomorph Set Topology

noncomputable section

namespace Published3.Links.CrossingTwist

/-! ### The chart -/

/-- The points of space with coordinates in a cylinder about the axis of the twist. -/
def cylinder (x : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  axisPoint ((2 : ℝ) • univUnitBall x.2) ((45 / 16 : ℝ) • univUnitBall ((4 / 3 : ℝ) • x.1))

/-- Coordinates along and across the axis, as a homeomorphism. -/
def axisHomeomorph : ℂ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun x := axisPoint x.2 x.1
  invFun p := (planeCoord p, axisCoord p)
  left_inv x := by simp
  right_inv p := by simp
  continuous_toFun := contDiff_axisPoint.continuous.comp continuous_swap
  continuous_invFun := contDiff_planeCoord.continuous.prodMk contDiff_axisCoord.continuous

/-- The cylinder is an open subset of space. -/
theorem isOpenEmbedding_cylinder : IsOpenEmbedding cylinder := by
  have h1 : IsOpenEmbedding fun x : ℂ => (45 / 16 : ℝ) • univUnitBall ((4 / 3 : ℝ) • x) :=
    (Homeomorph.smulOfNeZero (45 / 16 : ℝ) (by norm_num)).isOpenEmbedding.comp
      ((univUnitBall.isOpenEmbedding rfl).comp
        (Homeomorph.smulOfNeZero (4 / 3 : ℝ) (by norm_num)).isOpenEmbedding)
  have h2 : IsOpenEmbedding fun t : ℝ => (2 : ℝ) • univUnitBall t :=
    (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero).isOpenEmbedding.comp
      (univUnitBall.isOpenEmbedding rfl)
  exact axisHomeomorph.isOpenEmbedding.comp (h1.prodMap h2)

/-- Points near the axis lie in the cylinder. -/
theorem exists_cylinder_eq {p : EuclideanSpace ℝ (Fin 3)} (h1 : |axisCoord p| < 2)
    (h2 : ‖planeCoord p‖ < 45 / 16) : ∃ x, cylinder x = p := by
  have h3 : (1 / 2 : ℝ) • axisCoord p ∈ Metric.ball (0 : ℝ) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    norm_num
    linarith
  have h4 : (16 / 45 : ℝ) • planeCoord p ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
    norm_num
    linarith
  refine ⟨((3 / 4 : ℝ) • univUnitBall.symm ((16 / 45 : ℝ) • planeCoord p),
    univUnitBall.symm ((1 / 2 : ℝ) • axisCoord p)), ?_⟩
  rw [cylinder]
  dsimp only
  rw [smul_smul, show (4 / 3 * (3 / 4) : ℝ) = 1 by norm_num, one_smul, univUnitBall.right_inv h3,
    univUnitBall.right_inv h4, smul_smul, smul_smul, show (2 * (1 / 2) : ℝ) = 1 by norm_num,
    show (45 / 16 * (16 / 45) : ℝ) = 1 by norm_num, one_smul, one_smul, axisPoint_coords]

/-- The square of the distance from the axis at which the chart puts the points `(x, t)` with
`‖x‖ = r`. -/
def radiusSq (r : ℝ) : ℝ :=
  2025 * r ^ 2 / (16 * (9 + 16 * r ^ 2))

/-- The difference from the square of the radius of the circle. -/
theorem radiusSq_sub (r : ℝ) :
    radiusSq r - 81 / 16 = 729 * (r ^ 2 - 1) / (16 * (9 + 16 * r ^ 2)) := by
  rw [radiusSq]
  field_simp
  ring

/-- The chart puts exactly the points `(x, t)` with `‖x‖ = 1` at the distance of the circle. -/
theorem radiusSq_eq_iff {r : ℝ} (hr : 0 ≤ r) : radiusSq r = 81 / 16 ↔ r = 1 := by
  have h : (0 : ℝ) < 16 * (9 + 16 * r ^ 2) := by positivity
  rw [← sub_eq_zero, radiusSq_sub, div_eq_zero_iff, or_iff_left h.ne', mul_eq_zero,
    or_iff_right (by norm_num), sub_eq_zero, pow_eq_one_iff_of_nonneg hr two_ne_zero]

/-- The distance of a point of the cylinder from the axis. -/
theorem normSq_planeCoord_cylinder (x : ℂ × ℝ) :
    normSq (planeCoord (cylinder x)) = radiusSq ‖x.1‖ := by
  have h : (0 : ℝ) < 1 + ‖(4 / 3 : ℝ) • x.1‖ ^ 2 := by positivity
  rw [cylinder, planeCoord_axisPoint, normSq_eq_norm_sq, univUnitBall_apply, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, mul_pow, mul_pow, inv_pow, sq_abs, sq_abs,
    Real.sq_sqrt h.le, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), radiusSq]
  field_simp
  ring

/-- The sign of the coordinate along the axis. -/
theorem axisCoord_cylinder (x : ℂ × ℝ) :
    axisCoord (cylinder x) = 2 * ((√(1 + x.2 ^ 2))⁻¹ * x.2) := by
  rw [cylinder, axisCoord_axisPoint, univUnitBall_apply, Real.norm_eq_abs, sq_abs]
  rfl

/-- The cylinder lies in the open cube. -/
theorem cylinder_mem_cube (x : ℂ × ℝ) : cylinder x ∈ cube := by
  have h1 : |axisCoord (cylinder x)| < 2 := by
    have h := mem_ball_zero_iff.1 (univUnitBall.map_source (mem_univ x.2))
    rw [cylinder, axisCoord_axisPoint, smul_eq_mul, abs_mul, abs_two]
    rw [Real.norm_eq_abs] at h
    linarith
  have h2 : normSq (planeCoord (cylinder x)) < 8 := by
    rw [normSq_planeCoord_cylinder, radiusSq, div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖x.1‖]
  generalize cylinder x = p at h1 h2
  simp only [axisCoord, planeCoord, normSq_apply, add_re, add_im, ofReal_re, ofReal_im, mul_re,
    mul_im, I_re, I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero] at h1 h2
  obtain ⟨h3, h4⟩ := abs_lt.1 h1
  have h5 : |p 0 + p 1| < 3 :=
    abs_lt_of_sq_lt_sq (by nlinarith [mul_self_nonneg (p 2)]) (by norm_num)
  have h6 : |p 2| < 3 :=
    abs_lt_of_sq_lt_sq (by nlinarith [mul_self_nonneg (p 0 + p 1)]) (by norm_num)
  obtain ⟨h7, h8⟩ := abs_lt.1 h5
  intro k
  fin_cases k
  · exact abs_lt.2 ⟨by dsimp only [Fin.zero_eta]; linarith, by dsimp only [Fin.zero_eta]; linarith⟩
  · exact abs_lt.2 ⟨by dsimp only [Fin.mk_one]; linarith, by dsimp only [Fin.mk_one]; linarith⟩
  · exact h6

/-- The homeomorphism onto the unit ball has the identity as its derivative at the origin. -/
theorem hasFDerivAt_univUnitBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    HasFDerivAt (univUnitBall : E → E) (.id ℝ E) 0 := by
  have h1 : DifferentiableAt ℝ (fun x : E => (√(1 + ‖x‖ ^ 2))⁻¹) 0 :=
    (((contDiff_norm_sq ℝ).differentiable (n := 1) (by simp)).const_add 1 |>.differentiableAt.sqrt
      (by simp)).inv (by simp)
  have h2 := h1.hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℝ) (0 : E))
  refine h2.congr_fderiv ?_
  ext v
  simp

/-- The Jacobian of the cylinder at the origin. -/
theorem hasFDerivAt_cylinder :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => cylinder (⟨p 0, p 1⟩, p 2))
      (LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin !![15 / 8, 0, 1; 15 / 8, 0, -1; 0, 15 / 4, (0 : ℝ)])) 0 := by
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight 1 +
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight I
  have hA : ∀ p : EuclideanSpace ℝ (Fin 3), (⟨p 0, p 1⟩ : ℂ) = A p := fun p => by
    apply Complex.ext <;> simp [A]
  have h0 : HasFDerivAt (fun p => univUnitBall ((4 / 3 : ℝ) • A p)) ((4 / 3 : ℝ) • A) 0 := by
    refine HasFDerivAt.comp (g := (univUnitBall : ℂ → ℂ)) (g' := .id ℝ ℂ) 0 ?_
      (A.hasFDerivAt.const_smul (4 / 3 : ℝ))
    rw [Pi.smul_apply, map_zero, smul_zero]
    exact hasFDerivAt_univUnitBall
  have h1 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => univUnitBall (p 2))
      (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 :=
    HasFDerivAt.comp (g := (univUnitBall : ℝ → ℝ)) (g' := .id ℝ ℝ) 0 hasFDerivAt_univUnitBall
      (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hre := reCLM.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 3)) (h0.const_smul (45 / 16 : ℝ))
  have him := imCLM.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 3)) (h0.const_smul (45 / 16 : ℝ))
  have hs := h1.const_smul (2 : ℝ)
  simp only [hA, cylinder, axisPoint]
  refine hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_euclidean.2 fun i =>
    hasFDerivWithinAt_univ.2 ?_)
  fin_cases i
  · refine ((hs.add hre).mul_const (2 : ℝ)⁻¹).congr_fderiv ?_
    ext v
    simp [A, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · refine ((hre.sub hs).mul_const (2 : ℝ)⁻¹).congr_fderiv ?_
    ext v
    simp [A, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · refine him.congr_fderiv ?_
    ext v
    simp [A, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring

/-! ### The angle of the twist -/

/-- The number of which the meridian angle is the argument. -/
def meridianNumber (r t : ℝ) : ℂ := ⟨r ^ 2 + t ^ 2 - 1, 2 * t⟩

/-- The imaginary part of the phase has the sign opposite to that of the coordinate. -/
theorem phase_im (s : ℝ) : (phase s).im = -(2 * s * Skein.hill s) / normSq (strand s) := by
  rw [phase, div_im, conj_re, conj_im]
  simp only [strand, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im]
  ring

/-- A product of two numbers on different sides of the real axis does not lie on its negative
half. -/
theorem mul_mem_slitPlane {z m : ℂ} (hz : z ≠ 0)
    (h : 0 < m.im ∧ z.im ≤ 0 ∨ m.im < 0 ∧ 0 ≤ z.im) : z * m ∈ slitPlane := by
  by_contra hc
  rw [mem_slitPlane_iff, not_or, not_lt, not_not, mul_re, mul_im] at hc
  obtain ⟨h1, h2⟩ := hc
  have hm : m.im ≠ 0 := h.elim (fun h => h.1.ne') fun h => h.1.ne
  have hp : 0 < m.re ^ 2 + m.im ^ 2 := by positivity
  have h3 : z.im * (m.re ^ 2 + m.im ^ 2) = -(m.im * (z.re * m.re - z.im * m.im)) := by
    linear_combination m.re * h2
  have h4 : z.im = 0 := by
    rcases h with h | h
    · exact le_antisymm h.2 (nonneg_of_mul_nonneg_left (by nlinarith) hp)
    · exact le_antisymm (nonpos_of_mul_nonpos_left (by nlinarith) hp) h.2
  rw [h4, zero_mul, add_zero] at h2
  exact hz (Complex.ext ((mul_eq_zero.1 h2).resolve_right hm) h4)

/-- The number by whose direction the twist turns, times that of the meridian angle, does not lie on
the negative real axis. -/
theorem blend_mul_mem_slitPlane {r t s : ℝ} (hr : 0 ≤ r) (hne : (r, t) ≠ (1, 0))
    (hs : ∃ c > 0, s = c * t) : blend s (radiusSq r) * meridianNumber r t ∈ slitPlane := by
  obtain ⟨c, hc, rfl⟩ := hs
  have hb : blend (c * t) (radiusSq r) ≠ 0 := by
    rw [Ne, blend_eq_zero_iff, radiusSq_eq_iff hr]
    exact fun h => hne (Prod.ext h.2 ((mul_eq_zero.1 h.1).resolve_left hc.ne'))
  have him : (blend (c * t) (radiusSq r)).im =
      -(weight (radiusSq r) * (2 * c * Skein.hill (c * t) / normSq (strand (c * t)))) * t := by
    rw [blend, add_im, one_im, add_zero, im_ofReal_mul, sub_im, one_im, sub_zero, phase_im]
    ring
  have hpos : 0 ≤ weight (radiusSq r) *
      (2 * c * Skein.hill (c * t) / normSq (strand (c * t))) :=
    mul_nonneg (weight_mem _).1 (div_nonneg (mul_nonneg (by positivity)
      (Real.smoothTransition.nonneg _)) (normSq_nonneg _))
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine mul_mem_slitPlane hb (Or.inr ⟨?_, by rw [him]; nlinarith⟩)
    change 2 * t < 0
    linarith
  · have h1 : blend (c * 0) (radiusSq r) * meridianNumber r 0 =
        (((1 - 2 * weight (radiusSq r)) * (r ^ 2 - 1) : ℝ) : ℂ) := by
      have h2 : strand 0 = I := by
        simp [strand, Skein.hill, Real.smoothTransition.one]
      have h3 : phase 0 = -1 := by rw [phase, h2, conj_I, neg_div, div_self I_ne_zero]
      have h4 : meridianNumber r 0 = ((r ^ 2 - 1 : ℝ) : ℂ) := Complex.ext
        (by rw [ofReal_re, meridianNumber]; ring) (by rw [ofReal_im, meridianNumber, mul_zero])
      rw [mul_zero, blend, h3, h4]
      push_cast
      ring
    have h2 : (0 : ℝ) < 16 * (9 + 16 * r ^ 2) := by positivity
    have h3 : r ≠ 1 := fun h => hne (Prod.ext h rfl)
    have h4 : weight (radiusSq r) ≠ 1 / 2 := fun h =>
      h3 ((radiusSq_eq_iff hr).1 (weight_eq_half_iff.1 h))
    rw [h1, ofReal_mem_slitPlane]
    rcases lt_or_gt_of_ne h3 with h5 | h5
    · have h6 : r ^ 2 < 1 := by nlinarith
      have h7 : radiusSq r ≤ 81 / 16 := by
        rw [← sub_nonpos, radiusSq_sub]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) h2.le
      have h8 := lt_of_le_of_ne (half_le_weight h7) h4.symm
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · have h6 : 1 < r ^ 2 := by nlinarith
      have h7 : 81 / 16 ≤ radiusSq r := by
        rw [← sub_nonneg, radiusSq_sub]
        exact div_nonneg (by linarith) h2.le
      have h8 := lt_of_le_of_ne (weight_le_half h7) h4
      exact mul_pos (by linarith) (by linarith)
  · refine mul_mem_slitPlane hb (Or.inl ⟨?_, by rw [him]; nlinarith⟩)
    change 0 < 2 * t
    linarith

/-- The number of which `turn q` is the argument. -/
def turnNumber (q : ℝ × ℝ) : ℂ :=
  blend (2 * ((√(1 + q.2 ^ 2))⁻¹ * q.2)) (radiusSq q.1) * meridianNumber q.1 q.2

/-- The number `turnNumber q` depends continuously on `q`. -/
theorem continuous_turnNumber : Continuous turnNumber := by
  have h1 : Continuous weight :=
    Real.smoothTransition.continuous.comp ((continuous_const.sub (continuous_const.mul
      continuous_id)).div_const 38)
  have h2 : Continuous fun q : ℝ × ℝ => 2 * ((√(1 + q.2 ^ 2))⁻¹ * q.2) :=
    continuous_const.mul (((Real.continuous_sqrt.comp (by fun_prop)).inv₀ fun q =>
      (Real.sqrt_pos.2 (by positivity)).ne').mul continuous_snd)
  have h3 : Continuous radiusSq :=
    (by fun_prop : Continuous fun r : ℝ => 2025 * r ^ 2).div (by fun_prop) fun r => by positivity
  have h4 : Continuous fun q : ℝ × ℝ => meridianNumber q.1 q.2 := by
    have h : (fun q : ℝ × ℝ => meridianNumber q.1 q.2) = fun q =>
        ((q.1 ^ 2 + q.2 ^ 2 - 1 : ℝ) : ℂ) + ((2 * q.2 : ℝ) : ℂ) * I :=
      funext fun q => (re_add_im _).symm
    rw [h]
    fun_prop
  exact ((((continuous_ofReal.comp (h1.comp (h3.comp continuous_fst))).mul
    ((contDiff_phase.continuous.comp h2).sub continuous_const)).add continuous_const)).mul h4

/-- The continuous part of the angle by which the twist turns the point `(x, t)` of the chart, for
`q = (‖x‖, t)`. -/
def turn (q : ℝ × ℝ) : ℝ :=
  arg (turnNumber q)

/-- The continuous part of the angle is continuous off the circle. -/
theorem continuousOn_turn : ContinuousOn turn {q | 0 ≤ q.1 ∧ q ≠ (1, 0)} := fun q hq =>
  ((continuousAt_arg (blend_mul_mem_slitPlane hq.1 hq.2 ⟨2 * (√(1 + q.2 ^ 2))⁻¹,
    by positivity, by ring⟩)).comp (f := turnNumber)
      continuous_turnNumber.continuousAt).continuousWithinAt

/-- The continuous part of the angle tends to zero at infinity, where the twist is trivial. -/
theorem tendsto_turn : Filter.Tendsto turn (Filter.cocompact (ℝ × ℝ)) (𝓝 0) := by
  refine TwistAngle.tendsto_arg.congr' ?_
  filter_upwards [(isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-2 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 1)).compl_mem_cocompact] with q hq
  have hb : blend (2 * ((√(1 + q.2 ^ 2))⁻¹ * q.2)) (radiusSq q.1) = 1 := by
    by_cases h : |q.2| ≤ 1
    · have h1 : 2 < |q.1| := not_le.1 fun h1 => hq ⟨abs_le.1 h1, abs_le.1 h⟩
      have h2 : 4 < q.1 ^ 2 := by nlinarith [sq_abs q.1]
      rw [blend, weight_eq_zero, ofReal_zero, zero_mul, zero_add]
      rw [radiusSq, le_div_iff₀ (by positivity)]
      linarith
    · have h1 : 1 < q.2 ^ 2 := by nlinarith [sq_abs q.2]
      have h2 : 0 < 1 + q.2 ^ 2 := by positivity
      rw [blend, phase_eq_one, sub_self, mul_zero, zero_add]
      have h3 : 2 * ((√(1 + q.2 ^ 2))⁻¹ * q.2) * (2 * ((√(1 + q.2 ^ 2))⁻¹ * q.2)) =
          4 * q.2 ^ 2 / (1 + q.2 ^ 2) := by
        rw [eq_div_iff h2.ne', ← Real.sq_sqrt h2.le, Real.sqrt_sq (Real.sqrt_nonneg _)]
        field_simp
        ring
      rw [h3, le_div_iff₀ h2]
      linarith
  rw [turn, turnNumber, hb, one_mul]
  rfl

/-- The chart sends the unit circle to the circle of the twist, and no other points. -/
theorem cylinder_mem_coreSet_iff {x : ℂ × ℝ} : cylinder x ∈ coreSet ↔ x ∈ modelCircle := by
  have h : (√(1 + x.2 ^ 2))⁻¹ ≠ 0 := (inv_pos.2 (Real.sqrt_pos.2 (by positivity))).ne'
  change axisCoord (cylinder x) = 0 ∧ normSq (planeCoord (cylinder x)) = 81 / 16 ↔ _
  rw [axisCoord_cylinder, normSq_planeCoord_cylinder, radiusSq_eq_iff (norm_nonneg _), mul_eq_zero,
    or_iff_right two_ne_zero, mul_eq_zero, or_iff_right h, and_comm]
  rfl

/-- The twist multiplies by the direction with the angle `turn` less the meridian angle. -/
theorem exp_turn {x : ℂ × ℝ} (hx : x ∉ modelCircle) :
    exp ((turn (‖x.1‖, x.2) - meridianAngle x : ℝ) * I) = multiplier (cylinder x) := by
  have e {w : ℂ} (hw : w ≠ 0) : exp (arg w * I) = w / ‖w‖ := by
    rw [eq_div_iff (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)), mul_comm]
    exact norm_mul_exp_arg_mul_I w
  have hb := blend_ne_zero fun h => hx (cylinder_mem_coreSet_iff.1 h)
  have hm : meridianNumber ‖x.1‖ x.2 ≠ 0 := fun h => hx (by
    have h1 : ‖x.1‖ ^ 2 + x.2 ^ 2 - 1 = 0 := congrArg re h
    have h2 : 2 * x.2 = 0 := congrArg im h
    have h3 : x.2 = 0 := by linarith
    refine ⟨(pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_, h3⟩
    rw [h3] at h1
    linarith)
  rw [axisCoord_cylinder, normSq_planeCoord_cylinder] at hb
  rw [multiplier, axisCoord_cylinder, normSq_planeCoord_cylinder, ofReal_sub, sub_mul, exp_sub,
    turn, turnNumber, e (mul_ne_zero hb hm),
    show meridianAngle x = arg (meridianNumber ‖x.1‖ x.2) from rfl, e hm, norm_mul, ofReal_mul]
  have h1 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hb)
  have h2 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hm)
  field_simp

/-- Turning a point of the chart about the axis. -/
theorem cylinder_turn (a : ℝ) (x : ℂ × ℝ) : cylinder (exp (a * I) * x.1, x.2) =
    axisPoint (axisCoord (cylinder x)) (exp (a * I) * planeCoord (cylinder x)) := by
  rw [cylinder, cylinder, axisCoord_axisPoint, planeCoord_axisPoint]
  congr 1
  rw [univUnitBall_apply, univUnitBall_apply, norm_smul, norm_smul, norm_mul,
    norm_exp_ofReal_mul_I, one_mul, mul_smul_comm, mul_smul_comm, mul_smul_comm]

/-! ### The twist in a ball -/

variable {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The chart of space in which the circle of the twist in the ball `φ` is the unit circle. -/
def ballChart (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : ℂ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  φ (cylinder x)

/-- The unit circle of the chart is the circle of the twist. -/
theorem ballChart_image_modelCircle : ballChart φ '' modelCircle = φ '' coreSet := by
  refine (image_comp φ cylinder _).trans (congrArg (φ '' ·) (Subset.antisymm ?_ fun p hp => ?_))
  · rintro _ ⟨x, hx, rfl⟩
    exact cylinder_mem_coreSet_iff.2 hx
  · obtain ⟨x, rfl⟩ := exists_cylinder_eq (p := p) (by rw [hp.1]; norm_num) (by
      refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
      rw [← normSq_eq_norm_sq, hp.2]
      norm_num)
    exact ⟨x, cylinder_mem_coreSet_iff.1 hp, rfl⟩

open scoped ContDiff Manifold

variable (hφ : ContDiff ℝ ∞ φ) (hinj : InjOn φ Skein.standardBall)
  (hdet : ∀ p, 0 < (fderiv ℝ φ p).det)

include hφ hinj hdet in
/-- The chart is an open embedding. -/
theorem isOpenEmbedding_ballChart : IsOpenEmbedding (ballChart φ) := by
  have h : IsOpenMap φ := isOpenMap_of_hasStrictFDerivAt_equiv
    (f' := fun p => (fderiv ℝ φ p).toContinuousLinearEquivOfDetNeZero (hdet p).ne') fun p => by
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact hφ.contDiffAt.hasStrictFDerivAt (by simp)
  refine .of_continuous_injective_isOpenMap (hφ.continuous.comp isOpenEmbedding_cylinder.continuous)
    (fun x y hxy => isOpenEmbedding_cylinder.injective (hinj
      (cube_subset_standardBall (cylinder_mem_cube x))
      (cube_subset_standardBall (cylinder_mem_cube y)) hxy))
    (h.comp isOpenEmbedding_cylinder.isOpenMap)

include hφ hdet in
/-- The chart preserves the orientation: its Jacobian at the origin is positive. -/
theorem det_fderiv_ballChart_pos :
    0 < (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) => ballChart φ (⟨p 0, p 1⟩, p 2)) 0).det := by
  have h := ((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp
    (0 : EuclideanSpace ℝ (Fin 3)) hasFDerivAt_cylinder).fderiv
  rw [show (fun p : EuclideanSpace ℝ (Fin 3) => ballChart φ (⟨p 0, p 1⟩, p 2)) =
    φ ∘ fun p => cylinder (⟨p 0, p 1⟩, p 2) from rfl, h, ContinuousLinearMap.det,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  refine mul_pos (hdet _) ?_
  rw [LinearMap.coe_toContinuousLinearMap, Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin,
    LinearMap.det_toLin, Matrix.det_fin_three]
  simp

open scoped Classical in
/-- The twist in the ball, as a bijection of space that fixes the circle. -/
def ballTwistPerm : EuclideanSpace ℝ (Fin 3) ≃ EuclideanSpace ℝ (Fin 3) where
  toFun p := if p ∈ φ '' coreSet then p else ballTwist φ p
  invFun p := if p ∈ φ '' coreSet then p else ballUntwist φ p
  left_inv p := by
    by_cases h : p ∈ φ '' coreSet
    · simp only [if_pos h]
    · simp only [if_neg h, if_neg (ballTwist_notMem hinj h), ballUntwist_ballTwist hinj h]
  right_inv p := by
    by_cases h : p ∈ φ '' coreSet
    · simp only [if_pos h]
    · simp only [if_neg h, if_neg (ballUntwist_notMem hinj h), ballTwist_ballUntwist hinj h]

/-- Off the circle the bijection is the twist. -/
theorem ballTwistPerm_apply {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ φ '' coreSet) :
    ballTwistPerm hinj p = ballTwist φ p := if_neg hp

/-- Off the circle the inverse of the bijection is the inverse twist. -/
theorem ballTwistPerm_symm_apply {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ φ '' coreSet) :
    (ballTwistPerm hinj).symm p = ballUntwist φ p := if_neg hp

include hinj in
/-- Off the unit circle the chart avoids the circle of the twist. -/
theorem ballChart_notMem {x : ℂ × ℝ} (hx : x ∉ modelCircle) : ballChart φ x ∉ φ '' coreSet := by
  rintro ⟨q, hq, h⟩
  rw [hinj (supportSet_subset_standardBall (coreSet_subset_supportSet hq))
    (cube_subset_standardBall (cylinder_mem_cube x)) h, cylinder_mem_coreSet_iff] at hq
  exact hx hq

/-- The bijection fixes every point off the chart and every point of the circle. -/
theorem ballTwistPerm_eq_self {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∉ ballChart φ '' modelCircleᶜ) : ballTwistPerm hinj y = y := by
  by_cases h : y ∈ φ '' coreSet
  · exact if_pos h
  rw [ballTwistPerm_apply hinj h]
  refine ballTwist_eq_self hinj ?_
  rintro ⟨q, hq, rfl⟩
  obtain ⟨x, rfl⟩ := exists_cylinder_eq (p := q)
    (abs_lt_of_sq_lt_sq (by nlinarith [hq.1]) two_pos.le)
    (lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by
      rw [← normSq_eq_norm_sq]
      exact lt_of_le_of_lt hq.2 (by norm_num)))
  exact hy ⟨x, fun hx => h (mem_image_of_mem φ (cylinder_mem_coreSet_iff.2 hx)), rfl⟩

/-- In the chart the bijection turns the points about the axis. -/
theorem ballTwistPerm_ballChart {x : ℂ × ℝ} (hx : x ∉ modelCircle) :
    ballTwistPerm hinj (ballChart φ x) =
      ballChart φ (exp ((turn (‖x.1‖, x.2) - meridianAngle x : ℝ) * I) * x.1, x.2) := by
  rw [ballTwistPerm_apply hinj (ballChart_notMem hinj hx), ballChart, ballChart,
    ballTwist_apply hinj (cube_subset_standardBall (cylinder_mem_cube x)), cylinder_turn,
    exp_turn hx, twistMap]

include hφ hinj hdet in
/-- The bijection is an official Rolfsen twist of order `1`. -/
theorem isRolfsenTwist_ballTwistPerm : IsRolfsenTwist (ballChart φ) 1 (ballTwistPerm hinj) := by
  have hcore := ballChart_image_modelCircle (φ := φ)
  refine ⟨isOpenEmbedding_ballChart hφ hinj hdet, fun y => ballTwistPerm_eq_self hinj, ?_, ?_, turn,
    0, continuousOn_turn, tendsto_turn, fun x hx => ?_⟩
  · rw [hcore]
    exact ContinuousOn.congr (fun p hp =>
      (contDiffAt_ballTwist hφ hinj hdet hp).continuousAt.continuousWithinAt)
      fun p hp => ballTwistPerm_apply hinj hp
  · rw [hcore]
    exact ContinuousOn.congr (fun p hp =>
      (contDiffAt_ballUntwist hφ hinj hdet hp).continuousAt.continuousWithinAt)
      fun p hp => ballTwistPerm_symm_apply hinj hp
  · rw [ballTwistPerm_ballChart hinj hx, Int.cast_one, one_mul]

include hφ hinj hdet in
/-- The inverse of the bijection is an official Rolfsen twist of order `-1`. -/
theorem isRolfsenTwist_ballTwistPerm_symm :
    IsRolfsenTwist (ballChart φ) (-1) (ballTwistPerm hinj).symm := by
  obtain ⟨h1, h2, h3, h4, -⟩ := isRolfsenTwist_ballTwistPerm hφ hinj hdet
  refine ⟨h1, fun y hy => ?_, h4, h3, fun q => -turn q, -0, continuousOn_turn.neg,
    tendsto_turn.neg, fun x hx => ?_⟩
  · rw [Equiv.symm_apply_eq, h2 y hy]
  · set a : ℝ := -turn (‖x.1‖, x.2) - ((-1 : ℤ) : ℝ) * meridianAngle x with ha
    have hn : ‖exp (a * I) * x.1‖ = ‖x.1‖ := by rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
    have hm : meridianAngle (exp (a * I) * x.1, x.2) = meridianAngle x := by
      rw [meridianAngle, meridianAngle, hn]
    have hx' : (exp (a * I) * x.1, x.2) ∉ modelCircle := fun h => hx ⟨hn.symm.trans h.1, h.2⟩
    rw [Equiv.symm_apply_eq, ballTwistPerm_ballChart hinj hx', hm, hn, ← mul_assoc, ← exp_add, ha]
    push_cast
    ring_nf
    rw [exp_zero, one_mul]

include hφ hinj hdet in
/-- **The twist in a ball** is, off its circle, an official Rolfsen twist of order `1`. -/
theorem isRolfsenTwist_ballTwist : ∃ T : EuclideanSpace ℝ (Fin 3) ≃ EuclideanSpace ℝ (Fin 3),
    IsRolfsenTwist (ballChart φ) 1 T ∧ ∀ p ∉ φ '' coreSet, T p = ballTwist φ p :=
  ⟨ballTwistPerm hinj, isRolfsenTwist_ballTwistPerm hφ hinj hdet,
    fun _ => ballTwistPerm_apply hinj⟩

include hφ hinj hdet in
/-- **The inverse twist in a ball** is, off its circle, an official Rolfsen twist of order `-1`. -/
theorem isRolfsenTwist_ballUntwist : ∃ T : EuclideanSpace ℝ (Fin 3) ≃ EuclideanSpace ℝ (Fin 3),
    IsRolfsenTwist (ballChart φ) (-1) T ∧ ∀ p ∉ φ '' coreSet, T p = ballUntwist φ p :=
  ⟨(ballTwistPerm hinj).symm, isRolfsenTwist_ballTwistPerm_symm hφ hinj hdet,
    fun _ => ballTwistPerm_symm_apply hinj⟩

/-- **The twisted knot** arises from the knot by one official full twist along the circle. -/
theorem isTwistedAlong_twistKnot (y : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hy : ∀ t, y 0 t ∉ φ '' coreSet) :
    IsTwistedAlong (ballChart φ) 1 y (twistKnot hφ hinj hdet y hy) := by
  refine ⟨?_, ballTwistPerm hinj, isRolfsenTwist_ballTwistPerm hφ hinj hdet, fun i t => ?_⟩
  · rw [ballChart_image_modelCircle, Set.disjoint_left]
    intro p hp
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    rw [Subsingleton.elim i 0]
    exact hy t
  · rw [Subsingleton.elim i 0, ballTwistPerm_apply hinj (hy t)]
    rfl

end Published3.Links.CrossingTwist
