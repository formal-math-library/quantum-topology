/-
Windows at two opposite half-planes.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.GeneratorRelations

/-!
# Windows at two opposite half-planes

Near the half-plane of the positive reals and near that of the negative reals there are windows in
the thickened annulus between the circles of radii `a + 1` and `a + 2`, given by explicit formulas.

## Main definitions

* `FurtherNotions.AnnularCobordism.levelWindow`, `FurtherNotions.AnnularCobordism.radiusWindow`: the
  windows.
-/

open Set TopologicalSpace Function Manifold Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

/-- A smooth map with a left inverse that is differentiable on its range is a window. -/
theorem IsWindow.of_leftInverse {O : Set (ℂ × ℝ)} {e g : ℂ × ℝ → ℂ × ℝ} (he : ContDiff ℝ ∞ e)
    (hg : ∀ q, DifferentiableAt ℝ g (e q)) (h : LeftInverse g e) (hO : ∀ q, e q ∈ O) :
    IsWindow O e where
  contDiff := he
  injective := h.injective
  bijective_fderiv q := by
    have h1 := ((hg q).hasFDerivAt.comp q (he.differentiable (by simp) q).hasFDerivAt).fderiv
    rw [show g ∘ e = id from funext h, fderiv_id] at h1
    have h2 : Injective (fderiv ℝ e q : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) :=
      LeftInverse.injective (g := fderiv ℝ g (e q)) fun v => (DFunLike.congr_fun h1 v).symm
    exact ⟨h2, LinearMap.injective_iff_surjective.1 h2⟩
  range_subset := by
    rintro _ ⟨q, rfl⟩
    exact hO q

/-! ### Coordinates -/

/-- The first coordinate of a point of the plane, squeezed to the open unit disc. -/
def side (y : ℂ) : ℝ := y.re / √(1 + ‖y‖ ^ 2)

/-- The second coordinate of a point of the plane, squeezed to the open unit disc, is the sine of
half the angle of this point of the unit circle. -/
def twist (y : ℂ) : ℂ := (√(1 + y.re ^ 2) + y.im * Complex.I) ^ 2 / (1 + ‖y‖ ^ 2 : ℝ)

/-- The line, squeezed to the interval from `-1 / 3` to `1 / 3`. -/
def thin (s : ℝ) : ℝ := s / (3 * √(1 + s ^ 2))

/-- The squared norm of a complex number is the sum of the squares of its two parts. -/
theorem norm_sq_eq (y : ℂ) : ‖y‖ ^ 2 = y.re ^ 2 + y.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The square of the squeezed first coordinate. -/
theorem side_sq (y : ℂ) : side y ^ 2 = y.re ^ 2 / (1 + ‖y‖ ^ 2) := by
  rw [side, div_pow, Real.sq_sqrt (by positivity)]

/-- The square of the squeezed line. -/
theorem thin_sq (s : ℝ) : thin s ^ 2 = s ^ 2 / (9 * (1 + s ^ 2)) := by
  rw [thin, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  norm_num

/-- The squeezed first coordinate lies between `-1` and `1`. -/
theorem abs_side_lt (y : ℂ) : |side y| < 1 := by
  rw [← sq_lt_one_iff_abs_lt_one, side_sq, div_lt_one (by positivity), norm_sq_eq]
  linarith [sq_nonneg y.im]

/-- The squeezed line lies between `-1 / 3` and `1 / 3`. -/
theorem abs_thin_lt (s : ℝ) : |thin s| < 1 / 3 := by
  refine abs_lt_of_sq_lt_sq ?_ (by norm_num)
  rw [thin_sq, div_lt_iff₀ (by positivity)]
  linarith

/-- The real part of the point of the unit circle. -/
theorem twist_re (y : ℂ) : (twist y).re = 1 - 2 * y.im ^ 2 / (1 + ‖y‖ ^ 2) := by
  have h1 : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have h2 := Real.sq_sqrt (show 0 ≤ 1 + y.re ^ 2 by positivity)
  rw [twist, Complex.div_ofReal_re, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq h1.ne',
    norm_sq_eq]
  simp [pow_two] at h2 ⊢
  linarith

/-- The imaginary part of the point of the unit circle. -/
theorem twist_im (y : ℂ) : (twist y).im = 2 * √(1 + y.re ^ 2) * y.im / (1 + ‖y‖ ^ 2) := by
  rw [twist, Complex.div_ofReal_im]
  congr 1
  simp [pow_two]
  ring

/-- The values of `twist` lie on the unit circle. -/
theorem norm_twist (y : ℂ) : ‖twist y‖ = 1 := by
  have h1 : 0 < 1 + ‖y‖ ^ 2 := by positivity
  rw [twist, norm_div, norm_pow, Complex.norm_add_mul_I, Complex.norm_real,
    Real.norm_of_nonneg h1.le, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    div_eq_one_iff_eq h1.ne', norm_sq_eq]
  ring

/-- The squeezed first coordinate is a smooth function. -/
theorem contDiff_side : ContDiff ℝ ∞ side :=
  Complex.reCLM.contDiff.div ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun y => by positivity)
    fun y => by positivity

/-- The squeezing of the line is smooth. -/
theorem contDiff_thin : ContDiff ℝ ∞ thin :=
  contDiff_id.div (contDiff_const.mul ((contDiff_const.add (contDiff_id.pow 2)).sqrt
    fun y => by positivity)) fun y => by positivity

/-- The point of the unit circle depends smoothly on the point of the plane. -/
theorem contDiff_twist : ContDiff ℝ ∞ twist := by
  have h1 : ContDiff ℝ ∞ fun y : ℂ => ((√(1 + y.re ^ 2) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_const.add (Complex.reCLM.contDiff.pow 2)).sqrt
      fun y => by positivity)
  have h2 : ContDiff ℝ ∞ fun y : ℂ => ((1 + ‖y‖ ^ 2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_norm_sq ℝ))
  have h3 : twist = fun y : ℂ => (√(1 + y.re ^ 2) + y.im * Complex.I) ^ 2 *
      ((1 + ‖y‖ ^ 2 : ℝ) : ℂ)⁻¹ := funext fun y => div_eq_mul_inv _ _
  rw [h3]
  refine ((h1.add ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul
    contDiff_const)).pow 2).mul (h2.inv fun y => ?_)
  rw [Complex.ofReal_ne_zero]
  positivity

/-- The inverse of the coordinates: the point with the squeezed first coordinate `X` and the tangent
`T` of half the angle. -/
def unsqueeze (X T : ℝ) : ℂ :=
  (√(1 - X ^ 2 * (1 + T ^ 2)))⁻¹ • ((X * √(1 + T ^ 2) : ℝ) + T * Complex.I)

/-- The tangent of half the angle of a point of the plane. -/
def halfTan (z : ℂ) : ℝ := z.im / (‖z‖ + z.re)

/-- The values of `twist` are not `-1`. -/
theorem norm_add_re_twist_pos (y : ℂ) : 0 < 1 + (twist y).re := by
  have h1 : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have h2 : 2 * y.im ^ 2 / (1 + ‖y‖ ^ 2) < 2 := by
    rw [div_lt_iff₀ h1, norm_sq_eq]
    nlinarith [sq_nonneg y.re]
  rw [twist_re]
  linarith

/-- The tangent of half the angle of a positive multiple of `twist y`. -/
theorem halfTan_smul_twist {r : ℝ} (hr : 0 < r) (y : ℂ) :
    halfTan (r • twist y) = y.im / √(1 + y.re ^ 2) := by
  have h1 : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have h2 := Real.sq_sqrt (show 0 ≤ 1 + y.re ^ 2 by positivity)
  have h3 : 0 < √(1 + y.re ^ 2) := by positivity
  have h4 := norm_add_re_twist_pos y
  rw [halfTan, norm_smul, norm_twist, mul_one, Real.norm_of_nonneg hr.le, Complex.smul_im,
    Complex.smul_re, smul_eq_mul, smul_eq_mul, ← mul_one_add, mul_div_mul_left _ _ hr.ne',
    div_eq_div_iff h4.ne' h3.ne', twist_im, twist_re]
  field_simp
  rw [norm_sq_eq]
  linear_combination (2 * y.im) * h2

/-- The expression under the root in `unsqueeze`, at the squeezed coordinates of a point of the
plane. -/
theorem one_sub_side (y : ℂ) : 1 - side y ^ 2 * (1 + (y.im / √(1 + y.re ^ 2)) ^ 2) =
    (1 + y.re ^ 2)⁻¹ := by
  have h1 : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have h2 : 0 < 1 + y.re ^ 2 := by positivity
  rw [side_sq, div_pow, Real.sq_sqrt h2.le, norm_sq_eq]
  rw [norm_sq_eq] at h1
  field_simp
  ring

/-- A point of the plane is recovered from its squeezed first coordinate and the tangent of half its
angle. -/
theorem unsqueeze_side (y : ℂ) : unsqueeze (side y) (y.im / √(1 + y.re ^ 2)) = y := by
  have h1 : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have h2 : 0 < 1 + y.re ^ 2 := by positivity
  have h3 : √(1 + (y.im / √(1 + y.re ^ 2)) ^ 2) = √(1 + ‖y‖ ^ 2) / √(1 + y.re ^ 2) := by
    rw [← Real.sqrt_div h1.le, div_pow, Real.sq_sqrt h2.le, norm_sq_eq]
    congr 1
    field_simp
    ring
  have h4 : 0 < √(1 + y.re ^ 2) := by positivity
  have h5 : 0 < √(1 + ‖y‖ ^ 2) := by positivity
  rw [unsqueeze, one_sub_side, h3, Real.sqrt_inv, inv_inv]
  apply Complex.ext
  · simp [side]
    field_simp
  · simp
    field_simp

/-- The tangent of half the angle is smooth off the negative half-axis and the origin. -/
theorem contDiffAt_halfTan {z : ℂ} (hz : z ≠ 0) (hz' : ‖z‖ + z.re ≠ 0) :
    ContDiffAt ℝ ∞ halfTan z :=
  Complex.imCLM.contDiff.contDiffAt.div
    ((contDiffAt_id.norm ℝ hz).add Complex.reCLM.contDiff.contDiffAt) hz'

/-- The inverse of the coordinates is smooth. -/
theorem contDiffAt_unsqueeze {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X T : E → ℝ}
    {q : E} (hX : ContDiffAt ℝ ∞ X q) (hT : ContDiffAt ℝ ∞ T q)
    (h : 0 < 1 - X q ^ 2 * (1 + T q ^ 2)) : ContDiffAt ℝ ∞ (fun q => unsqueeze (X q) (T q)) q := by
  have h1 : ContDiffAt ℝ ∞ (fun q => 1 + T q ^ 2) q := contDiffAt_const.add (hT.pow 2)
  have h2 : ContDiffAt ℝ ∞ (fun q => 1 - X q ^ 2 * (1 + T q ^ 2)) q :=
    contDiffAt_const.sub ((hX.pow 2).mul h1)
  exact ((h2.sqrt h.ne').inv (Real.sqrt_pos.2 h).ne').smul
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp q (hX.mul (h1.sqrt (by positivity)))).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp q hT).mul contDiffAt_const))

/-- The inverse of the squeezed line. -/
def unthin (s : ℝ) : ℝ := 3 * s / √(1 - 9 * s ^ 2)

/-- The expression under the root in `unthin`, at a squeezed number. -/
theorem one_sub_thin (s : ℝ) : 1 - 9 * thin s ^ 2 = (1 + s ^ 2)⁻¹ := by
  have h1 : 0 < 1 + s ^ 2 := by positivity
  rw [thin_sq]
  field_simp
  ring

/-- A number is recovered from the squeezed one. -/
theorem unthin_thin (s : ℝ) : unthin (thin s) = s := by
  have h1 : 0 < √(1 + s ^ 2) := by positivity
  rw [unthin, one_sub_thin, Real.sqrt_inv, div_inv_eq_mul, thin]
  field_simp

/-- The inverse of the squeezed line is smooth where the number under its root is positive. -/
theorem contDiffAt_unthin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : E → ℝ}
    {q : E} (hs : ContDiffAt ℝ ∞ s q) (h : 0 < 1 - 9 * s q ^ 2) :
    ContDiffAt ℝ ∞ (fun q => unthin (s q)) q :=
  (contDiffAt_const.mul hs).div
    ((contDiffAt_const.sub (contDiffAt_const.mul (hs.pow 2))).sqrt h.ne') (Real.sqrt_pos.2 h).ne'

/-! ### The windows -/

/-- The window at the half-plane of the positive reals, in which the third coordinate is the
level. -/
def levelWindow (a : ℕ) (q : ℂ × ℝ) : ℂ × ℝ :=
  ((a + 3 / 2 + side q.1 / 4) • twist q.1, 1 / 2 + thin q.2 / 2)

/-- The window at the half-plane of the negative reals, in which the third coordinate is the
radius. -/
def radiusWindow (a : ℕ) (q : ℂ × ℝ) : ℂ × ℝ :=
  (-((a + 3 / 2 + thin q.2 / 2) • twist q.1), 1 / 2 + side q.1 / 4)

/-- The radii at a distance less than `1` from the middle of the two strands are positive. -/
theorem radius_pos (a : ℕ) {x : ℝ} (hx : |x| < 1) : 0 < a + 3 / 2 + x := by
  have := (abs_lt.1 hx).1
  have h : (0 : ℝ) ≤ a := a.cast_nonneg
  linarith

/-- The window at the positive reals is a window in the slab over the annulus. -/
theorem isWindow_levelWindow (a : ℕ) : IsWindow (slab annulus) (levelWindow a) := by
  have hr : ∀ q : ℂ × ℝ, 0 < a + 3 / 2 + side q.1 / 4 := fun q => radius_pos a (by
    have := abs_side_lt q.1
    rw [abs_div, Nat.abs_ofNat]
    linarith)
  have hn : ∀ q, ‖(levelWindow a q).1‖ = a + 3 / 2 + side q.1 / 4 := fun q => by
    rw [levelWindow, norm_smul, norm_twist, mul_one, Real.norm_of_nonneg (hr q).le]
  have hz : ∀ q, (levelWindow a q).1 ≠ 0 := fun q => norm_pos_iff.1 (hn q ▸ hr q)
  have hX : ∀ q, 4 * (‖(levelWindow a q).1‖ - (a + 3 / 2)) = side q.1 := fun q => by
    rw [hn]
    ring
  have hT : ∀ q, halfTan (levelWindow a q).1 = q.1.im / √(1 + q.1.re ^ 2) := fun q =>
    halfTan_smul_twist (hr q) q.1
  have hs : ∀ q, 2 * (levelWindow a q).2 - 1 = thin q.2 := fun q => by
    show 2 * (1 / 2 + thin q.2 / 2) - 1 = _
    ring
  refine IsWindow.of_leftInverse (g := fun p => (unsqueeze (4 * (‖p.1‖ - (a + 3 / 2)))
    (halfTan p.1), unthin (2 * p.2 - 1))) ?_ (fun q => ?_) (fun q => ?_) fun q => ⟨hz q, ?_⟩
  · exact ((contDiff_const.add ((contDiff_side.comp contDiff_fst).div_const _)).smul
      (contDiff_twist.comp contDiff_fst)).prodMk
        (contDiff_const.add ((contDiff_thin.comp contDiff_snd).div_const _))
  · have h1 : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => 4 * (‖p.1‖ - (a + 3 / 2))) (levelWindow a q) :=
      contDiffAt_const.mul ((contDiffAt_fst.norm ℝ (hz q)).sub contDiffAt_const)
    have h2 : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => halfTan p.1) (levelWindow a q) := by
      refine (contDiffAt_halfTan (hz q) ?_).comp (levelWindow a q) contDiffAt_fst
      rw [hn, levelWindow, Complex.smul_re, smul_eq_mul, ← mul_one_add]
      exact (mul_pos (hr q) (norm_add_re_twist_pos q.1)).ne'
    have h3 : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => 2 * p.2 - 1) (levelWindow a q) :=
      (contDiffAt_const.mul contDiffAt_snd).sub contDiffAt_const
    refine ((contDiffAt_unsqueeze h1 h2 ?_).prodMk (contDiffAt_unthin h3 ?_)).differentiableAt
      (by simp)
    · rw [hX, hT, one_sub_side]
      positivity
    · rw [hs, one_sub_thin]
      positivity
  · refine Prod.ext ?_ ?_
    · show unsqueeze _ _ = q.1
      rw [hX, hT, unsqueeze_side]
    · show unthin _ = q.2
      rw [hs, unthin_thin]
  · have := abs_lt.1 (abs_thin_lt q.2)
    constructor <;> show _ < _ <;> simp only [levelWindow] <;> linarith

/-- The window at the negative reals is a window in the slab over the annulus. -/
theorem isWindow_radiusWindow (a : ℕ) : IsWindow (slab annulus) (radiusWindow a) := by
  have hr : ∀ q : ℂ × ℝ, 0 < a + 3 / 2 + thin q.2 / 2 := fun q => radius_pos a (by
    have := abs_thin_lt q.2
    rw [abs_div, Nat.abs_ofNat]
    linarith)
  have hn : ∀ q, ‖(radiusWindow a q).1‖ = a + 3 / 2 + thin q.2 / 2 := fun q => by
    rw [radiusWindow, norm_neg, norm_smul, norm_twist, mul_one, Real.norm_of_nonneg (hr q).le]
  have hz : ∀ q, (radiusWindow a q).1 ≠ 0 := fun q => norm_pos_iff.1 (hn q ▸ hr q)
  have hX : ∀ q, 4 * (radiusWindow a q).2 - 2 = side q.1 := fun q => by
    show 4 * (1 / 2 + side q.1 / 4) - 2 = _
    ring
  have hT : ∀ q, halfTan (-(radiusWindow a q).1) = q.1.im / √(1 + q.1.re ^ 2) := fun q => by
    rw [radiusWindow, neg_neg, halfTan_smul_twist (hr q)]
  have hs : ∀ q, 2 * (‖(radiusWindow a q).1‖ - (a + 3 / 2)) = thin q.2 := fun q => by
    rw [hn]
    ring
  refine IsWindow.of_leftInverse (g := fun p => (unsqueeze (4 * p.2 - 2) (halfTan (-p.1)),
    unthin (2 * (‖p.1‖ - (a + 3 / 2))))) ?_ (fun q => ?_) (fun q => ?_) fun q => ⟨hz q, ?_⟩
  · exact ((contDiff_const.add ((contDiff_thin.comp contDiff_snd).div_const _)).smul
      (contDiff_twist.comp contDiff_fst)).neg.prodMk
        (contDiff_const.add ((contDiff_side.comp contDiff_fst).div_const _))
  · have h1 : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => 4 * p.2 - 2) (radiusWindow a q) :=
      (contDiffAt_const.mul contDiffAt_snd).sub contDiffAt_const
    have h2 : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => halfTan (-p.1)) (radiusWindow a q) := by
      refine (contDiffAt_halfTan (neg_ne_zero.2 (hz q)) ?_).comp (radiusWindow a q)
        contDiffAt_fst.neg
      rw [norm_neg, hn, radiusWindow, neg_neg, Complex.smul_re, smul_eq_mul, ← mul_one_add]
      exact (mul_pos (hr q) (norm_add_re_twist_pos q.1)).ne'
    have h3 : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => 2 * (‖p.1‖ - (a + 3 / 2))) (radiusWindow a q) :=
      contDiffAt_const.mul ((contDiffAt_fst.norm ℝ (hz q)).sub contDiffAt_const)
    refine ((contDiffAt_unsqueeze h1 h2 ?_).prodMk (contDiffAt_unthin h3 ?_)).differentiableAt
      (by simp)
    · rw [hX, hT, one_sub_side]
      positivity
    · rw [hs, one_sub_thin]
      positivity
  · refine Prod.ext ?_ ?_
    · show unsqueeze _ _ = q.1
      rw [hX, hT, unsqueeze_side]
    · show unthin _ = q.2
      rw [hs, unthin_thin]
  · have := abs_lt.1 (abs_side_lt q.1)
    constructor <;> show _ < _ <;> simp only [radiusWindow] <;> linarith

/-! ### The range of the windows -/

/-- Between `-1 / 3` and `1 / 3` every number is the squeezed one of its inverse. -/
theorem thin_unthin {s : ℝ} (h : 9 * s ^ 2 < 1) : thin (unthin s) = s := by
  have h1 : 0 < 1 - 9 * s ^ 2 := by linarith
  have h2 : 1 + unthin s ^ 2 = (1 - 9 * s ^ 2)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [unthin, div_pow, Real.sq_sqrt h1.le, add_mul, div_mul_cancel₀ _ h1.ne']
    ring
  have h3 : √(1 - 9 * s ^ 2) ≠ 0 := (Real.sqrt_pos.2 h1).ne'
  rw [thin, h2, Real.sqrt_inv, unthin, div_div, ← mul_assoc, mul_right_comm, mul_inv_cancel₀ h3,
    one_mul, mul_div_cancel_left₀ s three_ne_zero]

/-- A number and a point of the unit circle are the squeezed coordinates of a point of the plane,
provided that the number is small enough for the angle. -/
theorem exists_side_twist {X : ℝ} {u : ℂ} (hu : ‖u‖ = 1) (h : 2 * X ^ 2 < 1 + u.re) :
    ∃ y, side y = X ∧ twist y = u := by
  have hp : 0 < 1 + u.re := by linarith [sq_nonneg X]
  have hu' : u.re ^ 2 + u.im ^ 2 = 1 := by rw [← norm_sq_eq, hu, one_pow]
  set T := u.im / (1 + u.re) with hT
  have hT2 : 1 + T ^ 2 = 2 / (1 + u.re) := by
    rw [hT]
    field_simp
    linarith
  have hD : 0 < 1 - X ^ 2 * (1 + T ^ 2) := by
    rw [hT2, sub_pos, mul_div_assoc', div_lt_one hp]
    linarith
  have h1 : 0 < √(1 - X ^ 2 * (1 + T ^ 2)) := Real.sqrt_pos.2 hD
  have h2 : 0 < √(1 + T ^ 2) := by positivity
  have hre : (unsqueeze X T).re = X * √(1 + T ^ 2) / √(1 - X ^ 2 * (1 + T ^ 2)) := by
    simp [unsqueeze]
    ring
  have him : (unsqueeze X T).im = T / √(1 - X ^ 2 * (1 + T ^ 2)) := by
    simp [unsqueeze]
    ring
  have hre2 : (unsqueeze X T).re ^ 2 = X ^ 2 * (1 + T ^ 2) / (1 - X ^ 2 * (1 + T ^ 2)) := by
    rw [hre, div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hD.le]
  have him2 : (unsqueeze X T).im ^ 2 = T ^ 2 / (1 - X ^ 2 * (1 + T ^ 2)) := by
    rw [him, div_pow, Real.sq_sqrt hD.le]
  have hn : 1 + ‖unsqueeze X T‖ ^ 2 = (1 + T ^ 2) / (1 - X ^ 2 * (1 + T ^ 2)) := by
    rw [norm_sq_eq, hre2, him2]
    field_simp
    ring
  have hr : 1 + (unsqueeze X T).re ^ 2 = (1 - X ^ 2 * (1 + T ^ 2))⁻¹ := by
    rw [hre2]
    field_simp
    ring
  refine ⟨unsqueeze X T, ?_, Complex.ext ?_ ?_⟩
  · rw [side, hn, Real.sqrt_div (by positivity), hre]
    field_simp
  · rw [twist_re, hn, him2]
    have : 1 + T ^ 2 ≠ 0 := by positivity
    field_simp
    rw [hT]
    field_simp
    nlinarith
  · have h3 : 1 + T ^ 2 ≠ 0 := by positivity
    have h4 : √(1 - X ^ 2 * (1 + T ^ 2)) ^ 2 = 1 - X ^ 2 * (1 + T ^ 2) := Real.sq_sqrt hD.le
    have h5 : (twist (unsqueeze X T)).im = 2 * T / (1 + T ^ 2) := by
      rw [twist_im, hn, hr, him, Real.sqrt_inv]
      generalize √(1 - X ^ 2 * (1 + T ^ 2)) = r at h1 h4
      rw [← h4]
      field_simp
    rw [h5, hT2, hT]
    field_simp

end FurtherNotions.AnnularCobordism
