/-
The round unknot with a framing that turns with the height, and its parallel copies.
-/
import Canon.Knot.FramedPushoff
import Canon.Lemmas.Knot.Framed
import Canon.Lemmas.Kontsevich.MorseLinks
import Canon.Lemmas.Kontsevich.ShearIntegral

/-!
# The round unknot with a framing that turns with the height

The unit circle `s ↦ (cos s, 0, sin s)` of the vertical plane `y = 0` is framed by the horizontal
unit vectors `(cos (b + a t), sin (b + a t), 0)`, where `t = sin s` is the height of the point.
Its parallel copy at the distance `ε` is the circle sheared by the horizontal vector
`ε e^{i (b + a t)}` at the height `t`. Both curves have the same height function, so the levels,
the pairs of points at a level and the forms `d log (z - z')` along them are explicit.

* `Kontsevich.shearField`, `Kontsevich.shearCurve`: the framing and the parallel copy.
* `Kontsevich.shearRound`: the framed knot.
* `Kontsevich.pushLevel`, `Kontsevich.pushPair`, `Kontsevich.pushSign`, `Kontsevich.pushForm`,
  `Kontsevich.pushWeight`: the regular levels of two curves, the pairs of points at a level, the
  sign of a point, the form of a pair and its weight in the preliminary framed integral.
* `Kontsevich.pushLevel_shear_iff`, `Kontsevich.pushPair_shear_iff`, `Kontsevich.pushForm_shear_*`,
  `Kontsevich.pushWeight_shear_*`: their values on the circle and its copy.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Kontsevich

open Complex (I)

/-- The horizontal unit vector `(cos (b + a t), sin (b + a t), 0)` at the point of parameter `s`
of the round circle, where `t = sin s` is the height of the point. -/
def shearField (a b s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (b + a * Real.sin s), Real.sin (b + a * Real.sin s), 0]

/-- The round circle with each point moved by `ε` times the vector of `shearField`. -/
def shearCurve (a b ε s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos s + ε * Real.cos (b + a * Real.sin s), ε * Real.sin (b + a * Real.sin s),
    Real.sin s]

/-- The height of a point of the sheared circle is the sine of the parameter. -/
theorem shearCurve_apply_two (a b ε s : ℝ) : shearCurve a b ε s 2 = Real.sin s := rfl

/-- The field `shearField` is smooth. -/
theorem contDiff_shearField (a b : ℝ) : ContDiff ℝ ∞ (shearField a b) := by
  have h : ContDiff ℝ ∞ fun s : ℝ => b + a * Real.sin s :=
    contDiff_const.add (contDiff_const.mul Real.contDiff_sin)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos.comp h
  · exact Real.contDiff_sin.comp h
  · exact contDiff_const

/-- The field `shearField` has period `2π`. -/
theorem periodic_shearField (a b : ℝ) : Function.Periodic (shearField a b) (2 * Real.pi) := by
  intro s
  simp only [shearField, Real.sin_add_two_pi]

/-- The vectors of the field `shearField` have length one. -/
theorem norm_shearField (a b s : ℝ) : ‖shearField a b s‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [shearField, Real.norm_eq_abs, sq_abs]
  have h := Real.cos_sq_add_sin_sq (b + a * Real.sin s)
  show Real.cos (b + a * Real.sin s) ^ 2 + Real.sin (b + a * Real.sin s) ^ 2 + (0 : ℝ) ^ 2 = 1
  rw [h]
  norm_num

/-- The field `shearField` is nowhere tangent to the round circle, provided its vectors at the
highest and at the lowest point do not lie in the plane of the circle. -/
theorem shearField_not_tangent {a b : ℝ} (h₁ : Real.sin (b + a) ≠ 0) (h₂ : Real.sin (b - a) ≠ 0)
    (s c : ℝ) : shearField a b s ≠ c • deriv roundCurve s := by
  rw [(hasDerivAt_roundCurve s).deriv]
  intro h
  have e0 : Real.cos (b + a * Real.sin s) = c * -Real.sin s := congrFun (congrArg WithLp.ofLp h) 0
  have e1 : Real.sin (b + a * Real.sin s) = c * 0 := congrFun (congrArg WithLp.ofLp h) 1
  have e2 : (0 : ℝ) = c * Real.cos s := congrFun (congrArg WithLp.ofLp h) 2
  rw [mul_zero] at e1
  have hcs := Real.cos_sq_add_sin_sq (b + a * Real.sin s)
  rw [e1] at hcs
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at e0
    rw [e0] at hcs
    norm_num at hcs
  have hcos : Real.cos s = 0 := by
    rcases mul_eq_zero.1 e2.symm with h' | h'
    · exact absurd h' hc
    · exact h'
  have hss := Real.sin_sq_add_cos_sq s
  rw [hcos] at hss
  have hs : Real.sin s = 1 ∨ Real.sin s = -1 := by
    have : (Real.sin s - 1) * (Real.sin s + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h' | h'
    · left
      linarith
    · right
      linarith
  rcases hs with hs | hs
  · rw [hs, mul_one] at e1
    exact h₁ e1
  · rw [hs, mul_neg_one, ← sub_eq_add_neg] at e1
    exact h₂ e1

/-- The round unknot framed by the field `shearField`. -/
def shearRound (a b : ℝ) (h₁ : Real.sin (b + a) ≠ 0) (h₂ : Real.sin (b - a) ≠ 0) :
    Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.FramedLink.withFraming roundUnknot (fun _ => shearField a b)
    (fun _ => contDiff_shearField a b) (fun _ => periodic_shearField a b)
    (fun _ s c => shearField_not_tangent h₁ h₂ s c)

/-- The knot underlying `shearRound` is the round circle. -/
theorem shearRound_toFun (a b : ℝ) (h₁ : Real.sin (b + a) ≠ 0) (h₂ : Real.sin (b - a) ≠ 0) :
    (shearRound a b h₁ h₂).toFun 0 = roundCurve := rfl

/-- The parallel copy of the framed knot `shearRound` at the distance `ε` is `shearCurve`. -/
theorem shiftPoint_shearRound (a b : ℝ) (h₁ : Real.sin (b + a) ≠ 0) (h₂ : Real.sin (b - a) ≠ 0)
    (ε : ℝ) : (shearRound a b h₁ h₂).shiftPoint ε = shearCurve a b ε := by
  funext s
  show roundCurve s + (ε / ‖shearField a b s‖) • shearField a b s = shearCurve a b ε s
  rw [norm_shearField, div_one]
  ext i
  fin_cases i <;> simp [roundCurve, shearField, shearCurve]

/-! ### Levels, pairs, signs and forms of two curves -/

/-- The height `t` is a regular level of the two curves `γ` and `γ'`: it lies strictly between
the least and the greatest height on them, and no point of either curve at this height is a
critical point of the height. -/
def pushLevel (γ γ' : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : Prop :=
  ((∃ s, γ s 2 < t ∨ γ' s 2 < t) ∧ ∃ s, t < γ s 2 ∨ t < γ' s 2) ∧
    ∀ s, (γ s 2 = t → deriv (fun u => γ u 2) s ≠ 0) ∧
      (γ' s 2 = t → deriv (fun u => γ' u 2) s ≠ 0)

/-- The parameters in `[0, 2π)` of a point of `γ` and a point of `γ'` at the height `t`. -/
def pushPair (γ γ' : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) (q : ℝ × ℝ) : Prop :=
  (0 ≤ q.1 ∧ q.1 < 2 * Real.pi) ∧ (0 ≤ q.2 ∧ q.2 < 2 * Real.pi) ∧ γ q.1 2 = t ∧ γ' q.2 2 = t

/-- The sign of a point of a curve: `-1` where the height decreases, `1` elsewhere. -/
def pushSign (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : ℂ :=
  if deriv (fun u => γ u 2) s < 0 then -1 else 1

/-- The complex coordinate of a point of a curve. -/
def pushPlanar (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : ℂ :=
  ⟨γ s 0, γ s 1⟩

/-- The derivative of the complex coordinate with respect to the height along a curve. -/
def pushSlope (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : ℂ :=
  deriv (pushPlanar γ) s / deriv (fun u => γ u 2) s

/-- The coefficient of `dt` in `(dz - dz') / (z - z')` for a point of `γ` and a point of `γ'`. -/
def pushForm (γ γ' : ℝ → EuclideanSpace ℝ (Fin 3)) (q : ℝ × ℝ) : ℂ :=
  (pushSlope γ q.1 - pushSlope γ' q.2) / (pushPlanar γ q.1 - pushPlanar γ' q.2)

/-- The weight of a pair in the preliminary framed integral: the two signs times the form. -/
def pushWeight (γ γ' : ℝ → EuclideanSpace ℝ (Fin 3)) (q : ℝ × ℝ) : ℂ :=
  pushSign γ q.1 * pushSign γ' q.2 * pushForm γ γ' q

/-- The regular levels of the round circle and its sheared copy are the heights strictly between
`-1` and `1`. -/
theorem pushLevel_shear_iff (a b ε t : ℝ) :
    pushLevel roundCurve (shearCurve a b ε) t ↔ -1 < t ∧ t < 1 := by
  have hfun : (fun u => roundCurve u 2) = Real.sin := rfl
  have hfun' : (fun u => shearCurve a b ε u 2) = Real.sin := rfl
  unfold pushLevel
  rw [hfun, hfun']
  simp only [roundCurve_apply_two, shearCurve_apply_two, or_self, and_self, Real.deriv_sin]
  constructor
  · rintro ⟨⟨⟨s, hs⟩, ⟨s', hs'⟩⟩, -⟩
    exact ⟨lt_of_le_of_lt (Real.neg_one_le_sin s) hs, lt_of_lt_of_le hs' (Real.sin_le_one s')⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨⟨-(Real.pi / 2), ?_⟩, ⟨Real.pi / 2, ?_⟩⟩, ?_⟩
    · rw [Real.sin_neg, Real.sin_pi_div_two]
      exact h1
    · rw [Real.sin_pi_div_two]
      exact h2
    · intro s hs hc
      have := Real.sin_sq_add_cos_sq s
      rw [hs, hc] at this
      nlinarith

/-- At a regular level the pairs of a point of the round circle and a point of its sheared copy
consist of one of the two points of the circle and one of the two points of the copy. -/
theorem pushPair_shear_iff (a b ε : ℝ) {t : ℝ} (h : -1 < t ∧ t < 1) (q : ℝ × ℝ) :
    pushPair roundCurve (shearCurve a b ε) t q ↔
      (q.1 = upFoot t ∨ q.1 = downFoot t) ∧ (q.2 = upFoot t ∨ q.2 = downFoot t) := by
  unfold pushPair
  simp only [roundCurve_apply_two, shearCurve_apply_two]
  constructor
  · rintro ⟨⟨h0, h2⟩, ⟨h0', h2'⟩, hs, hs'⟩
    exact ⟨eq_upFoot_or_eq_downFoot h0 h2 hs, eq_upFoot_or_eq_downFoot h0' h2' hs'⟩
  · have hu : (0 ≤ upFoot t ∧ upFoot t < 2 * Real.pi) ∧ Real.sin (upFoot t) = t :=
      ⟨⟨upFoot_nonneg h.1, upFoot_lt_two_pi h.2⟩, sin_upFoot h.1.le h.2.le⟩
    have hd : (0 ≤ downFoot t ∧ downFoot t < 2 * Real.pi) ∧ Real.sin (downFoot t) = t :=
      ⟨⟨(downFoot_pos h.2).le, downFoot_lt_two_pi h.1⟩, sin_downFoot h.1.le h.2.le⟩
    rintro ⟨h1 | h1, h2 | h2⟩ <;> rw [h1, h2]
    · exact ⟨hu.1, hu.1, hu.2, hu.2⟩
    · exact ⟨hu.1, hd.1, hu.2, hd.2⟩
    · exact ⟨hd.1, hu.1, hd.2, hu.2⟩
    · exact ⟨hd.1, hd.1, hd.2, hd.2⟩

/-- A curve whose height is the sine of the parameter runs upwards at the rising point of a
level and downwards at the falling point. -/
theorem pushSign_of_height {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ∀ u, γ u 2 = Real.sin u)
    {t : ℝ} (h1 : -1 < t) (h2 : t < 1) :
    pushSign γ (upFoot t) = 1 ∧ pushSign γ (downFoot t) = -1 := by
  have hfun : (fun u => γ u 2) = Real.sin := funext hγ
  unfold pushSign
  rw [hfun, Real.deriv_sin, cos_upFoot, cos_downFoot,
    if_neg (not_lt.2 (halfChord_pos h1 h2).le), if_pos (neg_lt_zero.2 (halfChord_pos h1 h2))]
  exact ⟨rfl, rfl⟩

/-- The complex coordinate of a point of the round circle is the cosine of the parameter. -/
theorem pushPlanar_roundCurve : pushPlanar roundCurve = fun s => ((Real.cos s : ℝ) : ℂ) := by
  funext s
  apply Complex.ext
  · rw [Complex.ofReal_re]
    rfl
  · rw [Complex.ofReal_im]
    rfl

/-- The complex coordinate of a point of the sheared circle: that of the point of the round circle
moved by the vector `shearChord` of its height. -/
theorem pushPlanar_shearCurve (a b ε : ℝ) :
    pushPlanar (shearCurve a b ε) =
      fun s => ((Real.cos s : ℝ) : ℂ) + shearChord a b ε (Real.sin s) := by
  funext s
  unfold shearChord
  apply Complex.ext
  · rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    rfl
  · rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
      zero_add]
    rfl

/-- The slope `dz / dt` of the round circle. -/
theorem pushSlope_roundCurve (s : ℝ) :
    pushSlope roundCurve s = ((-Real.sin s : ℝ) : ℂ) / ((Real.cos s : ℝ) : ℂ) := by
  have hfun : (fun u => roundCurve u 2) = Real.sin := rfl
  unfold pushSlope
  rw [hfun, Real.deriv_sin, pushPlanar_roundCurve, ((Real.hasDerivAt_cos s).ofReal_comp).deriv]

/-- The slope `dz / dt` of the sheared circle. -/
theorem pushSlope_shearCurve (a b ε s : ℝ) :
    pushSlope (shearCurve a b ε) s =
      (((-Real.sin s : ℝ) : ℂ) +
        ((Real.cos s : ℝ) : ℂ) * (a * I * shearChord a b ε (Real.sin s))) /
          ((Real.cos s : ℝ) : ℂ) := by
  have hfun : (fun u => shearCurve a b ε u 2) = Real.sin := rfl
  have hd : HasDerivAt (fun u : ℝ => ((Real.cos u : ℝ) : ℂ) + shearChord a b ε (Real.sin u))
      (((-Real.sin s : ℝ) : ℂ) +
        ((Real.cos s : ℝ) : ℂ) * (a * I * shearChord a b ε (Real.sin s))) s := by
    have h1 := (Real.hasDerivAt_cos s).ofReal_comp
    have h2 := (hasDerivAt_shearChord a b ε (Real.sin s)).scomp s (Real.hasDerivAt_sin s)
    have h3 := h1.add h2
    rw [Complex.real_smul] at h3
    exact h3
  unfold pushSlope
  rw [hfun, Real.deriv_sin, pushPlanar_shearCurve, hd.deriv]

/-- The horizontal vector `shearChord` is not zero when `ε` is not. -/
theorem shearChord_ne_zero (a b : ℝ) {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) : shearChord a b ε t ≠ 0 := by
  unfold shearChord
  exact mul_ne_zero (by exact_mod_cast hε) (Complex.exp_ne_zero _)

/-- The form of the pair of the two rising points of a level. -/
theorem pushForm_shear_up_up (a b : ℝ) {ε : ℝ} (hε : ε ≠ 0) {t : ℝ} (h1 : -1 < t) (h2 : t < 1) :
    pushForm roundCurve (shearCurve a b ε) (upFoot t, upFoot t) = a * I := by
  have hr : (halfChord t : ℂ) ≠ 0 := by exact_mod_cast (halfChord_pos h1 h2).ne'
  have hw := shearChord_ne_zero a b hε t
  unfold pushForm
  rw [pushSlope_roundCurve, pushSlope_shearCurve, pushPlanar_roundCurve, pushPlanar_shearCurve]
  simp only [cos_upFoot, sin_upFoot h1.le h2.le]
  rw [div_eq_iff (by rw [sub_add_cancel_left]; exact neg_ne_zero.2 hw)]
  field_simp
  ring

/-- The form of the pair of the two falling points of a level. -/
theorem pushForm_shear_down_down (a b : ℝ) {ε : ℝ} (hε : ε ≠ 0) {t : ℝ} (h1 : -1 < t)
    (h2 : t < 1) :
    pushForm roundCurve (shearCurve a b ε) (downFoot t, downFoot t) = a * I := by
  have hr : (halfChord t : ℂ) ≠ 0 := by exact_mod_cast (halfChord_pos h1 h2).ne'
  have hw := shearChord_ne_zero a b hε t
  unfold pushForm
  rw [pushSlope_roundCurve, pushSlope_shearCurve, pushPlanar_roundCurve, pushPlanar_shearCurve]
  simp only [cos_downFoot, sin_downFoot h1.le h2.le]
  rw [div_eq_iff (by rw [sub_add_cancel_left]; exact neg_ne_zero.2 hw)]
  push_cast
  field_simp
  ring

/-- The form of the pair of the rising point of the circle and the falling point of the copy. -/
theorem pushForm_shear_up_down (a b ε : ℝ) {t : ℝ} (h1 : -1 < t) (h2 : t < 1) :
    pushForm roundCurve (shearCurve a b ε) (upFoot t, downFoot t) = shearCross a b ε 1 t := by
  have hr : (halfChord t : ℂ) ≠ 0 := by exact_mod_cast (halfChord_pos h1 h2).ne'
  unfold pushForm shearCross
  rw [pushSlope_roundCurve, pushSlope_shearCurve, pushPlanar_roundCurve, pushPlanar_shearCurve]
  simp only [cos_upFoot, cos_downFoot, sin_upFoot h1.le h2.le, sin_downFoot h1.le h2.le]
  push_cast
  congr 1
  · field_simp
    ring
  · ring

/-- The form of the pair of the falling point of the circle and the rising point of the copy. -/
theorem pushForm_shear_down_up (a b ε : ℝ) {t : ℝ} (h1 : -1 < t) (h2 : t < 1) :
    pushForm roundCurve (shearCurve a b ε) (downFoot t, upFoot t) = shearCross a b ε (-1) t := by
  have hr : (halfChord t : ℂ) ≠ 0 := by exact_mod_cast (halfChord_pos h1 h2).ne'
  unfold pushForm shearCross
  rw [pushSlope_roundCurve, pushSlope_shearCurve, pushPlanar_roundCurve, pushPlanar_shearCurve]
  simp only [cos_upFoot, cos_downFoot, sin_upFoot h1.le h2.le, sin_downFoot h1.le h2.le]
  push_cast
  congr 1
  · field_simp
    ring
  · ring

/-- The weight of the pair of the two rising points of a level. -/
theorem pushWeight_shear_up_up (a b : ℝ) {ε : ℝ} (hε : ε ≠ 0) {t : ℝ} (h1 : -1 < t)
    (h2 : t < 1) : pushWeight roundCurve (shearCurve a b ε) (upFoot t, upFoot t) = a * I := by
  unfold pushWeight
  rw [(pushSign_of_height roundCurve_apply_two h1 h2).1,
    (pushSign_of_height (shearCurve_apply_two a b ε) h1 h2).1, pushForm_shear_up_up a b hε h1 h2]
  ring

/-- The weight of the pair of the two falling points of a level. -/
theorem pushWeight_shear_down_down (a b : ℝ) {ε : ℝ} (hε : ε ≠ 0) {t : ℝ} (h1 : -1 < t)
    (h2 : t < 1) :
    pushWeight roundCurve (shearCurve a b ε) (downFoot t, downFoot t) = a * I := by
  unfold pushWeight
  rw [(pushSign_of_height roundCurve_apply_two h1 h2).2,
    (pushSign_of_height (shearCurve_apply_two a b ε) h1 h2).2,
    pushForm_shear_down_down a b hε h1 h2]
  ring

/-- The weight of the pair of the rising point of the circle and the falling point of the copy. -/
theorem pushWeight_shear_up_down (a b ε : ℝ) {t : ℝ} (h1 : -1 < t) (h2 : t < 1) :
    pushWeight roundCurve (shearCurve a b ε) (upFoot t, downFoot t) =
      -shearCross a b ε 1 t := by
  unfold pushWeight
  rw [(pushSign_of_height roundCurve_apply_two h1 h2).1,
    (pushSign_of_height (shearCurve_apply_two a b ε) h1 h2).2, pushForm_shear_up_down a b ε h1 h2]
  ring

/-- The weight of the pair of the falling point of the circle and the rising point of the copy. -/
theorem pushWeight_shear_down_up (a b ε : ℝ) {t : ℝ} (h1 : -1 < t) (h2 : t < 1) :
    pushWeight roundCurve (shearCurve a b ε) (downFoot t, upFoot t) =
      -shearCross a b ε (-1) t := by
  unfold pushWeight
  rw [(pushSign_of_height roundCurve_apply_two h1 h2).2,
    (pushSign_of_height (shearCurve_apply_two a b ε) h1 h2).1, pushForm_shear_down_up a b ε h1 h2]
  ring

/-! ### Two framings of the round unknot -/

/-- The round unknot with the horizontal framing `(cos (π t / 4), sin (π t / 4), 0)` at the
height `t`: along each half of the circle the vector of the framing makes a quarter turn from
the lowest to the highest point. -/
def quarterRound : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
  shearRound (Real.pi / 4) 0
    (by
      rw [zero_add, Real.sin_pi_div_four]
      positivity)
    (by
      rw [zero_sub, Real.sin_neg, Real.sin_pi_div_four]
      exact neg_ne_zero.2 (by positivity))

/-- The round unknot with the constant framing `(0, 1, 0)`, perpendicular to its plane. -/
def flatRound : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
  shearRound 0 (Real.pi / 2)
    (by
      rw [add_zero, Real.sin_pi_div_two]
      exact one_ne_zero)
    (by
      rw [sub_zero, Real.sin_pi_div_two]
      exact one_ne_zero)

/-- The parallel copy of `quarterRound` at the distance `ε`. -/
theorem shiftPoint_quarterRound (ε : ℝ) :
    quarterRound.shiftPoint ε = shearCurve (Real.pi / 4) 0 ε :=
  shiftPoint_shearRound _ _ _ _ ε

/-- The parallel copy of `flatRound` at the distance `ε`. -/
theorem shiftPoint_flatRound (ε : ℝ) : flatRound.shiftPoint ε = shearCurve 0 (Real.pi / 2) ε :=
  shiftPoint_shearRound _ _ _ _ ε

end Kontsevich

end
