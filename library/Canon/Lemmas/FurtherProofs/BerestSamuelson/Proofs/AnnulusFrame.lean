/-
Frames across the annulus between a plat and an outline.
-/
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.PlatAnnulus

/-!
# Frames across the annulus between a plat and an outline

The curves between the plat and the outline run across the segments of the annulus, and the framing
of the outline points to the same side of them. So they are framed circles with every vector field
between the two.

## Main results

* `Canon.PlatModel.isSpaceKnot_sheetMap`: the framed circles of the annulus.
-/

open scoped Manifold ContDiff
open Set Function Real

noncomputable section

namespace Canon.PlatModel

open Canon.Skein

variable {a b c s t v : ℝ}

/-! ### The annulus meets its segments transversely -/

/-- The direction of the segments of the annulus. -/
def sheetAway (c s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, 199 / 200 * roundedSign s - armWidth s, sheetDrop c s]

/-- The annulus, over the line. -/
def sheetMap (x : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  sheetPoint (cos (2 * π * x.1)) (sin (2 * π * x.1)) x.2

theorem contDiff_sheetMap : ContDiff ℝ ∞ sheetMap := by
  have h1 := contDiff_sheetX
  have h2 := contDiff_armWidth
  have h3 := contDiff_roundedSign
  have h4 := contDiff_sheetAngle
  have h5 := contDiff_outerSign
  have h6 := contDiff_armAngle
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · show ContDiff ℝ ∞ fun x : ℝ × ℝ => sheetX _
    fun_prop
  · show ContDiff ℝ ∞ fun x : ℝ × ℝ => sheetY _ _
    unfold sheetY
    fun_prop
  · show ContDiff ℝ ∞ fun x : ℝ × ℝ => _ - (1 - x.2) * sheetDrop _ _
    unfold sheetDrop
    fun_prop

theorem hasDerivAt_cos_sin (t : ℝ) :
    HasDerivAt (fun t => cos (2 * π * t)) (-sin (2 * π * t) * (2 * π)) t ∧
      HasDerivAt (fun t => sin (2 * π * t)) (cos (2 * π * t) * (2 * π)) t := by
  have hl : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  exact ⟨hl.cos, hl.sin⟩

theorem deriv_sheetMap_apply (v t : ℝ) (i : Fin 3) :
    deriv (fun t => sheetMap (t, v)) t i = deriv (fun t => sheetMap (t, v) i) t := by
  have hd := ((contDiff_sheetMap.comp (f := fun t : ℝ => (t, v)) (by fun_prop)).differentiable
    (by simp) t).hasDerivAt
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hd).deriv.symm

/-- The slope of the annulus along the axis. -/
theorem deriv_sheetMap_one (v t : ℝ) : deriv (fun t => sheetMap (t, v)) t 1 =
    ((1 - v) * deriv armWidth (sin (2 * π * t)) +
      v * (199 / 200 * deriv roundedSign (sin (2 * π * t)))) * (cos (2 * π * t) * (2 * π)) := by
  have h := (hasDerivAt_cos_sin t).2
  have h1 := (contDiff_armWidth.differentiable (by simp) (sin (2 * π * t))).hasDerivAt.comp t h
  have h2 := (contDiff_roundedSign.differentiable (by simp) (sin (2 * π * t))).hasDerivAt.comp t h
  rw [deriv_sheetMap_apply]
  refine ((h1.const_mul (1 - v)).add ((h2.const_mul (199 / 200)).const_mul v)).deriv.trans ?_
  ring

/-- The slope of the annulus along the height. -/
theorem deriv_sheetMap_two (v t : ℝ) : deriv (fun t => sheetMap (t, v)) t 2 =
    2 * π * (-sin (2 * π * t) * (cos (sheetAngle (cos (2 * π * t))) *
        deriv sheetAngle (cos (2 * π * t)) * (1 - (1 - v) * outerSign (cos (2 * π * t)) ^ 2) -
        (1 - v) * 2 * outerSign (cos (2 * π * t)) * deriv outerSign (cos (2 * π * t)) *
          (cos (armAngle (sin (2 * π * t))) + sin (sheetAngle (cos (2 * π * t))))) +
      (1 - v) * outerSign (cos (2 * π * t)) ^ 2 * deriv armAngle (sin (2 * π * t)) *
        cos (2 * π * t) * sin (armAngle (sin (2 * π * t)))) := by
  obtain ⟨hc, hs⟩ := hasDerivAt_cos_sin t
  have h1 := ((contDiff_sheetAngle.differentiable (by simp)
    (cos (2 * π * t))).hasDerivAt.comp t hc).sin
  have h2 := ((contDiff_outerSign.differentiable (by simp)
    (cos (2 * π * t))).hasDerivAt.comp t hc).fun_pow 2
  have h3 := ((contDiff_armAngle.differentiable (by simp)
    (sin (2 * π * t))).hasDerivAt.comp t hs).cos
  rw [deriv_sheetMap_apply]
  refine (h1.sub ((h2.mul (h3.fun_add h1)).const_mul (1 - v))).deriv.trans ?_
  simp only [comp_apply]
  ring

/-- The slope of the annulus across the caps at their highest points. -/
theorem deriv_sheetMap_zero (v : ℝ) {t : ℝ} (h : cos (sheetAngle (cos (2 * π * t))) = 0) :
    deriv (fun t => sheetMap (t, v)) t 0 =
      verticalStretch (sin (sheetAngle (cos (2 * π * t)))) * sin (sheetAngle (cos (2 * π * t))) *
        (deriv sheetAngle (cos (2 * π * t)) * (sin (2 * π * t) * (2 * π))) := by
  have h1 := (contDiff_sheetAngle.differentiable (by simp) (cos (2 * π * t))).hasDerivAt.comp t
    (hasDerivAt_cos_sin t).1
  have h2 := ((contDiff_verticalStretch.differentiable (by simp) _).hasDerivAt.comp t h1.sin).mul
    h1.cos
  rw [deriv_sheetMap_apply]
  refine h2.deriv.trans ?_
  simp only [comp_apply, h, mul_zero, zero_add]
  ring

theorem deriv_sheetAngle_pos (h : |c| < 4 / 5) : 0 < deriv sheetAngle c := by
  obtain ⟨m, hm, -, hm1⟩ := exists_hasDerivAt_roundedSign c
  rw [show deriv sheetAngle c = ((π + 1 / 5) - 1 / 32) / 2 * m from
    ((hm.const_mul _).const_add _).deriv]
  exact mul_pos (by linarith [pi_gt_three]) (hm1 h)

theorem deriv_armAngle_pos (h : |s| < 4 / 5) : 0 < deriv armAngle s := by
  obtain ⟨m, hm, -, hm1⟩ := exists_hasDerivAt_roundedSign s
  rw [show deriv armAngle s = 34 / 25 * m from (hm.const_mul _).deriv]
  exact mul_pos (by norm_num) (hm1 h)

theorem deriv_armWidth_zero_pos : 0 < deriv armWidth 0 := by
  have h0 : armAngle 0 = 0 := by rw [armAngle, roundedSign_zero, mul_zero]
  have h1 := (contDiff_armAngle.differentiable (by simp) 0).hasDerivAt
  have h2 := ((contDiff_verticalStretch.differentiable (by simp) _).hasDerivAt.comp 0 h1.cos).mul
    h1.sin
  rw [show deriv armWidth 0 = _ from h2.deriv]
  simp only [comp_apply, h0, sin_zero, mul_zero, cos_zero, one_mul, zero_add]
  exact mul_pos (verticalStretch_pos 1) (deriv_armAngle_pos (by norm_num))

/-- The framing of the outline before the plane diffeomorphism. -/
def sheetNormal (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ straighten (axialPoint (rectangleAngle (1 / 32) t) 1 (rectangleSide t))
    (rectangleNormal (1 / 32) t)

theorem sheetNormal_eq (t : ℝ) : sheetNormal t =
    !₂[outerSign (cos (2 * π * t)) * (deriv verticalStretch (sin (sheetAngle (cos (2 * π * t)))) *
      cos (sheetAngle (cos (2 * π * t))) ^ 2 - verticalStretch
        (sin (sheetAngle (cos (2 * π * t)))) * sin (sheetAngle (cos (2 * π * t)))),
      outerSign (sin (2 * π * t)),
      outerSign (cos (2 * π * t)) * cos (sheetAngle (cos (2 * π * t)))] := by
  have h : rectangleAngle (1 / 32) t = sheetAngle (cos (2 * π * t)) := rfl
  rw [sheetNormal, fderiv_straighten_apply, rectangleNormal, h]
  ext i
  fin_cases i <;> simp [axialPoint]
  ring

/-- A vector between the normal of the outline, for `a = 0`, and the direction from the outline to
the plat, for `b = 0`. -/
def sheetFrame (a b t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  b • sheetNormal t - a • sheetAway (cos (2 * π * t)) (sin (2 * π * t))

/-- The coordinate of the frame along the axis. -/
def frameY (a b s : ℝ) : ℝ := b * outerSign s + a * (armWidth s - 199 / 200 * roundedSign s)

theorem sheetFrame_one (a b t : ℝ) : sheetFrame a b t 1 = frameY a b (sin (2 * π * t)) := by
  rw [sheetFrame, sheetNormal_eq, frameY]
  simp [sheetAway]
  ring

theorem sheetFrame_two (a b t : ℝ) : sheetFrame a b t 2 =
    b * (outerSign (cos (2 * π * t)) * cos (sheetAngle (cos (2 * π * t)))) -
      a * sheetDrop (cos (2 * π * t)) (sin (2 * π * t)) := by
  rw [sheetFrame, sheetNormal_eq]
  simp [sheetAway]

theorem frameY_neg (a b s : ℝ) : frameY a b (-s) = -frameY a b s := by
  rw [frameY, frameY, outerSign_neg, armWidth_neg, roundedSign_neg]
  ring

theorem frameY_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < s) : 0 ≤ frameY a b s :=
  add_nonneg (mul_nonneg hb (nonneg_of_mul_nonneg_right (mul_outerSign_nonneg s) hs))
    (mul_nonneg ha (sub_pos.2 (lt_armWidth hs)).le)

theorem frameY_pos (ha : 0 < a) (hb : 0 ≤ b) (hs : 0 < s) : 0 < frameY a b s :=
  add_pos_of_nonneg_of_pos (mul_nonneg hb (nonneg_of_mul_nonneg_right (mul_outerSign_nonneg s) hs))
    (mul_pos ha (sub_pos.2 (lt_armWidth hs)))

theorem frameY_ne_zero (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) (hs : 3 / 5 < |s|) :
    frameY a b s ≠ 0 := by
  have key : ∀ {s}, 3 / 5 < s → 0 < frameY a b s := fun {s} h => by
    have h1 : 0 < outerSign s :=
      (pos_iff_pos_of_mul_pos (mul_outerSign_pos (lt_abs.2 (.inl h)))).1 (by linarith)
    have h2 := sub_pos.2 (lt_armWidth (s := s) (by linarith))
    rw [frameY]
    rcases ha.eq_or_lt with h3 | h3
    · rw [← h3, zero_mul, add_zero]
      exact mul_pos (by linarith) h1
    · positivity
  rcases lt_abs.1 hs with h | h
  · exact (key h).ne'
  · have := key h
    rw [frameY_neg] at this
    exact fun h => by linarith

/-- Over the caps the annulus is transverse to the frames. -/
theorem independent_sheetFrame_of_abs_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    (h : |cos (2 * π * t)| ≤ 3 / 5) :
    LinearIndependent ℝ ![deriv (fun t => sheetMap (t, v)) t, sheetFrame a b t] := by
  have hcs := cos_sq_add_sin_sq (2 * π * t)
  have e0 := deriv_sheetMap_zero v (t := t)
  have e2 := deriv_sheetMap_two v t
  have w0 : sheetFrame a b t 0 = 0 := by
    rw [sheetFrame, sheetNormal_eq, outerSign_of_abs_le h]
    simp [sheetAway]
  have w1 := sheetFrame_one a b t
  have w2 := sheetFrame_two a b t
  rw [outerSign_of_abs_le h] at e2 w2
  rw [sheetDrop_of_abs_le h] at w2
  generalize cos (2 * π * t) = c at *
  generalize sin (2 * π * t) = s at *
  have hs : 3 / 5 < |s| := by
    by_contra! h'
    nlinarith [sq_abs c, sq_abs s, abs_nonneg c, abs_nonneg s]
  have hs0 : s ≠ 0 := fun h' => by
    rw [h', abs_zero] at hs
    norm_num at hs
  have h1 := frameY_ne_zero ha hb hab hs
  have h2 := (deriv_sheetAngle_pos (c := c) (by linarith)).ne'
  have h3 := pi_pos.ne'
  by_cases h4 : cos (sheetAngle c) = 0
  · refine linearIndependent_pair_of_minor 0 1 ?_
    have h5 : sin (sheetAngle c) ≠ 0 := fun h' => by
      have := sin_sq_add_cos_sq (sheetAngle c)
      rw [h', h4] at this
      norm_num at this
    have h6 := (verticalStretch_pos (sin (sheetAngle c))).ne'
    rw [w0, mul_zero, sub_zero, e0 h4, w1]
    positivity
  · refine linearIndependent_pair_of_minor 2 1 ?_
    rw [w2, e2, w1]
    simp [h1, h2, h3, h4, hs0]

/-- Along its vertical parts the annulus is transverse to the frames. -/
theorem independent_sheetFrame_of_lt (hv : v ∈ Icc (0 : ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a ∨ 0 < v ∧ 0 < b) (h : 3 / 5 < |cos (2 * π * t)|) :
    LinearIndependent ℝ ![deriv (fun t => sheetMap (t, v)) t, sheetFrame a b t] := by
  refine linearIndependent_pair_of_minor 1 2 ?_
  have hcs := cos_sq_add_sin_sq (2 * π * t)
  rw [deriv_sheetMap_one, deriv_sheetMap_two, sheetFrame_one, sheetFrame_two]
  generalize cos (2 * π * t) = c at *
  generalize sin (2 * π * t) = s at *
  have hs1 : |s| < 4 / 5 := by
    by_contra! h'
    nlinarith [sq_abs c, sq_abs s, abs_nonneg c, abs_nonneg s]
  have hc0 : c * cos (sheetAngle c) < 0 := by
    rcases lt_abs.1 h with h | h
    · exact mul_neg_of_pos_of_neg (by linarith) (cos_sheetAngle_of_lt h)
    · exact mul_neg_of_neg_of_pos (by linarith) (cos_sheetAngle_of_lt_neg (by linarith))
  have ho := mul_outerSign_pos h
  have hc2 : 0 < c ^ 2 := by nlinarith [sq_abs c, abs_nonneg c]
  have ho2 : 0 < outerSign c ^ 2 := by
    have := mul_pos ho ho
    by_contra! h'
    nlinarith
  have hCZ : 0 < cos (armAngle s) + sin (sheetAngle c) := by
    linarith [lt_cos_armAngle s, sin_sheetAngle_ge c]
  have hv1 : 0 ≤ 1 - v := sub_nonneg.2 hv.2
  -- the height of the frame
  have hW : b * (outerSign c * cos (sheetAngle c)) - a * sheetDrop c s < 0 := by
    have h1 : outerSign c * cos (sheetAngle c) < 0 := by
      by_contra! h'
      nlinarith [mul_neg_of_pos_of_neg ho hc0, mul_nonneg hc2.le h']
    have h2 : 0 < sheetDrop c s := mul_pos ho2 hCZ
    rcases ha.eq_or_lt with h3 | h3
    · rw [← h3] at hab ⊢
      nlinarith [(hab.resolve_left (lt_irrefl 0)).2]
    · nlinarith [mul_pos h3 h2, mul_nonneg hb (neg_nonneg.2 h1.le)]
  generalize b * (outerSign c * cos (sheetAngle c)) - a * sheetDrop c s = w at *
  -- the slopes
  obtain ⟨A, hA, hA0⟩ : ∃ A, A = -(c * cos (sheetAngle c)) * deriv sheetAngle c *
      (1 - (1 - v) * outerSign c ^ 2) + (1 - v) * 2 * (c * outerSign c) * deriv outerSign c *
        (cos (armAngle s) + sin (sheetAngle c)) ∧ 0 ≤ A := by
    refine ⟨_, rfl, ?_⟩
    have h1 : 0 ≤ deriv sheetAngle c := monotone_sheetAngle.deriv_nonneg
    have h2 : 0 ≤ deriv outerSign c := monotone_outerSign.deriv_nonneg
    have h3 : 0 ≤ 1 - (1 - v) * outerSign c ^ 2 := by nlinarith [outerSign_sq_le_one c, hv.1]
    have h4 := neg_pos.2 hc0
    positivity
  obtain ⟨B, hB, hB0, hB1⟩ : ∃ B, B = (1 - v) * outerSign c ^ 2 * deriv armAngle s * c ^ 2 ∧
      0 ≤ B ∧ (v = 0 → 0 < B) := by
    have h1 := deriv_armAngle_pos hs1
    refine ⟨_, rfl, by positivity, fun h2 => ?_⟩
    rw [h2, sub_zero, one_mul]
    positivity
  intro h0
  have h1 : c ^ 2 * ((1 - v) * deriv armWidth s + v * (199 / 200 * deriv roundedSign s)) * w =
      (s * A + B * sin (armAngle s)) * frameY a b s := by
    refine mul_left_cancel₀ two_pi_pos.ne' ?_
    rw [hA, hB]
    linear_combination c * h0
  have key : ∀ {x : ℝ}, 0 < x → 0 ≤ (x * A + B * sin (armAngle x)) * frameY a b x ∧
      (0 < a → 0 < B → 0 < (x * A + B * sin (armAngle x)) * frameY a b x) := fun {x} hx => by
    have h2 : 0 < sin (armAngle x) := sin_pos_of_pos_of_lt_pi
      (mul_pos (by norm_num) (roundedSign_pos hx))
      (by linarith [(armAngle_mem hx.le).2, pi_gt_three])
    exact ⟨mul_nonneg (by positivity) (frameY_nonneg ha hb hx), fun h3 h4 =>
      mul_pos (by positivity) (frameY_pos h3 hb hx)⟩
  have hneg : (-s * A + B * sin (armAngle (-s))) * frameY a b (-s) =
      (s * A + B * sin (armAngle s)) * frameY a b s := by
    rw [armAngle_neg, sin_neg, frameY_neg]
    ring
  have hw0 : 0 ≤ deriv armWidth s := monotone_armWidth.deriv_nonneg
  have hr0 : 0 < deriv roundedSign s := by
    obtain ⟨m, hm, -, hm1⟩ := exists_hasDerivAt_roundedSign s
    rw [hm.deriv]
    exact hm1 hs1
  have h2 : 0 ≤ (s * A + B * sin (armAngle s)) * frameY a b s := by
    rcases lt_trichotomy s 0 with h | rfl | h
    · exact hneg ▸ (key (neg_pos.2 h)).1
    · rw [armAngle, roundedSign_zero]
      simp
    · exact (key h).1
  have h3 : c ^ 2 * ((1 - v) * deriv armWidth s + v * (199 / 200 * deriv roundedSign s)) * w ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc2.le (add_nonneg (mul_nonneg hv1 hw0)
      (mul_nonneg hv.1 (by positivity)))) hW.le
  have hv0 : v = 0 := by
    by_contra h'
    have h3 : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm h')
    have h4 : 0 < c ^ 2 * ((1 - v) * deriv armWidth s + v * (199 / 200 * deriv roundedSign s)) := by
      positivity
    nlinarith [mul_neg_of_pos_of_neg h4 hW]
  have ha0 : 0 < a := hab.resolve_right fun h' => by linarith [h'.1]
  rcases lt_trichotomy s 0 with h | rfl | h
  · exact ((hneg ▸ h1 ▸ h3).trans_lt ((key (neg_pos.2 h)).2 ha0 (hB1 hv0))).false
  · have h4 : 0 < c ^ 2 * deriv armWidth 0 := mul_pos hc2 deriv_armWidth_zero_pos
    rw [← h1, hv0] at h2
    nlinarith [mul_neg_of_pos_of_neg h4 hW]
  · exact ((h1 ▸ h3).trans_lt ((key h).2 ha0 (hB1 hv0))).false

theorem sheetMap_add_one (t v : ℝ) : sheetMap (t + 1, v) = sheetMap (t, v) := by
  simp only [sheetMap, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]

theorem exists_int_of_sheetMap_eq (hv : v ∈ Icc (0 : ℝ) 1) (h : sheetMap (s, v) = sheetMap (t, v)) :
    ∃ k : ℤ, t = s + k := by
  obtain ⟨h1, h2⟩ := sheetPoint_injective hv (cos_sq_add_sin_sq _) (cos_sq_add_sin_sq _) h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj h1.symm h2.symm)
  refine ⟨k, ?_⟩
  rw [← mul_sub, mul_right_inj' two_pi_pos.ne'] at hk
  linarith

theorem contDiff_sheetFrame : ContDiff ℝ ∞ fun x : (ℝ × ℝ) × ℝ => sheetFrame x.1.1 x.1.2 x.2 := by
  have h1 : ContDiff ℝ ∞ sheetNormal := ((straighten.contDiff.fderiv_right (by simp)).comp
    (contDiff_rectangle.1.comp (f := fun t : ℝ => (1 / 32, t)) (by fun_prop))).clm_apply
      (contDiff_rectangle.2.comp (f := fun t : ℝ => (1 / 32, t)) (by fun_prop))
  have h2 : ContDiff ℝ ∞ fun t => sheetAway (cos (2 * π * t)) (sin (2 * π * t)) := by
    have h3 := contDiff_armWidth
    have h4 := contDiff_roundedSign
    have h5 := contDiff_outerSign
    have h6 := contDiff_armAngle
    have h7 := contDiff_sheetAngle
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [sheetAway, sheetDrop] <;> fun_prop
  exact ((contDiff_snd.comp contDiff_fst).smul (h1.comp contDiff_snd)).sub
    ((contDiff_fst.comp contDiff_fst).smul (h2.comp contDiff_snd))

/-- **The framed circles of the annulus.** -/
theorem isSpaceKnot_sheetMap (hv : v ∈ Icc (0 : ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a ∨ 0 < v ∧ 0 < b) :
    IsSpaceKnot (fun t => sheetMap (t, v)) (sheetFrame a b) where
  smooth := contDiff_sheetMap.comp (by fun_prop)
  smooth_framing := contDiff_sheetFrame.comp (f := fun t => ((a, b), t)) (by fun_prop)
  periodic t := ⟨sheetMap_add_one t v, by
    simp only [sheetFrame, sheetNormal_eq, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]⟩
  injective _ _ := exists_int_of_sheetMap_eq hv
  independent t := by
    rcases le_or_gt |cos (2 * π * t)| (3 / 5) with h | h
    · refine independent_sheetFrame_of_abs_le ha hb ?_ h
      rcases hab with h | ⟨-, h⟩ <;> linarith
    · exact independent_sheetFrame_of_lt hv ha hb hab h

end Canon.PlatModel

end
