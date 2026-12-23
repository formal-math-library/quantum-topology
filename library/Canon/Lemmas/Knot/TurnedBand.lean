/-
A band with one full turn about the unit circle, to the right or to the left.
-/
import Canon.Lemmas.Geometry.RoundCircle
import Canon.Topology.Knot.LinkingNumber

/-!
# A band with one full turn

The band `(z, u) ↦ (e^{c re z} z, -s c im z)` of `ℂ × ℝ`, where `c = (2 u - 1) / 4`, has the unit
circle as its core and makes one full turn about it.  The flat unit disc meets its edge in one
point, so its self-linking number is `1` for `0 < s` and `-1` for `s < 0`.

## Main definitions and results

* `KnottedBand.turned`: the band.
* `KnottedBand.isSelfLinkingNumber_turned_of_pos`, `KnottedBand.isSelfLinkingNumber_turned_of_neg`:
  its self-linking number.
-/

open Function Set Metric Real ParametrizedKnot
open scoped ContDiff

noncomputable section

namespace KnottedBand

/-- The squares of the coordinates of a point of the unit circle add up to `1`. -/
theorem circle_re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  rw [sq, sq, ← Complex.normSq_apply, Circle.normSq_coe]

/-- The distance of the level `u` of the band from its core. -/
def turnedWidth (u : ℝ) : ℝ := (2 * u - 1) / 4

/-- The map of the band. -/
def turnedMap (s : ℝ) (p : Circle × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.exp (turnedWidth p.2 * (p.1 : ℂ).re) * (p.1 : ℂ).re,
    Real.exp (turnedWidth p.2 * (p.1 : ℂ).re) * (p.1 : ℂ).im,
    -(s * (turnedWidth p.2 * (p.1 : ℂ).im))]

theorem turnedMap_exp (s t u : ℝ) : turnedMap s (Circle.exp t, u) =
    !₂[Real.exp (turnedWidth u * cos t) * cos t, Real.exp (turnedWidth u * cos t) * sin t,
      -(s * (turnedWidth u * sin t))] := by
  simp only [turnedMap, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem turnedMap_injective {s : ℝ} (hs : s ≠ 0) : Injective (turnedMap s) := by
  rintro ⟨z, u⟩ ⟨z', u'⟩ h
  have h0 : Real.exp (turnedWidth u * (z : ℂ).re) * (z : ℂ).re =
    Real.exp (turnedWidth u' * (z' : ℂ).re) * (z' : ℂ).re := congrArg (· 0) h
  have h1 : Real.exp (turnedWidth u * (z : ℂ).re) * (z : ℂ).im =
    Real.exp (turnedWidth u' * (z' : ℂ).re) * (z' : ℂ).im := congrArg (· 1) h
  have h2 : -(s * (turnedWidth u * (z : ℂ).im)) = -(s * (turnedWidth u' * (z' : ℂ).im)) :=
    congrArg (· 2) h
  have hz := circle_re_sq_add_im_sq z
  have hz' := circle_re_sq_add_im_sq z'
  have hE := Real.exp_pos (turnedWidth u * (z : ℂ).re)
  have hE' := Real.exp_pos (turnedWidth u' * (z' : ℂ).re)
  have hsq : Real.exp (turnedWidth u * (z : ℂ).re) ^ 2 =
      Real.exp (turnedWidth u' * (z' : ℂ).re) ^ 2 := by
    linear_combination (Real.exp (turnedWidth u * (z : ℂ).re) * (z : ℂ).re +
      Real.exp (turnedWidth u' * (z' : ℂ).re) * (z' : ℂ).re) * h0 +
      (Real.exp (turnedWidth u * (z : ℂ).re) * (z : ℂ).im +
        Real.exp (turnedWidth u' * (z' : ℂ).re) * (z' : ℂ).im) * h1 -
      Real.exp (turnedWidth u * (z : ℂ).re) ^ 2 * hz +
      Real.exp (turnedWidth u' * (z' : ℂ).re) ^ 2 * hz'
  have hee := (pow_left_inj₀ hE.le hE'.le two_ne_zero).1 hsq
  rw [hee] at h0 h1
  obtain rfl : z = z' :=
    Circle.ext (Complex.ext (mul_left_cancel₀ hE'.ne' h0) (mul_left_cancel₀ hE'.ne' h1))
  have h3 := Real.exp_injective hee
  have h4 := mul_left_cancel₀ hs (neg_injective h2)
  have h5 : turnedWidth u = turnedWidth u' := by
    linear_combination (z : ℂ).re * h3 + (z : ℂ).im * h4 - (turnedWidth u - turnedWidth u') * hz
  unfold turnedWidth at h5
  exact Prod.ext rfl (by linarith)

theorem hasDerivAt_turnedMap_left (s t u : ℝ) :
    HasDerivAt (fun t => turnedMap s (Circle.exp t, u))
      !₂[Real.exp (turnedWidth u * cos t) * (turnedWidth u * -sin t) * cos t +
          Real.exp (turnedWidth u * cos t) * -sin t,
        Real.exp (turnedWidth u * cos t) * (turnedWidth u * -sin t) * sin t +
          Real.exp (turnedWidth u * cos t) * cos t,
        -(s * (turnedWidth u * cos t))] t := by
  have hE := ((hasDerivAt_cos t).const_mul (turnedWidth u)).exp
  simp only [turnedMap_exp]
  exact EuclideanSurface.hasDerivAt_vec3 (hE.mul (hasDerivAt_cos t)) (hE.mul (hasDerivAt_sin t))
    (((hasDerivAt_sin t).const_mul (turnedWidth u)).const_mul s).neg

theorem hasDerivAt_turnedMap_right (s t u : ℝ) :
    HasDerivAt (fun u => turnedMap s (Circle.exp t, u))
      !₂[Real.exp (turnedWidth u * cos t) * (1 / 2 * cos t) * cos t,
        Real.exp (turnedWidth u * cos t) * (1 / 2 * cos t) * sin t, -(s * (1 / 2 * sin t))] u := by
  have hw : HasDerivAt turnedWidth (1 / 2) u :=
    ((((hasDerivAt_id' u).const_mul 2).sub_const 1).div_const 4).congr_deriv (by norm_num)
  have hE := (hw.mul_const (cos t)).exp
  simp only [turnedMap_exp]
  exact EuclideanSurface.hasDerivAt_vec3 (hE.mul_const (cos t)) (hE.mul_const (sin t))
    ((hw.mul_const (sin t)).const_mul s).neg

/-- The band with one full turn about the unit circle. -/
def turned (s : ℝ) (hs : s ≠ 0) : KnottedBand where
  toFun := turnedMap s
  contDiff' := by
    simp only [turnedMap_exp, turnedWidth]
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp <;> fun_prop
  injOn' := (turnedMap_injective hs).injOn
  linearIndependent' t u _ := by
    rw [(hasDerivAt_turnedMap_left s t u).deriv, (hasDerivAt_turnedMap_right s t u).deriv,
      LinearIndependent.pair_iff]
    intro a b hab
    have E0 := congrArg (· 0) hab; have E1 := congrArg (· 1) hab; have E2 := congrArg (· 2) hab
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at E0 E1 E2
    simp only [Matrix.cons_val] at E0 E1 E2
    have hsc := sin_sq_add_cos_sq t
    have hE := Real.exp_pos (turnedWidth u * cos t)
    have ha : a * Real.exp (turnedWidth u * cos t) = 0 := by
      linear_combination (-sin t) * E0 + cos t * E1 - a * Real.exp (turnedWidth u * cos t) * hsc
    have ha0 := (mul_eq_zero.1 ha).resolve_right hE.ne'
    subst ha0
    have hb1 : b * cos t = 0 := by
      have : b * cos t * Real.exp (turnedWidth u * cos t) = 0 := by
        linear_combination 2 * cos t * E0 + 2 * sin t * E1 -
          b * cos t * Real.exp (turnedWidth u * cos t) * hsc
      exact (mul_eq_zero.1 this).resolve_right hE.ne'
    have hb2 : b * sin t = 0 := by
      have : b * sin t * s = 0 := by linear_combination -2 * E2
      exact (mul_eq_zero.1 this).resolve_right hs
    exact ⟨rfl, by linear_combination cos t * hb1 + sin t * hb2 - b * hsc⟩

variable {s : ℝ} (hs : s ≠ 0)

/-- The inclusion of the plane in space. -/
def planeInclusion : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Complex.reCLM.smulRight !₂[1, 0, 0] + Complex.imCLM.smulRight !₂[0, 1, 0]

theorem planeInclusion_apply (w : ℂ) : planeInclusion w = !₂[w.re, w.im, 0] := by
  ext i
  fin_cases i <;> simp [planeInclusion]

/-- The flat unit disc spans the core of the band. -/
def turnedDisk : (turned s hs).core.SpanningDisk where
  toFun := planeInclusion
  contDiff' := planeInclusion.contDiff
  injective_fderiv' w _ a b h := by
    rw [ContinuousLinearMap.fderiv, planeInclusion_apply, planeInclusion_apply] at h
    exact Complex.ext (congrArg (· 0) h) (congrArg (· 1) h)
  boundary' z := by
    show planeInclusion z = turnedMap s (z, 1 / 2)
    rw [planeInclusion_apply, turnedMap, turnedWidth]
    norm_num

/-- The vertical velocity of the edge of the band. -/
theorem velocity_pushoff_turned (t : ℝ) :
    (turned s hs).pushoff.velocity t 2 = -(s / 4 * cos t) := by
  have h : (turned s hs).pushoff.velocity t = deriv (fun t => turnedMap s (Circle.exp t, 1)) t :=
    rfl
  rw [h, (hasDerivAt_turnedMap_left s t 1).deriv]
  simp [turnedWidth]
  ring

/-- The edge of the band meets the flat unit disc only where it passes `-1`. -/
theorem eq_neg_one_of_mem_disk {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) {z : Circle}
    (h : (turnedDisk hs).toFun w = (turned s hs).pushoff z) :
    (z : ℂ).re = -1 ∧ (z : ℂ).im = 0 ∧ w = ((-Real.exp (-(1 / 4)) : ℝ) : ℂ) := by
  have h' : planeInclusion w = turnedMap s (z, 1) := h
  rw [planeInclusion_apply] at h'
  have h0 := congrArg (· 0) h'; have h1 := congrArg (· 1) h'; have h2 := congrArg (· 2) h'
  simp [turnedMap, turnedWidth, hs] at h0 h1 h2
  have him : (z : ℂ).im = 0 := h2.resolve_left (by norm_num)
  have hsq : ((z : ℂ).re - 1) * ((z : ℂ).re + 1) = 0 := by
    linear_combination circle_re_sq_add_im_sq z - (z : ℂ).im * him
  have hre : (z : ℂ).re = -1 := by
    rcases mul_eq_zero.1 hsq with h3 | h3
    · exfalso
      have h3 : (z : ℂ).re = 1 := by linarith
      have h4 : (1 : ℝ) < Real.exp ((2 - 1) / 4 * (z : ℂ).re) := by
        rw [h3]
        exact Real.one_lt_exp_iff.2 (by norm_num)
      have := (abs_le.1 ((Complex.abs_re_le_norm w).trans (by simpa using hw))).2
      rw [h0, h3] at this
      rw [h3] at h4
      linarith
    · linarith
  refine ⟨hre, him, Complex.ext ?_ ?_⟩
  · rw [h0, hre, Complex.ofReal_re]
    norm_num
  · rw [h1, him, Complex.ofReal_im, mul_zero]

/-- The edge of the band passes `-1` inside the flat unit disc. -/
theorem turnedDisk_eq_pushoff :
    (turnedDisk hs).toFun ((-Real.exp (-(1 / 4)) : ℝ) : ℂ) =
      (turned s hs).pushoff (Circle.exp π) := by
  show planeInclusion _ = turnedMap s (Circle.exp π, 1)
  rw [planeInclusion_apply, turnedMap_exp, Complex.ofReal_re, Complex.ofReal_im, cos_pi, sin_pi]
  norm_num [turnedWidth]

theorem intersections_turned : (turnedDisk hs).intersections (turned s hs).pushoff =
    {((-Real.exp (-(1 / 4)) : ℝ) : ℂ)} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨?_, Circle.exp π, ?_⟩, ?_⟩
  · rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by norm_num)
  · exact (turnedDisk_eq_pushoff hs).symm
  · rintro w ⟨hw, z, hz⟩
    exact (eq_neg_one_of_mem_disk hs hw hz.symm).2.2

/-- Where the edge of the band meets the flat unit disc, its vertical velocity is `s / 4`. -/
theorem frameDet_turned {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) {t : ℝ}
    (h : (turnedDisk hs).toFun w = (turned s hs).pushoff (Circle.exp t)) :
    (turnedDisk hs).frameDet (turned s hs).pushoff w t = s / 4 := by
  have h1 := (eq_neg_one_of_mem_disk hs hw h).1
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h1
  have h2 : (turnedDisk hs).frameDet (turned s hs).pushoff w t =
      (turned s hs).pushoff.velocity t 2 := by
    simp only [SpanningDisk.frameDet, turnedDisk, ContinuousLinearMap.fderiv]
    simp [Matrix.det_fin_three, planeInclusion_apply]
  rw [h2, velocity_pushoff_turned, h1]
  ring

theorem isTransverse_turned : (turnedDisk hs).IsTransverse (turned s hs).pushoff := by
  refine ⟨by rw [intersections_turned]; exact finite_singleton _, fun w hw t ht => ?_⟩
  rw [frameDet_turned hs hw.1 ht]
  exact div_ne_zero hs (by norm_num)

theorem disjoint_turned : Disjoint (range (turned s hs).core) (range (turned s hs).pushoff) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
  have h := congrArg Prod.snd (turnedMap_injective hs (a₁ := (w, 1)) (a₂ := (z, 1 / 2)) hw)
  norm_num at h

/-- The band turned to the right has the self-linking number `1`. -/
theorem isSelfLinkingNumber_turned_of_pos (h : 0 < s) :
    (turned s hs).IsSelfLinkingNumber 1 := by
  refine ⟨disjoint_turned hs, turnedDisk hs, isTransverse_turned hs, ?_⟩
  have hm : ((-Real.exp (-(1 / 4)) : ℝ) : ℂ) ∈
      (turnedDisk hs).intersections (turned s hs).pushoff := by
    rw [intersections_turned]
    exact mem_singleton _
  have hp : ∃ t, (turnedDisk hs).toFun ((-Real.exp (-(1 / 4)) : ℝ) : ℂ) =
      (turned s hs).pushoff (Circle.exp t) ∧
      0 < (turnedDisk hs).frameDet (turned s hs).pushoff ((-Real.exp (-(1 / 4)) : ℝ) : ℂ) t :=
    ⟨π, turnedDisk_eq_pushoff hs, by
      rw [frameDet_turned hs hm.1 (turnedDisk_eq_pushoff hs)]
      linarith⟩
  rw [SpanningDisk.intersectionNumber, intersections_turned, finsum_mem_singleton,
    SpanningDisk.localSign, if_pos hp]

/-- The band turned to the left has the self-linking number `-1`. -/
theorem isSelfLinkingNumber_turned_of_neg (h : s < 0) :
    (turned s hs).IsSelfLinkingNumber (-1) := by
  refine ⟨disjoint_turned hs, turnedDisk hs, isTransverse_turned hs, ?_⟩
  have hm : ((-Real.exp (-(1 / 4)) : ℝ) : ℂ) ∈
      (turnedDisk hs).intersections (turned s hs).pushoff := by
    rw [intersections_turned]
    exact mem_singleton _
  have hn : ¬ ∃ t, (turnedDisk hs).toFun ((-Real.exp (-(1 / 4)) : ℝ) : ℂ) =
      (turned s hs).pushoff (Circle.exp t) ∧
      0 < (turnedDisk hs).frameDet (turned s hs).pushoff ((-Real.exp (-(1 / 4)) : ℝ) : ℂ) t := by
    rintro ⟨t, ht, hp⟩
    rw [frameDet_turned hs hm.1 ht] at hp
    linarith
  have hp : ∃ t, (turnedDisk hs).toFun ((-Real.exp (-(1 / 4)) : ℝ) : ℂ) =
      (turned s hs).pushoff (Circle.exp t) ∧
      (turnedDisk hs).frameDet (turned s hs).pushoff ((-Real.exp (-(1 / 4)) : ℝ) : ℂ) t < 0 :=
    ⟨π, turnedDisk_eq_pushoff hs, by
      rw [frameDet_turned hs hm.1 (turnedDisk_eq_pushoff hs)]
      linarith⟩
  rw [SpanningDisk.intersectionNumber, intersections_turned, finsum_mem_singleton,
    SpanningDisk.localSign, if_neg hn, if_pos hp]

end KnottedBand
