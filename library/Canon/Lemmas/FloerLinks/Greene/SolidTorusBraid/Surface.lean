/-
Points of the surface of genus two over the annulus with a hole.
-/
import Canon.Lemmas.Manifold3.TunnelOneTrefoil

/-!
# Points of the surface of genus two in a meridian angle and a turn

The surface of the great circle with one tunnel is the double of the annulus with a hole.  The
point over the radius `meridRadius a` at `x` turns around the annulus, at the height whose sign is
that of `sin a`, is `surfacePoint a x`.  Away from the hole `(a, x)` are the meridian angle and
the longitude of the torus of the tube, and along `cos a = seamCos` at whole turns the point runs
over the tunnel.

## Main results

* `surfacePoint_mem_sideOne`, `surfacePoint_mem_sideTwo`: the points lie on both sides.
* `outerValue_surfacePoint`: the value of the map of the second side at these points.
-/

open Set Complex Filter Manifold3 Manifold3.TunnelOne
open scoped Topology ContDiff

noncomputable section

namespace FloerLinks.Greene.SolidTorusBraid

open Knot.SphereTunnel (S3)

/-- Half the width of the annulus. -/
def meridHalf : ℝ := (1 - innerRadius) / 2

/-- The radius over the meridian angle `a`: the rim at `0`, the centred hole at `π`. -/
def meridRadius (a : ℝ) : ℝ := innerRadius + meridHalf * (1 + Real.cos a)

/-- The cosine of the meridian angle over the near end of the right hole. -/
def seamCos : ℝ := (lowEnd - innerRadius) / meridHalf - 1

/-- The point of the plane over the angle `a` after `x` turns. -/
def planePoint (a x : ℝ) : ℂ :=
  (meridRadius a : ℂ) * Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

/-- The function of the right hole at that point. -/
def holeFn (a x : ℝ) : ℝ :=
  (meridRadius a - lowEnd) * (meridRadius a - highEnd) +
    (lowEnd + highEnd) * meridRadius a * (1 - Real.cos (2 * Real.pi * x))

/-- The positive factor in the square of the height. -/
def heightFactor (a x : ℝ) : ℝ :=
  (1 - slope ^ 2) * tunnelFactor (holeDist (planePoint a x)) *
      (meridHalf ^ 2 * ((1 + meridRadius a) * (meridRadius a + innerRadius))) /
    (denom (meridRadius a ^ 2) ^ 2 * chartRadius ^ 2)

/-- The height of the point. -/
def surfaceHeight (a x : ℝ) : ℝ := Real.sin a * √(heightFactor a x) * √(holeFn a x)

/-- The coordinate along the axis of the tunnel. -/
def axial (a : ℝ) : ℝ := (meridRadius a ^ 2 - holeCentre ^ 2) / denom (meridRadius a ^ 2)

/-- The norm of `surfaceVec`. -/
def surfaceNorm (a x : ℝ) : ℝ := √(surfaceHeight a x ^ 2 + axial a ^ 2 + 1)

/-- The point before scaling to the sphere. -/
def surfaceVec (a x : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[surfaceHeight a x, axial a, Real.cos (2 * Real.pi * x), Real.sin (2 * Real.pi * x)]

/-- The point scaled to the sphere, in the ambient space. -/
def surfaceUnit (a x : ℝ) : EuclideanSpace ℝ (Fin 4) := (surfaceNorm a x)⁻¹ • surfaceVec a x

/-- The norm of the unnormalised point is positive. -/
theorem surfaceNorm_pos (a x : ℝ) : 0 < surfaceNorm a x := Real.sqrt_pos.2 (by positivity)

/-- The square of the norm of the unnormalised point. -/
theorem surfaceNorm_sq (a x : ℝ) :
    surfaceNorm a x ^ 2 = surfaceHeight a x ^ 2 + axial a ^ 2 + 1 :=
  Real.sq_sqrt (by positivity)

/-- The normalised point is on the sphere. -/
theorem surfaceUnit_mem (a x : ℝ) :
    surfaceUnit a x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  simp only [surfaceUnit, surfaceVec, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, mul_pow, inv_pow, ← mul_add]
  rw [inv_mul_eq_iff_eq_mul₀ (pow_ne_zero 2 (surfaceNorm_pos a x).ne'), surfaceNorm_sq]
  linear_combination Real.cos_sq_add_sin_sq (2 * Real.pi * x)

/-- The point of the surface. -/
def surfacePoint (a x : ℝ) : S3 := ⟨surfaceUnit a x, surfaceUnit_mem a x⟩

/-- The coordinates of a point given by angle and turn. -/
theorem surfacePoint_coords (a x : ℝ) :
    (surfacePoint a x).1 0 = (surfaceNorm a x)⁻¹ * surfaceHeight a x ∧
      (surfacePoint a x).1 1 = (surfaceNorm a x)⁻¹ * axial a ∧
      (surfacePoint a x).1 2 = (surfaceNorm a x)⁻¹ * Real.cos (2 * Real.pi * x) ∧
      (surfacePoint a x).1 3 = (surfaceNorm a x)⁻¹ * Real.sin (2 * Real.pi * x) := by
  simp [surfacePoint, surfaceUnit, surfaceVec]

/-! ### The radius -/

/-- Numerical bounds on the half width of the meridian range. -/
theorem meridHalf_bounds : 385 / 1000 < meridHalf ∧ meridHalf < 39 / 100 := by
  obtain ⟨h1, h2⟩ := innerRadius_bounds
  unfold meridHalf
  constructor <;> linarith

/-- The radius along the meridian stays in its annulus. -/
theorem meridRadius_mem (a : ℝ) : innerRadius ≤ meridRadius a ∧ meridRadius a ≤ 1 := by
  obtain ⟨h1, -⟩ := meridHalf_bounds
  have hl : 0 ≤ meridHalf * (1 + Real.cos a) :=
    mul_nonneg (by linarith) (by linarith [Real.neg_one_le_cos a])
  have hu : meridHalf * (1 + Real.cos a) ≤ meridHalf * 2 :=
    mul_le_mul_of_nonneg_left (by linarith [Real.cos_le_one a]) (by linarith)
  have : meridHalf * 2 = 1 - innerRadius := by unfold meridHalf; ring
  unfold meridRadius
  constructor <;> linarith

/-- The radius along the meridian is positive. -/
theorem meridRadius_pos (a : ℝ) : 0 < meridRadius a := by
  linarith [(meridRadius_mem a).1, innerRadius_bounds.1]

/-- The denominator of the axial coordinate is positive. -/
theorem denom_meridRadius_pos (a : ℝ) : 0 < denom (meridRadius a ^ 2) :=
  denom_pos_of_le_one (pow_le_one₀ (meridRadius_pos a).le (meridRadius_mem a).2)

/-- The radius is at the near end of the hole exactly at the seam angles. -/
theorem meridRadius_eq_lowEnd_iff (a : ℝ) :
    meridRadius a = lowEnd ↔ Real.cos a = seamCos := by
  have hm : meridHalf ≠ 0 := ne_of_gt (lt_trans (by norm_num) meridHalf_bounds.1)
  rw [seamCos, meridRadius, eq_sub_iff_add_eq, eq_div_iff hm]
  constructor <;> intro h <;> linarith

/-- Numerical bounds on the cosine of the seam angle. -/
theorem seamCos_bounds : 2 / 10 < seamCos ∧ seamCos < 4 / 10 := by
  obtain ⟨h1, h2⟩ := meridHalf_bounds
  obtain ⟨h3, h4⟩ := innerRadius_bounds
  obtain ⟨h5, h6⟩ := lowEnd_bounds
  rw [seamCos, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ (by linarith),
    div_lt_iff₀ (by linarith)]
  constructor <;> linarith

/-- The plane point has the meridian radius. -/
theorem normSq_planePoint (a x : ℝ) : normSq (planePoint a x) = meridRadius a ^ 2 := by
  rw [planePoint, map_mul, normSq_ofReal, normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  ring

/-- The plane point is in the domain of the parametrisation. -/
theorem planePoint_dom (a x : ℝ) :
    0 < normSq (planePoint a x) ∧ 0 < denom (normSq (planePoint a x)) := by
  rw [normSq_planePoint]
  exact ⟨pow_pos (meridRadius_pos a) 2, denom_meridRadius_pos a⟩

/-- The hole function is the circle function at the plane point. -/
theorem holeFn_eq (a x : ℝ) : circleFn lowEnd highEnd (planePoint a x) = holeFn a x := by
  rw [circleFn, normSq_planePoint, planePoint, re_ofReal_mul, Complex.exp_ofReal_mul_I_re, holeFn]
  ring

/-- The factor of the height is positive. -/
theorem heightFactor_pos (a x : ℝ) : 0 < heightFactor a x := by
  obtain ⟨s1, s2⟩ := slope_bounds
  obtain ⟨a1, -⟩ := innerRadius_bounds
  have := meridRadius_pos a
  have hs : 0 < 1 - slope ^ 2 := by nlinarith
  have hm : 0 < meridHalf := lt_trans (by norm_num) meridHalf_bounds.1
  exact div_pos (mul_pos (mul_pos hs (exists_tunnelFactor.choose_spec.2.1 _))
      (mul_pos (pow_pos hm 2) (mul_pos (by linarith) (by linarith))))
    (mul_pos (pow_pos (denom_meridRadius_pos a) 2) (pow_pos chartRadius_spec.1 2))

/-- The rim and the centred hole vanish to the second order at the angles `0` and `π`. -/
theorem rim_product (a : ℝ) :
    (1 - meridRadius a ^ 2) * (meridRadius a ^ 2 - innerRadius ^ 2) =
      Real.sin a ^ 2 * (meridHalf ^ 2 * ((1 + meridRadius a) * (meridRadius a + innerRadius))) := by
  have h1 : 1 - meridRadius a = meridHalf * (1 - Real.cos a) := by
    unfold meridRadius meridHalf; ring
  have h2 : meridRadius a - innerRadius = meridHalf * (1 + Real.cos a) := by
    unfold meridRadius; ring
  rw [Real.sin_sq, show 1 - meridRadius a ^ 2 = (1 - meridRadius a) * (1 + meridRadius a) by ring,
    show meridRadius a ^ 2 - innerRadius ^ 2 =
      (meridRadius a - innerRadius) * (meridRadius a + innerRadius) by ring, h1, h2]
  ring

/-- **The square of the height is the height left by the tunnel.** -/
theorem surfaceHeight_spec {a x : ℝ} (h : 0 ≤ holeFn a x) :
    thickness (radial (planePoint a x)) * tunnelHeight (planePoint a x) =
      16 / 81 * surfaceHeight a x ^ 2 := by
  obtain ⟨hv, hd⟩ := planePoint_dom a x
  rw [thickness_radial hv hd, tunnelHeight, exists_tunnelFactor.choose_spec.2.2, holeDist_sub,
    holeFn_eq, surfaceHeight, mul_pow, mul_pow, Real.sq_sqrt (heightFactor_pos a x).le,
    Real.sq_sqrt h, heightFactor, tunnelFactor, normSq_planePoint]
  linear_combination (16 * (1 - slope ^ 2) / 81 *
    exists_tunnelFactor.choose (holeDist (planePoint a x)) * holeFn a x /
    (denom (meridRadius a ^ 2) ^ 2 * chartRadius ^ 2)) * rim_product a

/-- The coordinate along the axis in terms of the level. -/
theorem axial_eq_level (a : ℝ) : axial a = (9 * level (meridRadius a ^ 2) - 5) / 4 := by
  have hd := (denom_meridRadius_pos a).ne'
  rw [axial, level]
  field_simp
  unfold denom
  ring

/-! ### The two sides -/

/-- The point in the coordinates of the solid torus, at a fraction `c` of its height. -/
def surfaceLift (c a x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  spacePoint (radial (planePoint a x)) (c * (4 / 9 * surfaceHeight a x))

/-- The lift to the chart is in its domain. -/
theorem surfaceLift_dom (c a x : ℝ) : 0 < normSq (planePart (surfaceLift c a x)) := by
  obtain ⟨hv, hd⟩ := planePoint_dom a x
  rw [surfaceLift, planePart_spacePoint, normSq_radial hv hd]
  exact level_pos hv hd

/-- The chart carries the lift to the point given by angle and turn. -/
theorem torusMap_surfaceLift (a x : ℝ) : torusMap (surfaceLift 1 a x) = surfacePoint a x := by
  obtain ⟨hv, hd⟩ := planePoint_dom a x
  set R := meridRadius a with hRdef
  have hR : 0 < R := meridRadius_pos a
  have hL : 0 < level (R ^ 2) := level_pos (by positivity) (denom_meridRadius_pos a)
  have hax : CliffordSplitting.axisDist (surfaceLift 1 a x) = level (R ^ 2) := by
    rw [axisDist_eq, surfaceLift, planePart_spacePoint, normSq_radial hv hd, normSq_planePoint]
  have hu : radial (planePoint a x) =
      (√(level (R ^ 2)) : ℂ) * Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I) := by
    rw [radial, normSq_planePoint, real_smul, planePoint, ← hRdef, ← mul_assoc,
      ← ofReal_mul, Real.sqrt_div hL.le, Real.sqrt_sq hR.le, div_mul_cancel₀ _ hR.ne']
  have hlev : (9 * level (R ^ 2) - 5) / 4 = axial a := (axial_eq_level a).symm
  have hlift : reorder (CliffordSplitting.lift (surfaceLift 1 a x)) = surfaceVec a x := by
    obtain ⟨e0, e1, e2, e3⟩ := reorder_apply (CliffordSplitting.lift (surfaceLift 1 a x))
    have hs : √(level (R ^ 2)) ≠ 0 := (Real.sqrt_pos.2 hL).ne'
    have q0 : surfaceLift 1 a x 0 = √(level (R ^ 2)) * Real.cos (2 * Real.pi * x) := by
      rw [← (planePart_re_im _).1, surfaceLift, planePart_spacePoint, hu, re_ofReal_mul,
        Complex.exp_ofReal_mul_I_re]
    have q1 : surfaceLift 1 a x 1 = √(level (R ^ 2)) * Real.sin (2 * Real.pi * x) := by
      rw [← (planePart_re_im _).2, surfaceLift, planePart_spacePoint, hu, im_ofReal_mul,
        Complex.exp_ofReal_mul_I_im]
    have q2 : surfaceLift 1 a x 2 = 4 / 9 * surfaceHeight a x := by
      rw [surfaceLift, spacePoint_two, one_mul]
    ext i
    fin_cases i
    · refine e0.trans ?_
      simp [CliffordSplitting.lift, surfaceVec, q2]
      ring
    · refine e1.trans ?_
      simp [CliffordSplitting.lift, hax, hlev, surfaceVec]
    · refine e2.trans ?_
      simp [CliffordSplitting.lift, hax, surfaceVec, q0, mul_div_cancel_left₀ _ hs]
    · refine e3.trans ?_
      simp [CliffordSplitting.lift, hax, surfaceVec, q1, mul_div_cancel_left₀ _ hs]
  apply Subtype.ext
  show reorder (‖CliffordSplitting.lift (surfaceLift 1 a x)‖⁻¹ •
    CliffordSplitting.lift (surfaceLift 1 a x)) = surfaceUnit a x
  rw [map_smul, ← reorder.norm_map, hlift, surfaceUnit]
  congr 2
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_four, surfaceNorm]
  congr 1
  simp [surfaceVec]
  linear_combination Real.cos_sq_add_sin_sq (2 * Real.pi * x)

/-- The point lies on the first side. -/
theorem surfacePoint_mem_sideOne {a x : ℝ} (h : 0 ≤ holeFn a x) :
    surfacePoint a x ∈ sideOne := by
  rw [← torusMap_surfaceLift]
  by_contra hn
  rw [← Set.mem_compl_iff, compl_sideOne] at hn
  obtain ⟨p, hp, he⟩ := hn
  obtain ⟨hp0, -⟩ := annulus_of_thickness_pos hp.1
  rw [injOn_torusMap (show 0 < normSq (planePart p) by linarith) (surfaceLift_dom 1 a x) he] at hp
  obtain ⟨hv, hd⟩ := planePoint_dom a x
  have h2 := hp.2
  rw [surfaceLift, planePart_spacePoint, spacePoint_two, one_mul, unradial_radial hv hd,
    surfaceHeight_spec h, mul_pow] at h2
  norm_num at h2

/-- The coordinates at a fraction of the height depend continuously on all three parameters. -/
theorem continuous_surfaceHeight : Continuous fun p : ℝ × ℝ => surfaceHeight p.1 p.2 := by
  have hR : Continuous meridRadius := by unfold meridRadius; fun_prop
  have hk : Continuous tunnelFactor := exists_tunnelFactor.choose_spec.1.continuous
  have hP : Continuous fun p : ℝ × ℝ => planePoint p.1 p.2 := by unfold planePoint; fun_prop
  have hd : Continuous fun p : ℝ × ℝ => holeDist (planePoint p.1 p.2) := by
    unfold holeDist
    exact (contDiff_normSq.continuous.comp (hP.sub continuous_const)).div_const _
  have hq : Continuous fun p : ℝ × ℝ => denom (meridRadius p.1 ^ 2) ^ 2 * chartRadius ^ 2 := by
    unfold denom; fun_prop
  have hF : Continuous fun p : ℝ × ℝ => heightFactor p.1 p.2 :=
    ((continuous_const.mul (hk.comp hd)).mul (by fun_prop)).div hq fun p =>
      (mul_pos (pow_pos (denom_meridRadius_pos p.1) 2) (pow_pos chartRadius_spec.1 2)).ne'
  unfold surfaceHeight holeFn
  fun_prop

/-- The axial coordinate is continuous. -/
theorem continuous_axial : Continuous axial := by
  have hR : Continuous meridRadius := by unfold meridRadius; fun_prop
  exact ((hR.pow 2).sub continuous_const).div (by unfold denom; fun_prop) fun a =>
    (denom_meridRadius_pos a).ne'

/-- The point depends continuously on angle and turn. -/
theorem continuous_surfacePoint : Continuous fun p : ℝ × ℝ => surfacePoint p.1 p.2 := by
  have hh := continuous_surfaceHeight
  have ha := continuous_axial
  refine Continuous.subtype_mk ?_ _
  unfold surfaceUnit surfaceNorm surfaceVec
  refine Continuous.smul ((Real.continuous_sqrt.comp (by fun_prop)).inv₀ fun p => ?_)
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
  · exact (Real.sqrt_pos.2 (by positivity)).ne'
  · fin_cases i <;> simp <;> fun_prop

/-- Off the rim and the holes the point is a limit from outside the first side. -/
theorem surfacePoint_mem_sideTwo_of_ne {a x : ℝ} (h : 0 < holeFn a x) (hs : Real.sin a ≠ 0) :
    surfacePoint a x ∈ sideTwo := by
  obtain ⟨hv, hd⟩ := planePoint_dom a x
  have hpos : 0 < surfaceHeight a x ^ 2 := by
    have h1 := Real.sqrt_pos.2 (heightFactor_pos a x)
    have h2 := Real.sqrt_pos.2 h
    exact sq_pos_iff.2 (mul_ne_zero (mul_ne_zero hs h1.ne') h2.ne')
  have key := surfaceHeight_spec h.le
  have hT : 0 < thickness (radial (planePoint a x)) := by
    refine lt_of_le_of_ne ?_ fun h0 => ?_
    · rw [thickness_radial hv hd, normSq_planePoint, rim_product]
      have := meridRadius_pos a
      have := innerRadius_bounds.1
      refine div_nonneg (mul_nonneg (div_nonneg ?_ (by norm_num)) ?_) (sq_nonneg _)
      · nlinarith [slope_bounds.1, slope_bounds.2]
      · positivity
    · rw [← h0, zero_mul] at key
      linarith
  have hc : Continuous fun c : ℝ => surfaceLift c a x :=
    contDiff_spacePoint.continuous.comp (continuous_const.prodMk (by fun_prop))
  have hlim : Tendsto (fun c => torusMap (surfaceLift c a x)) (𝓝[<] 1)
      (𝓝 (surfacePoint a x)) := by
    rw [← torusMap_surfaceLift]
    exact ((((isLocalDiffeomorphAt_torusMap (surfaceLift_dom 1 a x)).contMDiffAt.continuousAt).comp
      (f := fun c => surfaceLift c a x) hc.continuousAt)).tendsto.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with c hc
  rw [compl_sideOne]
  refine mem_image_of_mem _ ⟨?_, ?_⟩
  · rwa [surfaceLift, planePart_spacePoint]
  rw [surfaceLift, planePart_spacePoint, spacePoint_two, unradial_radial hv hd, key, mul_pow,
    mul_pow]
  have hc2 : c ^ 2 < 1 := by nlinarith [hc.1, hc.2]
  calc c ^ 2 * ((4 / 9) ^ 2 * surfaceHeight a x ^ 2)
      = c ^ 2 * (16 / 81 * surfaceHeight a x ^ 2) := by norm_num
    _ < 1 * (16 / 81 * surfaceHeight a x ^ 2) :=
        mul_lt_mul_of_pos_right hc2 (mul_pos (by norm_num) hpos)
    _ = 16 / 81 * surfaceHeight a x ^ 2 := one_mul _

/-- Off the right hole the point lies on the second side. -/
theorem surfacePoint_mem_sideTwo_of_pos {a x : ℝ} (h : 0 < holeFn a x) :
    surfacePoint a x ∈ sideTwo := by
  have hlim : Tendsto (fun n : ℕ => surfacePoint (a + 1 / ((n : ℝ) + 1)) x) atTop
      (𝓝 (surfacePoint a x)) :=
    ((continuous_surfacePoint.comp (continuous_id.prodMk continuous_const)).tendsto a).comp
      (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  by_cases hs : Real.sin a = 0
  swap
  · exact surfacePoint_mem_sideTwo_of_ne h hs
  have hev : ∀ᶠ n : ℕ in atTop, 0 < holeFn (a + 1 / ((n : ℝ) + 1)) x := by
    have hc : Continuous fun b => holeFn b x := by unfold holeFn meridRadius; fun_prop
    have ht : Tendsto (fun n : ℕ => a + 1 / ((n : ℝ) + 1)) atTop (𝓝 a) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact ((hc.tendsto a).comp ht).eventually (lt_mem_nhds h)
  refine isClosed_closure.mem_of_tendsto hlim ?_
  filter_upwards [hev] with n hn
  refine surfacePoint_mem_sideTwo_of_ne hn ?_
  have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have h2 : 1 / ((n : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])
  have hc : Real.cos a ≠ 0 := fun h => by
    have := Real.sin_sq_add_cos_sq a
    rw [hs, h] at this
    norm_num at this
  rw [Real.sin_add, hs, zero_mul, zero_add]
  exact mul_ne_zero hc (Real.sin_pos_of_pos_of_lt_pi (by linarith)
    (by linarith [Real.pi_gt_three])).ne'

/-- Along the near end of the hole the hole function is a square. -/
theorem holeFn_seam {a : ℝ} (ha : meridRadius a = lowEnd) (x : ℝ) :
    holeFn a x = 2 * (lowEnd + highEnd) * lowEnd * Real.sin (Real.pi * x) ^ 2 := by
  rw [holeFn, ha, show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul,
    Real.sin_sq]
  ring

/-- **The point lies on the second side**, also where it runs over the tunnel. -/
theorem surfacePoint_mem_sideTwo {a x : ℝ}
    (h : 0 < holeFn a x ∨ meridRadius a = lowEnd) : surfacePoint a x ∈ sideTwo := by
  rcases h with h | ha
  · exact surfacePoint_mem_sideTwo_of_pos h
  have hpos : ∀ y : ℝ, Real.sin (Real.pi * y) ≠ 0 → surfacePoint a y ∈ sideTwo := fun y hy => by
    refine surfacePoint_mem_sideTwo_of_pos ?_
    rw [holeFn_seam ha]
    have := lowEnd_bounds.1
    have := highEnd_bounds.1
    have := sq_pos_iff.2 hy
    positivity
  by_cases hx : Real.sin (Real.pi * x) = 0
  swap
  · exact hpos x hx
  have hlim : Tendsto (fun n : ℕ => surfacePoint a (x + 1 / ((n : ℝ) + 2))) atTop
      (𝓝 (surfacePoint a x)) := by
    refine ((continuous_surfacePoint.comp (continuous_const.prodMk continuous_id)).tendsto x).comp
      ?_
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.add h0
  refine isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall fun n => hpos _ ?_)
  have h1 : 0 < 1 / ((n : ℝ) + 2) := by positivity
  have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])
  have hc : Real.cos (Real.pi * x) ≠ 0 := fun h => by
    have := Real.sin_sq_add_cos_sq (Real.pi * x)
    rw [hx, h] at this
    norm_num at this
  rw [mul_add, Real.sin_add, hx, zero_mul, zero_add]
  refine mul_ne_zero hc (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
  nlinarith [Real.pi_pos]

/-! ### The map of the second side -/

/-- The distance from `0` of the image on the second side. -/
def outerRadius (a x : ℝ) : ℝ := 1 + side * axial a / surfaceNorm a x

/-- The outer reading of a point is the outer radius turned by the turn. -/
theorem outerValue_surfacePoint (a x : ℝ) :
    outerValue (surfacePoint a x) =
      (outerRadius a x : ℂ) * Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I) := by
  obtain ⟨-, e1, e2, e3⟩ := surfacePoint_coords a x
  have hN := surfaceNorm_pos a x
  have hroot : √((surfacePoint a x).1 2 ^ 2 + (surfacePoint a x).1 3 ^ 2) =
      (surfaceNorm a x)⁻¹ := by
    rw [e2, e3, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one,
      Real.sqrt_sq (inv_nonneg.2 hN.le)]
  rw [outerValue, hroot, e1, e2, e3, outerRadius]
  apply Complex.ext <;>
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im] <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin] <;> field_simp

/-- The outer radius is positive. -/
theorem outerRadius_pos (a x : ℝ) : 0 < outerRadius a x := by
  have hN := surfaceNorm_pos a x
  have hA : |axial a| ≤ surfaceNorm a x :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg (surfaceHeight a x)])
  obtain ⟨hA', -⟩ := abs_le.1 hA
  have h := mul_le_mul_of_nonneg_left hA' (show 0 ≤ side by linarith [side_spec.2.1])
  rw [outerRadius, ← sub_neg_eq_add, sub_pos, ← neg_div, div_lt_one hN]
  nlinarith [side_spec.2.2]

/-- Over the near half of the rim the image is outside the second puncture. -/
theorem one_lt_outerRadius {a : ℝ} (ha : 7 / 8 ≤ Real.cos a) (x : ℝ) :
    highEnd < meridRadius a ∧ 1 < outerRadius a x := by
  obtain ⟨i1, i2⟩ := innerRadius_bounds
  obtain ⟨c1, c2⟩ := holeCentre_bounds
  obtain ⟨m1, -⟩ := meridHalf_bounds
  have hR : highEnd < meridRadius a := by
    have h := mul_le_mul_of_nonneg_left (show 15 / 8 ≤ 1 + Real.cos a by linarith)
      (show 0 ≤ meridHalf by linarith)
    unfold meridRadius
    linarith [highEnd_bounds.2]
  have hax : 0 < axial a := by
    refine div_pos ?_ (denom_meridRadius_pos a)
    nlinarith [highEnd_bounds.1]
  exact ⟨hR, lt_add_of_pos_right _ (div_pos (mul_pos (by linarith [side_spec.2.1]) hax)
    (surfaceNorm_pos a x))⟩

/-- Over the centred hole the image is inside the second puncture. -/
theorem outerRadius_lt_one {a : ℝ} (ha : Real.cos a ≤ -7 / 8) (x : ℝ) :
    meridRadius a < lowEnd ∧ outerRadius a x < 1 := by
  obtain ⟨m1, m2⟩ := meridHalf_bounds
  have h := mul_le_mul_of_nonneg_left (show 1 + Real.cos a ≤ 1 / 8 by linarith)
    (show 0 ≤ meridHalf by linarith)
  have hR : meridRadius a ≤ 279 / 1000 := by
    unfold meridRadius; linarith [innerRadius_bounds.2]
  have hax : axial a < 0 := by
    refine div_neg_of_neg_of_pos ?_ (denom_meridRadius_pos a)
    nlinarith [meridRadius_pos a, holeCentre_bounds.1]
  exact ⟨by linarith [lowEnd_bounds.1], add_lt_of_neg_right _ (div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by linarith [side_spec.2.1]) hax) (surfaceNorm_pos a x))⟩

end FloerLinks.Greene.SolidTorusBraid

end
