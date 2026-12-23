/-
A knot in the solid torus that winds once around it and is not isotopic to the core.
-/
import Canon.Lemmas.Knot.ClaspPattern
import Canon.Lemmas.Knot.SolidTorusSpread
import Canon.Lemmas.Knot.SphereTrefoil

/-!
# The knotted core

The core of the solid torus `S¹ × D²` with a trefoil tied in it is a knot of the solid torus that
winds once around it, and even meets a meridian disc in a single point, but is not isotopic to
the core.  It is obtained from the trefoil `z ↦ (z², z³) / √2` of the `3`-sphere: the complement
of a small circle around one strand of the trefoil is an open solid torus, unknotted in the
sphere, in which the trefoil runs once around.  That it is not isotopic to the core follows from
the results below where they are used: the tube carries the curve to the trefoil and the core to
a trivial knot.

In the coordinates `(z₁, z₂)` of `ℂ²`, scaled by `√2`, the circle around the strand is the great
circle `3 z₁ - 2 z̄₁ + 2 z₂ = 0`, and the solid torus is the image of the tube
`(ζ, w) ↦ ((3 v + 2 v̄) / 5, 2 w)`, `v = ζ - 4 w`, pushed radially to the sphere.  Its core is the
great circle `z₂ = 0`, and the trefoil is the image of the curve
`z ↦ (u / ‖u‖, z³ / (2 ‖u‖))`, where `u = 3 z² - 2 z̄² + 2 z³`.

## Main results

* `Knot.Pattern.knottedCoreTube`: the tube, an embedding of the solid torus in the `3`-sphere
  whose core is the great circle `z₂ = 0`.
* `Knot.Pattern.knottedCoreCurve`: the knotted core, a closed curve in the solid torus that the
  tube carries to the trefoil.
* `Knot.Pattern.exists_isTube_range_knottedCoreCurve`,
  `Knot.Pattern.not_range_knottedCoreCurve_subset_range`: the knotted core is tame and lies in
  no ball.
* `Knot.Pattern.exists_homotopy_core_knottedCoreCurve`: it is homotopic to the core.
* `Knot.Pattern.range_knottedCoreCurve_inter_eq`: it meets the meridian disc `{1} × D²` in one
  point.
-/

open Topology Set Metric

namespace Knot.Pattern

/-! ### The direction of a complex number -/

/-- The direction `w / ‖w‖` of a non-zero complex number `w`, a point of the unit circle; the
direction of `0` is set to `1`. -/
noncomputable def direction (w : ℂ) : Circle :=
  if h : w = 0 then 1 else
    ⟨w / ‖w‖, by
      rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
        norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]⟩

/-- The direction of a non-zero complex number, as a complex number. -/
theorem coe_direction {w : ℂ} (hw : w ≠ 0) : (direction w : ℂ) = w / ‖w‖ := by
  simp [direction, hw]

/-- A non-zero complex number is its norm times its direction. -/
theorem norm_mul_coe_direction {w : ℂ} (hw : w ≠ 0) : (‖w‖ : ℂ) * (direction w : ℂ) = w := by
  have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
  rw [coe_direction hw]
  field_simp

/-- The direction of a point of the unit circle is the point. -/
theorem direction_coe (z : Circle) : direction (z : ℂ) = z := by
  apply Circle.coe_injective
  rw [coe_direction z.coe_ne_zero, Circle.norm_coe, Complex.ofReal_one, div_one]

/-- A point of the unit circle that is a positive multiple `r w` of a complex number `w` is the
direction of `w`, and `r` is the inverse of the norm of `w`. -/
theorem eq_direction_of_coe_eq_mul {ζ : Circle} {r : ℝ} {w : ℂ} (hr : 0 < r)
    (h : (ζ : ℂ) = r * w) : r = ‖w‖⁻¹ ∧ ζ = direction w := by
  have hn := congrArg norm h
  rw [Circle.norm_coe, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at hn
  have hw : w ≠ 0 := by
    rintro rfl
    rw [norm_zero, mul_zero] at hn
    exact one_ne_zero hn
  have hr' : r = ‖w‖⁻¹ := eq_inv_of_mul_eq_one_left hn.symm
  refine ⟨hr', Circle.coe_injective ?_⟩
  rw [coe_direction hw, h, hr']
  push_cast
  ring

/-- The direction of a continuous nowhere vanishing function is continuous. -/
theorem continuous_direction_comp {X : Type*} [TopologicalSpace X] {f : X → ℂ}
    (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) : Continuous fun x => direction (f x) := by
  have hc : Continuous fun x => (direction (f x) : ℂ) := by
    have h : (fun x => (direction (f x) : ℂ)) = fun x => f x / (‖f x‖ : ℂ) :=
      funext fun x => coe_direction (h0 x)
    rw [h]
    exact hf.div (Complex.continuous_ofReal.comp hf.norm)
      fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 x))
  exact continuous_induced_rng.2 hc

/-! ### The tube -/

/-- The real-linear map `a ↦ (3 a + 2 ā) / 5` of the complex plane, the inverse of
`a ↦ 3 a - 2 ā`. -/
noncomputable def shear (a : ℂ) : ℂ :=
  (3 * a + 2 * starRingEnd ℂ a) / 5

/-- The map `shear` is a left inverse of `a ↦ 3 a - 2 ā`. -/
theorem shear_three_mul_sub (a : ℂ) : shear (3 * a - 2 * starRingEnd ℂ a) = a := by
  simp only [shear, map_sub, map_mul, Complex.conj_conj, map_ofNat]
  ring

/-- The map `shear` is a right inverse of `a ↦ 3 a - 2 ā`. -/
theorem three_mul_shear_sub (a : ℂ) : 3 * shear a - 2 * starRingEnd ℂ (shear a) = a := by
  simp only [shear, map_add, map_mul, map_div₀, Complex.conj_conj, map_ofNat]
  ring

/-- The map `shear` commutes with the multiplication by a real number. -/
theorem shear_ofReal_mul (c : ℝ) (a : ℂ) : shear (c * a) = c * shear a := by
  simp only [shear, map_mul, Complex.conj_ofReal]
  ring

/-- The map `shear` is injective. -/
theorem shear_injective : Function.Injective shear := fun a b h => by
  rw [← three_mul_shear_sub a, ← three_mul_shear_sub b, h]

/-- The map `shear` is continuous. -/
theorem continuous_shear : Continuous shear := by
  unfold shear
  exact ((continuous_const.mul continuous_id).add
    (continuous_const.mul Complex.continuous_conj)).div_const 5

/-- The second scaled complex coordinate of a point of `ℝ⁴ = ℂ²` vanishes exactly when its last
two coordinates vanish. -/
theorem zTwo_eq_zero_iff (x : EuclideanSpace ℝ (Fin 4)) :
    SphereTrefoil.zTwo x = 0 ↔ x 2 = 0 ∧ x 3 = 0 := by
  have h2 := SphereTrefoil.sqrt_two_ne_zero
  rw [SphereTrefoil.zTwo, Complex.ext_iff]
  simp only [Complex.zero_re, Complex.zero_im, mul_eq_zero, h2, false_or]

/-- The unnormalised tube around the great circle `z₂ = 0`, in scaled coordinates:
`(ζ, w) ↦ ((3 v + 2 v̄) / 5, 2 w)` with `v = ζ - 4 w`. -/
noncomputable def knottedCoreTubeFun (p : Circle × closedBall (0 : ℂ) 1) :
    EuclideanSpace ℝ (Fin 4) :=
  SphereTrefoil.pt (shear ((p.1 : ℂ) - 4 * (p.2 : ℂ))) (2 * (p.2 : ℂ))

/-- The first scaled coordinate of a point of the unnormalised tube. -/
theorem zOne_knottedCoreTubeFun (p : Circle × closedBall (0 : ℂ) 1) :
    SphereTrefoil.zOne (knottedCoreTubeFun p) = shear ((p.1 : ℂ) - 4 * (p.2 : ℂ)) :=
  SphereTrefoil.zOne_pt _ _

/-- The second scaled coordinate of a point of the unnormalised tube. -/
theorem zTwo_knottedCoreTubeFun (p : Circle × closedBall (0 : ℂ) 1) :
    SphereTrefoil.zTwo (knottedCoreTubeFun p) = 2 * (p.2 : ℂ) :=
  SphereTrefoil.zTwo_pt _ _

/-- The unnormalised tube is continuous. -/
theorem continuous_knottedCoreTubeFun : Continuous knottedCoreTubeFun := by
  have h1 : Continuous fun p : Circle × closedBall (0 : ℂ) 1 => (p.1 : ℂ) :=
    continuous_subtype_val.comp continuous_fst
  have h2 : Continuous fun p : Circle × closedBall (0 : ℂ) 1 => (p.2 : ℂ) :=
    continuous_subtype_val.comp continuous_snd
  exact SphereTrefoil.continuous_pt (continuous_shear.comp (h1.sub (continuous_const.mul h2)))
    (continuous_const.mul h2)

/-- The norm of a point of the unnormalised tube is positive. -/
theorem norm_knottedCoreTubeFun_pos (p : Circle × closedBall (0 : ℂ) 1) :
    0 < ‖knottedCoreTubeFun p‖ := by
  have h := SphereTrefoil.two_mul_norm_sq (knottedCoreTubeFun p)
  rw [zOne_knottedCoreTubeFun, zTwo_knottedCoreTubeFun] at h
  by_contra hneg
  have h0 : ‖knottedCoreTubeFun p‖ = 0 := le_antisymm (not_lt.1 hneg) (norm_nonneg _)
  rw [h0] at h
  have hA := Complex.normSq_nonneg (shear ((p.1 : ℂ) - 4 * (p.2 : ℂ)))
  have hB := Complex.normSq_nonneg (2 * (p.2 : ℂ))
  have hA0 : Complex.normSq (shear ((p.1 : ℂ) - 4 * (p.2 : ℂ))) = 0 := by nlinarith
  have hB0 : Complex.normSq (2 * (p.2 : ℂ)) = 0 := by nlinarith
  rw [Complex.normSq_eq_zero] at hA0 hB0
  have h2 : (p.2 : ℂ) = 0 := by simpa using hB0
  rw [h2, mul_zero, sub_zero] at hA0
  have h3 : shear (p.1 : ℂ) = shear 0 := by
    rw [hA0]
    simp [shear]
  exact p.1.coe_ne_zero (shear_injective h3)

/-- The tube around the great circle `z₂ = 0` of the `3`-sphere in which the trefoil runs once
around: the unnormalised tube, pushed radially to the sphere. -/
noncomputable def knottedCoreTube (p : Circle × closedBall (0 : ℂ) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨‖knottedCoreTubeFun p‖⁻¹ • knottedCoreTubeFun p, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_knottedCoreTubeFun_pos p).ne']⟩

/-- The tube is continuous. -/
theorem continuous_knottedCoreTube : Continuous knottedCoreTube := by
  unfold knottedCoreTube
  refine Continuous.subtype_mk ?_ _
  exact (continuous_knottedCoreTubeFun.norm.inv₀
    fun p => (norm_knottedCoreTubeFun_pos p).ne').smul continuous_knottedCoreTubeFun

/-- The points of the tube by their scaled complex coordinates: the point
`knottedCoreTube (ζ, w)` is the positive multiple of `((3 v + 2 v̄) / 5, 2 w)`, `v = ζ - 4 w`,
that lies on the sphere. -/
theorem knottedCoreTube_eq_iff (p : Circle × closedBall (0 : ℂ) 1)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    knottedCoreTube p = x ↔ ∃ c : ℝ, 0 < c ∧
      SphereTrefoil.zOne x.1 = c * shear ((p.1 : ℂ) - 4 * (p.2 : ℂ)) ∧
        SphereTrefoil.zTwo x.1 = c * (2 * (p.2 : ℂ)) := by
  have hpos := norm_knottedCoreTubeFun_pos p
  constructor
  · rintro rfl
    refine ⟨‖knottedCoreTubeFun p‖⁻¹, inv_pos.2 hpos, ?_, ?_⟩
    · change SphereTrefoil.zOne (‖knottedCoreTubeFun p‖⁻¹ • knottedCoreTubeFun p) = _
      rw [SphereTrefoil.zOne_smul, zOne_knottedCoreTubeFun]
    · change SphereTrefoil.zTwo (‖knottedCoreTubeFun p‖⁻¹ • knottedCoreTubeFun p) = _
      rw [SphereTrefoil.zTwo_smul, zTwo_knottedCoreTubeFun]
  · rintro ⟨c, hc, h1, h2⟩
    have hx : x.1 = c • knottedCoreTubeFun p := by
      rw [← SphereTrefoil.pt_zOne_zTwo x.1, h1, h2, SphereTrefoil.pt_smul]
      rfl
    have hn : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    rw [hx, norm_smul, Real.norm_of_nonneg hc.le] at hn
    have hcs : c = ‖knottedCoreTubeFun p‖⁻¹ := eq_inv_of_mul_eq_one_left hn
    apply Subtype.ext
    change ‖knottedCoreTubeFun p‖⁻¹ • knottedCoreTubeFun p = x.1
    rw [hx, hcs]

/-- The tube is injective. -/
theorem injective_knottedCoreTube : Function.Injective knottedCoreTube := by
  intro p p' h
  obtain ⟨c, hc, h1, h2⟩ := (knottedCoreTube_eq_iff p (knottedCoreTube p')).1 h
  obtain ⟨c', hc', h1', h2'⟩ := (knottedCoreTube_eq_iff p' (knottedCoreTube p')).1 rfl
  have e1 : (c : ℂ) * ((p.1 : ℂ) - 4 * (p.2 : ℂ)) = c' * ((p'.1 : ℂ) - 4 * (p'.2 : ℂ)) := by
    apply shear_injective
    rw [shear_ofReal_mul, shear_ofReal_mul, ← h1, ← h1']
  have e2 : (c : ℂ) * (p.2 : ℂ) = c' * (p'.2 : ℂ) := by
    have h3 := h2.symm.trans h2'
    linear_combination h3 / 2
  have e3 : (c : ℂ) * (p.1 : ℂ) = c' * (p'.1 : ℂ) := by
    linear_combination e1 + 4 * e2
  have hcc : c = c' := by
    have h3 := congrArg norm e3
    rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hc.le, Real.norm_of_nonneg hc'.le, mul_one,
      mul_one] at h3
    exact h3
  subst hcc
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  exact Prod.ext (Circle.coe_injective (mul_left_cancel₀ hc0 e3))
    (Subtype.ext (mul_left_cancel₀ hc0 e2))

/-- The tube is a topological embedding of the solid torus in the `3`-sphere. -/
theorem isEmbedding_knottedCoreTube : IsEmbedding knottedCoreTube :=
  (continuous_knottedCoreTube.isClosedEmbedding injective_knottedCoreTube).isEmbedding

/-- The tube maps the core circle of the solid torus onto the great circle `z₂ = 0`, the
unknot. -/
theorem knottedCoreTube_image_core :
    knottedCoreTube '' {p | (p.2 : ℂ) = 0} =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨c, -, -, h2⟩ := (knottedCoreTube_eq_iff p (knottedCoreTube p)).1 rfl
    have hp' : (p.2 : ℂ) = 0 := hp
    rw [hp', mul_zero, mul_zero] at h2
    exact (zTwo_eq_zero_iff _).1 h2
  · intro hx
    have hz2 : SphereTrefoil.zTwo x.1 = 0 := (zTwo_eq_zero_iff _).2 hx
    have hsum := SphereTrefoil.normSq_add_normSq x
    rw [hz2, map_zero, add_zero] at hsum
    have ha0 : SphereTrefoil.zOne x.1 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hsum
      norm_num at hsum
    have hw0 : 3 * SphereTrefoil.zOne x.1 - 2 * starRingEnd ℂ (SphereTrefoil.zOne x.1) ≠ 0 := by
      intro h0
      apply ha0
      rw [← shear_three_mul_sub (SphereTrefoil.zOne x.1), h0]
      simp [shear]
    have hmem : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    refine ⟨(direction (3 * SphereTrefoil.zOne x.1 -
      2 * starRingEnd ℂ (SphereTrefoil.zOne x.1)), ⟨0, hmem⟩), rfl,
      (knottedCoreTube_eq_iff _ _).2 ⟨_, norm_pos_iff.2 hw0, ?_, ?_⟩⟩
    · change _ = _ * shear (_ - 4 * (0 : ℂ))
      rw [mul_zero, sub_zero, ← shear_ofReal_mul, norm_mul_coe_direction hw0,
        shear_three_mul_sub]
    · change _ = _ * (2 * (0 : ℂ))
      rw [hz2, mul_zero, mul_zero]

/-! ### The knotted core -/

/-- The function `u = 3 z² - 2 z̄² + 2 z³`, whose direction is the circle coordinate of the
knotted core. -/
noncomputable def knottedCoreAux (z : ℂ) : ℂ :=
  3 * z ^ 2 - 2 * (starRingEnd ℂ z) ^ 2 + 2 * z ^ 3

/-- The real and imaginary parts of `u = 3 z² - 2 z̄² + 2 z³`. -/
theorem knottedCoreAux_re_im (z : ℂ) :
    (knottedCoreAux z).re = z.re ^ 2 - z.im ^ 2 + 2 * z.re ^ 3 - 6 * z.re * z.im ^ 2 ∧
      (knottedCoreAux z).im = 10 * z.re * z.im + 6 * z.re ^ 2 * z.im - 2 * z.im ^ 3 := by
  constructor
  · simp only [knottedCoreAux, pow_succ, pow_zero, one_mul, Complex.add_re, Complex.sub_re,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_im, zero_mul, sub_zero,
      Complex.conj_re, Complex.conj_im, mul_neg, neg_mul, neg_neg]
    ring
  · simp only [knottedCoreAux, pow_succ, pow_zero, one_mul, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re, zero_mul, add_zero,
      Complex.conj_re, Complex.conj_im, mul_neg, neg_mul, neg_neg]
    ring

/-- On the unit circle the function `u` has norm at least `1`: there
`‖u‖² = 1 + 4 (1 + c) ((1 + c²) / 2 + 32 (1 - c²) (c - 1 / 8)²)` with `c` the real part. -/
theorem one_le_norm_knottedCoreAux (z : Circle) : 1 ≤ ‖knottedCoreAux z‖ := by
  obtain ⟨hc, -, hcs⟩ := circle_re_im z
  obtain ⟨hX, hY⟩ := knottedCoreAux_re_im z
  have hN : Complex.normSq (knottedCoreAux z) = 1 + 4 * (1 + (z : ℂ).re) *
      ((1 + (z : ℂ).re ^ 2) / 2 + 32 * (1 - (z : ℂ).re ^ 2) * ((z : ℂ).re - 1 / 8) ^ 2) := by
    rw [Complex.normSq_apply, hX, hY]
    linear_combination (5 + 5 * (z : ℂ).im ^ 2 + 4 * (z : ℂ).im ^ 4 - 28 * (z : ℂ).re -
      28 * (z : ℂ).re * (z : ℂ).im ^ 2 + 101 * (z : ℂ).re ^ 2 +
      8 * (z : ℂ).re ^ 2 * (z : ℂ).im ^ 2 + 132 * (z : ℂ).re ^ 3 + 4 * (z : ℂ).re ^ 4) * hcs
  have h1 : 1 ≤ Complex.normSq (knottedCoreAux z) := by
    rw [hN]
    have hc' := abs_le.1 hc
    have h2 : 0 ≤ 1 - (z : ℂ).re ^ 2 := by nlinarith
    have h3 : 0 ≤ (1 + (z : ℂ).re ^ 2) / 2 +
        32 * (1 - (z : ℂ).re ^ 2) * ((z : ℂ).re - 1 / 8) ^ 2 := by positivity
    have h4 : 0 ≤ 4 * (1 + (z : ℂ).re) * ((1 + (z : ℂ).re ^ 2) / 2 +
        32 * (1 - (z : ℂ).re ^ 2) * ((z : ℂ).re - 1 / 8) ^ 2) :=
      mul_nonneg (by linarith) h3
    linarith
  rw [Complex.normSq_eq_norm_sq] at h1
  nlinarith [norm_nonneg (knottedCoreAux z)]

/-- On the unit circle the function `u` does not vanish. -/
theorem knottedCoreAux_ne_zero (z : Circle) : knottedCoreAux z ≠ 0 := by
  intro h
  have h1 := one_le_norm_knottedCoreAux z
  rw [h, norm_zero] at h1
  linarith

/-- The function `u` is continuous. -/
theorem continuous_knottedCoreAux : Continuous knottedCoreAux := by
  unfold knottedCoreAux
  exact ((continuous_const.mul (continuous_id.pow 2)).sub
    (continuous_const.mul (Complex.continuous_conj.pow 2))).add
    (continuous_const.mul (continuous_id.pow 3))

/-- On the unit circle the segment from `z` to `u z` avoids the origin: the identity map of the
circle is homotopic to the direction of `u`. -/
theorem segment_knottedCoreAux_ne_zero (t : unitInterval) (z : Circle) :
    ((1 - (t : ℝ) : ℝ) : ℂ) * (z : ℂ) + ((t : ℝ) : ℂ) * knottedCoreAux z ≠ 0 := by
  obtain ⟨-, -, hcs⟩ := circle_re_im z
  obtain ⟨hX, hY⟩ := knottedCoreAux_re_im z
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.zero_re] at hre
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.zero_im] at him
  rw [hX] at hre
  rw [hY] at him
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have key : (t : ℝ) * ((z : ℂ).im * (8 * (z : ℂ).re ^ 2 + 4 * (z : ℂ).re + 1)) = 0 := by
    linear_combination (z : ℂ).re * him - (z : ℂ).im * hre -
      (t : ℝ) * ((z : ℂ).im + 4 * (z : ℂ).re * (z : ℂ).im) * hcs
  have hq : 0 < 8 * (z : ℂ).re ^ 2 + 4 * (z : ℂ).re + 1 := by
    nlinarith [sq_nonneg (4 * (z : ℂ).re + 1)]
  rcases mul_eq_zero.1 key with ht | hs
  · rw [ht] at hre him
    have hc0 : (z : ℂ).re = 0 := by linarith
    have hs0 : (z : ℂ).im = 0 := by linarith
    rw [hc0, hs0] at hcs
    norm_num at hcs
  · have hs0 : (z : ℂ).im = 0 := by
      rcases mul_eq_zero.1 hs with h1 | h1
      · exact h1
      · linarith
    rw [hs0] at hcs hre
    have hc1 : ((z : ℂ).re - 1) * ((z : ℂ).re + 1) = 0 := by linear_combination hcs
    rcases mul_eq_zero.1 hc1 with h1 | h1
    · have hc : (z : ℂ).re = 1 := by linarith
      rw [hc] at hre
      linarith
    · have hc : (z : ℂ).re = -1 := by linarith
      rw [hc] at hre
      linarith

/-- The knotted core, a closed curve in the solid torus `S¹ × D²`:
`z ↦ (u / ‖u‖, z³ / (2 ‖u‖))` with `u = 3 z² - 2 z̄² + 2 z³`. -/
noncomputable def knottedCoreCurve (z : Circle) : Circle × closedBall (0 : ℂ) 1 :=
  (direction (knottedCoreAux z), ⟨(z : ℂ) ^ 3 / (2 * (‖knottedCoreAux z‖ : ℂ)), by
    have h1 := one_le_norm_knottedCoreAux z
    rw [mem_closedBall_zero_iff, norm_div, norm_pow, Circle.norm_coe, one_pow, norm_mul,
      Complex.norm_real, norm_norm, Complex.norm_ofNat, div_le_one (by linarith)]
    linarith⟩)

/-- The circle coordinate of the knotted core. -/
theorem knottedCoreCurve_fst (z : Circle) :
    (knottedCoreCurve z).1 = direction (knottedCoreAux z) := rfl

/-- The disc coordinate of the knotted core. -/
theorem knottedCoreCurve_snd (z : Circle) :
    ((knottedCoreCurve z).2 : ℂ) = (z : ℂ) ^ 3 / (2 * (‖knottedCoreAux z‖ : ℂ)) := rfl

/-- The knotted core lies on or inside the torus of radius `1 / 2`. -/
theorem norm_knottedCoreCurve_snd_le (z : Circle) : ‖((knottedCoreCurve z).2 : ℂ)‖ ≤ 1 / 2 := by
  have h1 := one_le_norm_knottedCoreAux z
  rw [knottedCoreCurve_snd, norm_div, norm_pow, Circle.norm_coe, one_pow, norm_mul,
    Complex.norm_real, norm_norm, Complex.norm_ofNat, div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- The knotted core is a continuous curve. -/
theorem continuous_knottedCoreCurve : Continuous knottedCoreCurve := by
  have hu : Continuous fun z : Circle => knottedCoreAux z :=
    continuous_knottedCoreAux.comp continuous_subtype_val
  refine (continuous_direction_comp hu knottedCoreAux_ne_zero).prodMk
    (Continuous.subtype_mk ?_ _)
  refine ((continuous_subtype_val (p := fun z : ℂ => z ∈ Submonoid.unitSphere ℂ)).pow 3).div
    (continuous_const.mul (Complex.continuous_ofReal.comp hu.norm)) fun z => ?_
  exact mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (knottedCoreAux_ne_zero z)))

/-- The tube carries the knotted core to the trefoil. -/
theorem knottedCoreTube_knottedCoreCurve (z : Circle) :
    knottedCoreTube (knottedCoreCurve z) = SphereTrefoil.curve z := by
  have hu0 := knottedCoreAux_ne_zero z
  have hn : (‖knottedCoreAux z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu0)
  refine (knottedCoreTube_eq_iff _ _).2 ⟨‖knottedCoreAux z‖, norm_pos_iff.2 hu0, ?_, ?_⟩
  · have h1 : (‖knottedCoreAux z‖ : ℂ) * (((knottedCoreCurve z).1 : ℂ) -
        4 * ((knottedCoreCurve z).2 : ℂ)) = knottedCoreAux z - 2 * (z : ℂ) ^ 3 := by
      rw [knottedCoreCurve_fst, knottedCoreCurve_snd, coe_direction hu0]
      field_simp
      ring
    have h2 : knottedCoreAux z - 2 * (z : ℂ) ^ 3 =
        3 * (z : ℂ) ^ 2 - 2 * starRingEnd ℂ ((z : ℂ) ^ 2) := by
      rw [map_pow]
      unfold knottedCoreAux
      ring
    rw [SphereTrefoil.zOne_curve, ← shear_ofReal_mul, h1, h2, shear_three_mul_sub]
  · rw [SphereTrefoil.zTwo_curve, knottedCoreCurve_snd]
    field_simp

/-- The tube carries the image of the knotted core onto the trefoil. -/
theorem knottedCoreTube_image_range_knottedCoreCurve :
    knottedCoreTube '' range knottedCoreCurve = range SphereTrefoil.curve := by
  rw [← range_comp]
  exact congrArg range (funext knottedCoreTube_knottedCoreCurve)

/-- The knotted core is a tame knot of the solid torus: the tube carries it to the trefoil, a
tame knot of the sphere. -/
theorem exists_isTube_range_knottedCoreCurve : ∃ ν, IsTube (range knottedCoreCurve) ν := by
  refine exists_isTube_of_exists_isTube_image isEmbedding_knottedCoreTube ?_ ?_
  · rintro _ ⟨z, rfl⟩
    exact lt_of_le_of_lt (norm_knottedCoreCurve_snd_le z) (by norm_num)
  · rw [knottedCoreTube_image_range_knottedCoreCurve]
    exact IsTame.of_isEmbedding SphereTrefoil.isEmbedding_tube SphereTrefoil.tube_image_core

/-- The knotted core is homotopic to the core circle `z ↦ (z, 0)` of the solid torus. -/
theorem exists_homotopy_core_knottedCoreCurve :
    ∃ H : unitInterval × Circle → Circle × closedBall (0 : ℂ) 1, Continuous H ∧
      (∀ z, (H (0, z)).1 = z ∧ ((H (0, z)).2 : ℂ) = 0) ∧ ∀ z, H (1, z) = knottedCoreCurve z := by
  have hmem : ∀ q : unitInterval × Circle,
      ((q.1 : ℝ) : ℂ) * ((knottedCoreCurve q.2).2 : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    intro q
    have h1 := norm_knottedCoreCurve_snd_le q.2
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg q.1.2.1]
    nlinarith [q.1.2.2, q.1.2.1, norm_nonneg ((knottedCoreCurve q.2).2 : ℂ)]
  have hseg : Continuous fun q : unitInterval × Circle =>
      ((1 - (q.1 : ℝ) : ℝ) : ℂ) * (q.2 : ℂ) + ((q.1 : ℝ) : ℂ) * knottedCoreAux q.2 := by
    have h1 : Continuous fun q : unitInterval × Circle => ((q.1 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
    have h2 : Continuous fun q : unitInterval × Circle => (q.2 : ℂ) :=
      continuous_subtype_val.comp continuous_snd
    have h3 : Continuous fun q : unitInterval × Circle => ((1 - (q.1 : ℝ) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
    exact (h3.mul h2).add (h1.mul (continuous_knottedCoreAux.comp h2))
  refine ⟨fun q => (direction (((1 - (q.1 : ℝ) : ℝ) : ℂ) * (q.2 : ℂ) +
      ((q.1 : ℝ) : ℂ) * knottedCoreAux q.2),
      ⟨((q.1 : ℝ) : ℂ) * ((knottedCoreCurve q.2).2 : ℂ), hmem q⟩), ?_, fun z => ⟨?_, ?_⟩,
      fun z => ?_⟩
  · refine (continuous_direction_comp hseg
      fun q => segment_knottedCoreAux_ne_zero q.1 q.2).prodMk (Continuous.subtype_mk ?_ _)
    exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp (continuous_snd.comp
        (continuous_knottedCoreCurve.comp continuous_snd)))
  · change direction (((1 - ((0 : unitInterval) : ℝ) : ℝ) : ℂ) * (z : ℂ) +
      (((0 : unitInterval) : ℝ) : ℂ) * knottedCoreAux z) = z
    rw [Set.Icc.coe_zero, sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
      add_zero, direction_coe]
  · change (((0 : unitInterval) : ℝ) : ℂ) * ((knottedCoreCurve z).2 : ℂ) = 0
    rw [Set.Icc.coe_zero, Complex.ofReal_zero, zero_mul]
  · refine Prod.ext ?_ (Subtype.ext ?_)
    · change direction (((1 - ((1 : unitInterval) : ℝ) : ℝ) : ℂ) * (z : ℂ) +
        (((1 : unitInterval) : ℝ) : ℂ) * knottedCoreAux z) = direction (knottedCoreAux z)
      rw [Set.Icc.coe_one, sub_self, Complex.ofReal_zero, zero_mul, zero_add,
        Complex.ofReal_one, one_mul]
    · change (((1 : unitInterval) : ℝ) : ℂ) * ((knottedCoreCurve z).2 : ℂ) =
        ((knottedCoreCurve z).2 : ℂ)
      rw [Set.Icc.coe_one, Complex.ofReal_one, one_mul]

/-- The knotted core is contained in no embedded ball of the solid torus: it is not inside the
image of any embedding of the closed unit ball of a real normed space, since it winds once
around the solid torus. -/
theorem not_range_knottedCoreCurve_subset_range {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {b : closedBall (0 : E) 1 → Circle × closedBall (0 : ℂ) 1}
    (hb : IsEmbedding b) : ¬ range knottedCoreCurve ⊆ range b := by
  obtain ⟨H, hH, h0, h1⟩ := exists_homotopy_core_knottedCoreCurve
  exact not_range_subset_range_of_fst_homotopic_zpow (n := 1) one_ne_zero
    continuous_knottedCoreCurve (fun q => (H q).1) (continuous_fst.comp hH)
    (fun z => by rw [(h0 z).1, zpow_one]) (fun z => by rw [h1 z]) hb

/-- The image of the knotted core: the points `(r u, r z³ / 2)` of the solid torus with `z` on
the unit circle, `u = 3 z² - 2 z̄² + 2 z³` and `r` positive. -/
theorem range_knottedCoreCurve_eq_setOf :
    range knottedCoreCurve = {p : Circle × closedBall (0 : ℂ) 1 | ∃ (z : Circle) (r : ℝ), 0 < r ∧
      (p.1 : ℂ) = r * (3 * (z : ℂ) ^ 2 - 2 * (starRingEnd ℂ (z : ℂ)) ^ 2 + 2 * (z : ℂ) ^ 3) ∧
        (p.2 : ℂ) = r * (z : ℂ) ^ 3 / 2} := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    have hu0 := knottedCoreAux_ne_zero z
    have hn : (‖knottedCoreAux z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu0)
    refine ⟨z, ‖knottedCoreAux z‖⁻¹, inv_pos.2 (norm_pos_iff.2 hu0), ?_, ?_⟩
    · rw [knottedCoreCurve_fst, coe_direction hu0]
      change knottedCoreAux z / _ = _ * knottedCoreAux z
      push_cast
      field_simp
    · rw [knottedCoreCurve_snd]
      push_cast
      field_simp
  · rintro ⟨z, r, hr, h1, h2⟩
    obtain ⟨hr', hp1⟩ := eq_direction_of_coe_eq_mul (w := knottedCoreAux z) hr h1
    refine ⟨z, Prod.ext hp1.symm (Subtype.ext ?_)⟩
    have hu0 := knottedCoreAux_ne_zero z
    have hn : (‖knottedCoreAux z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu0)
    rw [knottedCoreCurve_snd, h2, hr']
    push_cast
    field_simp

/-- The knotted core meets the meridian disc `{1} × D²` of the solid torus in the single point
`(1, 1 / 6)`. -/
theorem range_knottedCoreCurve_inter_eq :
    range knottedCoreCurve ∩ {p | p.1 = 1} = {knottedCoreCurve 1} := by
  ext p
  constructor
  · rintro ⟨⟨z, rfl⟩, hz⟩
    have hu0 := knottedCoreAux_ne_zero z
    have hn : (‖knottedCoreAux z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu0)
    have hdir : (direction (knottedCoreAux z) : ℂ) = 1 := by
      have hz' : (knottedCoreCurve z).1 = 1 := hz
      rw [← knottedCoreCurve_fst, hz']
      rfl
    rw [coe_direction hu0, div_eq_one_iff_eq hn] at hdir
    obtain ⟨-, -, hcs⟩ := circle_re_im z
    obtain ⟨hX, hY⟩ := knottedCoreAux_re_im z
    have h1 := one_le_norm_knottedCoreAux z
    have hre : (knottedCoreAux z).re = ‖knottedCoreAux z‖ := by
      have h2 := congrArg Complex.re hdir
      rwa [Complex.ofReal_re] at h2
    have him : (knottedCoreAux z).im = 0 := by
      have h2 := congrArg Complex.im hdir
      rwa [Complex.ofReal_im] at h2
    rw [hX] at hre
    rw [hY] at him
    have key : (z : ℂ).im * (4 * (z : ℂ).re ^ 2 + 5 * (z : ℂ).re - 1) = 0 := by
      linear_combination (1 / 2) * him + (z : ℂ).im * hcs
    have hz1 : z = 1 := by
      rcases mul_eq_zero.1 key with hs | hq
      · rw [hs] at hcs hre
        have hc1 : ((z : ℂ).re - 1) * ((z : ℂ).re + 1) = 0 := by linear_combination hcs
        have hc : (z : ℂ).re = 1 := by
          rcases mul_eq_zero.1 hc1 with h2 | h2
          · linarith
          · have hc : (z : ℂ).re = -1 := by linarith
            rw [hc] at hre
            linarith
        exact Circle.coe_injective (Complex.ext hc hs)
      · exfalso
        have hneg : (z : ℂ).re ^ 2 - (z : ℂ).im ^ 2 + 2 * (z : ℂ).re ^ 3 -
            6 * (z : ℂ).re * (z : ℂ).im ^ 2 =
              -(8 * (z : ℂ).re ^ 2 + 4 * (z : ℂ).re + 1) := by
          linear_combination (2 * (z : ℂ).re) * hq + (-1 - 6 * (z : ℂ).re) * hcs
        nlinarith [sq_nonneg (4 * (z : ℂ).re + 1)]
    rw [hz1]
    rfl
  · rintro rfl
    refine ⟨⟨1, rfl⟩, ?_⟩
    have h3 : knottedCoreAux ((1 : Circle) : ℂ) = 3 := by
      rw [Circle.coe_one]
      simp only [knottedCoreAux, map_one, one_pow, mul_one]
      norm_num
    change (knottedCoreCurve 1).1 = 1
    rw [knottedCoreCurve_fst, h3]
    apply Circle.coe_injective
    rw [coe_direction (by norm_num)]
    simp

/-- The image of the knotted core under the tube `SphereTrefoil.tube` around the trefoil: the
points of the sphere that are positive multiples of `(u² (‖u‖ + z³ / 4), u³)`, for `z` on the
unit circle and `u = 3 z² - 2 z̄² + 2 z³`. -/
theorem tube_image_range_knottedCoreCurve :
    SphereTrefoil.tube '' range knottedCoreCurve =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∃ (z : Circle) (u : ℂ) (c : ℝ),
        u = 3 * (z : ℂ) ^ 2 - 2 * (starRingEnd ℂ (z : ℂ)) ^ 2 + 2 * (z : ℂ) ^ 3 ∧ 0 < c ∧
          (⟨x.1 0, x.1 1⟩ : ℂ) = c * (u ^ 2 * ((‖u‖ : ℂ) + (z : ℂ) ^ 3 / 4)) ∧
            (⟨x.1 2, x.1 3⟩ : ℂ) = c * u ^ 3} := by
  ext x
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, hx⟩
    obtain ⟨c, hc, h1, h2⟩ := (SphereTrefoil.tube_eq_iff _ _).1 hx
    have hu0 := knottedCoreAux_ne_zero z
    have hn : (‖knottedCoreAux z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu0)
    have hpos : 0 < ‖knottedCoreAux z‖ := norm_pos_iff.2 hu0
    refine ⟨z, knottedCoreAux z, c / ‖knottedCoreAux z‖ ^ 3, rfl, by positivity, ?_, ?_⟩
    · rw [h1, knottedCoreCurve_fst, knottedCoreCurve_snd, coe_direction hu0]
      push_cast
      field_simp
      ring
    · rw [h2, knottedCoreCurve_fst, coe_direction hu0]
      push_cast
      field_simp
  · rintro ⟨z, u, c, hu, hc, h1, h2⟩
    have hu' : u = knottedCoreAux z := hu
    subst hu'
    have hu0 := knottedCoreAux_ne_zero z
    have hn : (‖knottedCoreAux z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu0)
    have hpos : 0 < ‖knottedCoreAux z‖ := norm_pos_iff.2 hu0
    refine ⟨knottedCoreCurve z, ⟨z, rfl⟩,
      (SphereTrefoil.tube_eq_iff _ _).2 ⟨c * ‖knottedCoreAux z‖ ^ 3, by positivity, ?_, ?_⟩⟩
    · rw [h1, knottedCoreCurve_fst, knottedCoreCurve_snd, coe_direction hu0]
      push_cast
      field_simp
      ring
    · rw [h2, knottedCoreCurve_fst, coe_direction hu0]
      push_cast
      field_simp

end Knot.Pattern
