/-
Coordinates about the circles of latitude on the projective plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Latitude

/-!
# Coordinates about the circles of latitude

A point near a circle of latitude is given by an angle and a place in a slice.  The place is a
smooth function on the lines on which none of the first two coordinates vanishes, and the angle is
unique up to half turns.

## Main results

* `FurtherProofs.InstantonKnot.contMDiffOn_latitudeMap`,
  `FurtherProofs.InstantonKnot.contMDiffOn_latitudeCoord`: the coordinates are smooth.
* `FurtherProofs.InstantonKnot.latitudeCoord_latitudeMap`,
  `FurtherProofs.InstantonKnot.exists_latitudeMap_eq`: they are inverse to each other.
* `FurtherProofs.InstantonKnot.latitudeMap_eq_iff`: the angles of a point.
* `FurtherProofs.InstantonKnot.isClosed_latitudeTube`: the tubes are closed.
-/

open scoped Manifold ContDiff
open Set Manifold Kirby

namespace FurtherProofs.InstantonKnot

variable {t r : ℝ} {y : EuclideanSpace ℝ (Fin 3)} {x : ProjectivePlane}

/-- The squared length of the second coordinate of a unit vector of the line of a point. -/
private def second (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ := t - latitudeScale t * y 0

/-- The squared length of the first coordinate of a unit vector of the line of a point. -/
private def first (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 - second t y - latitudeScale t * (y 1 ^ 2 + y 2 ^ 2)

private theorem latitudeScale_pos (ht : t ∈ Ioo 0 1) : 0 < latitudeScale t :=
  mul_pos (mul_pos four_pos ht.1) (sub_pos.2 ht.2)

private theorem second_pos (ht : t ∈ Ioo 0 1) (hy : ‖y‖ < 1 / 8) : 0 < second t y := by
  have h1 := (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le y 0)
  have h2 := (abs_le.1 h1).2
  have h3 : second t y = t * (1 - 4 * (1 - t) * y 0) := by
    rw [second, latitudeScale]
    ring
  rw [h3]
  refine mul_pos ht.1 ?_
  nlinarith [ht.1, ht.2]

private theorem first_pos (ht : t ∈ Ioo 0 1) (hy : ‖y‖ < 1 / 8) : 0 < first t y := by
  have h1 := (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le y 0)
  have h2 := (abs_le.1 h1).1
  have h3 : first t y = (1 - t) * (1 + 4 * t * (y 0 - (y 1 ^ 2 + y 2 ^ 2))) := by
    rw [first, second, latitudeScale]
    ring
  have h4 : y 1 ^ 2 + y 2 ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    nlinarith [sq_nonneg (y 0)]
  rw [h3]
  refine mul_pos (sub_pos.2 ht.2) ?_
  nlinarith [ht.1, ht.2, norm_nonneg y]

private theorem latitudeMap_eq (t : ℝ) (v : ℝ × EuclideanSpace ℝ (Fin 3)) :
    latitudeMap t v = ProjectivePlane.chartInv 0 (toR4
      (Complex.exp (2 * v.1 * Complex.I) * √(second t v.2 / first t v.2),
        √(latitudeScale t / first t v.2) * (v.2 2 + v.2 1 * Complex.I))) := by
  simp only [latitudeMap, latitudeTurn, latitudePoint, ProjectivePlane.chartFun_chartInv,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

private theorem norm_sq_eq {a b : ℝ} {z w : ℂ} (hz : ‖z‖ = 1) :
    ‖(!₂[(a : ℂ), b * z, w] : EuclideanSpace ℂ (Fin 3))‖ ^ 2 = a ^ 2 + b ^ 2 + ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [hz]

/-- The unit vector in the line of a point. -/
private theorem exists_lift_eq (hx : x ∈ latitudeCover.source none) :
    ∃ (a b : ℝ) (z w : ℂ) (h : ![(a : ℂ), b * z, w] ≠ 0), 0 < a ∧ 0 < b ∧ ‖z‖ = 1 ∧
      ‖(!₂[(a : ℂ), b * z, w] : EuclideanSpace ℂ (Fin 3))‖ = 1 ∧
        ProjectivePlane.mk ⟨![(a : ℂ), b * z, w], h⟩ = x ∧
          latitudeCover.lift none x planeBasis.point = !₂[(a : ℂ), b * z, w] := by
  obtain ⟨c, s, ρ, z, w, h, hc, hs, hcs, hρ, hz, hw, rfl⟩ := exists_mk_eq_of_mem hx
  have h1 : latitudeCover.lift none (ProjectivePlane.mk ⟨_, h⟩) planeBasis.point =
      !₂[((ρ * c : ℝ) : ℂ), (ρ * s : ℝ) * z, w] := by
    rw [latitudeCover_lift_none hc hs hcs hρ hz hw]
    simp [planeBasis]
  have h2 : ![((ρ * c : ℝ) : ℂ), (ρ * s : ℝ) * z, w] = ![(ρ * c : ℂ), ρ * s * z, w] := by
    push_cast
    rfl
  refine ⟨ρ * c, ρ * s, z, w, h2 ▸ h, mul_pos hρ hc, mul_pos hρ hs, hz, ?_, ?_, h1⟩
  · rw [← h1, LinearIsometryEquiv.norm_map, planeBasis.norm_point]
  · simp only [h2]

/-- A unit vector with a positive first coordinate is the one that belongs to its line. -/
private theorem lift_none_mk {v : Fin 3 → ℂ} (hv : v ≠ 0)
    (h1 : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 3))‖ = 1) {r : ℝ} (hr : 0 < r) (h0 : v 0 = r)
    (h2 : v 1 ≠ 0) : latitudeCover.lift none (ProjectivePlane.mk ⟨v, hv⟩) planeBasis.point =
      WithLp.toLp 2 v := by
  obtain ⟨a, b, z, w, h, ha, -, -, h3, h4, h5⟩ := exists_lift_eq
    (x := ProjectivePlane.mk ⟨v, hv⟩) ⟨ProjectivePlane.mk_mem_affine.2
      (h0.trans_ne (Complex.ofReal_ne_zero.2 hr.ne')), ProjectivePlane.mk_mem_affine.2 h2⟩
  rw [h5, ← lift_planeCover_point h h3 (i := 0) ha rfl, h4, lift_planeCover_point hv h1 hr h0]

/-- The homogeneous coordinates of a point near the circle. -/
private theorem exists_eq_mk {v : ℝ × EuclideanSpace ℝ (Fin 3)} (h1 : 0 < second t v.2)
    (h2 : 0 < first t v.2) (h3 : 0 < latitudeScale t) :
    ∃ h, latitudeMap t v = ProjectivePlane.mk ⟨![(√(first t v.2) : ℂ),
      √(second t v.2) * Complex.exp (2 * v.1 * Complex.I),
        √(latitudeScale t) * (v.2 2 + v.2 1 * Complex.I)], h⟩ := by
  have h : (√(first t v.2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 h2).ne'
  refine ⟨fun h4 => h (congrFun h4 0), ?_⟩
  rw [latitudeMap_eq]
  refine (ProjectivePlane.mk_eq_mk_iff.2 ⟨√(first t v.2), funext fun k => ?_⟩).symm
  show (√(first t v.2) : ℂ) * ProjectivePlane.vec 0
    (Complex.exp (2 * v.1 * Complex.I) * √(second t v.2 / first t v.2),
      √(latitudeScale t / first t v.2) * (v.2 2 + v.2 1 * Complex.I)) k = _
  rw [Real.sqrt_div h1.le, Real.sqrt_div h3.le]
  fin_cases k
  · simp [ProjectivePlane.vec]
  · simp [ProjectivePlane.vec]
    field_simp
  · simp [ProjectivePlane.vec]
    field_simp

/-- A point with given coordinates and its unit vector. -/
private theorem lift_latitudeMap {v : ℝ × EuclideanSpace ℝ (Fin 3)} (h1 : 0 < second t v.2)
    (h2 : 0 < first t v.2) (h3 : 0 < latitudeScale t) :
    latitudeMap t v ∈ latitudeCover.source none ∧
      latitudeCover.lift none (latitudeMap t v) planeBasis.point =
        !₂[(√(first t v.2) : ℂ), √(second t v.2) * Complex.exp (2 * v.1 * Complex.I),
          √(latitudeScale t) * (v.2 2 + v.2 1 * Complex.I)] := by
  obtain ⟨h4, h5⟩ := exists_eq_mk h1 h2 h3
  have h6 : (√(first t v.2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 h2).ne'
  have h7 : √(second t v.2) * Complex.exp (2 * v.1 * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 h1).ne') (Complex.exp_ne_zero _)
  rw [h5]
  refine ⟨⟨ProjectivePlane.mk_mem_affine.2 h6, ProjectivePlane.mk_mem_affine.2 h7⟩,
    lift_none_mk h4 ?_ (Real.sqrt_pos.2 h2) rfl h7⟩
  have e1 : ‖Complex.exp (2 * v.1 * Complex.I)‖ = 1 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have e2 : ‖(√(latitudeScale t) * (v.2 2 + v.2 1 * Complex.I) : ℂ)‖ ^ 2 =
      latitudeScale t * (v.2 1 ^ 2 + v.2 2 ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    linear_combination (v.2 1 ^ 2 + v.2 2 ^ 2) * Real.sq_sqrt h3.le
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_sq_eq e1, e2,
    Real.sq_sqrt h1.le, Real.sq_sqrt h2.le, first]
  ring

/-- **The homogeneous coordinates** of a point near the circle, in the form which is used for the
lifts. -/
theorem exists_latitudeMap_eq_mk (ht : t ∈ Ioo 0 1) (hy : ‖y‖ < 1 / 8) (s : ℝ) {a c ρ : ℝ}
    (ha : a = t - latitudeScale t * y 0)
    (hc : c = 1 - a - latitudeScale t * (y 1 ^ 2 + y 2 ^ 2)) (hρ : ρ = √(a + c)) :
    0 < a ∧ 0 < c ∧ ∃ h, latitudeMap t (s, y) = ProjectivePlane.mk
      ⟨![(ρ * (√c / ρ : ℝ) : ℂ), ρ * (√a / ρ : ℝ) * Complex.exp (2 * s * Complex.I),
        √(latitudeScale t) * (y 2 + y 1 * Complex.I)], h⟩ := by
  have h1 : 0 < a := ha ▸ second_pos ht hy
  have h2 : 0 < c := hc ▸ ha ▸ first_pos ht hy
  have h3 : ρ ≠ 0 := hρ ▸ (Real.sqrt_pos.2 (add_pos h1 h2)).ne'
  refine ⟨h1, h2, ?_⟩
  have h4 (b : ℝ) : (ρ * (√b / ρ : ℝ) : ℂ) = √b := by
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ h3]
  rw [h4, h4, hc, ha]
  exact exists_eq_mk (v := (s, y)) (second_pos ht hy) (first_pos ht hy)
    (latitudeScale_pos ht)

/-- The angle of a point is only unique up to half turns. -/
theorem latitudeMap_add_pi (t s : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    latitudeMap t (s + Real.pi, y) = latitudeMap t (s, y) := by
  have h : Complex.exp (2 * (s + Real.pi : ℝ) * Complex.I) = Complex.exp (2 * s * Complex.I) :=
    (congrArg Complex.exp (by push_cast; ring)).trans (Complex.exp_periodic _)
  rw [latitudeMap_eq, latitudeMap_eq, h]

/-- **The coordinates** about a circle of latitude are smooth. -/
theorem contMDiffOn_latitudeMap (ht : t ∈ Ioo 0 1) :
    ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓡 4) ∞ (latitudeMap t) {v | ‖v.2‖ < 1 / 8} := by
  intro v hv
  have hy (i : Fin 3) : ContDiff ℝ ∞ fun v : ℝ × EuclideanSpace ℝ (Fin 3) => v.2 i := by fun_prop
  have h1 : ContDiff ℝ ∞ fun v : ℝ × EuclideanSpace ℝ (Fin 3) => second t v.2 := by
    unfold second
    fun_prop
  have h2 : ContDiff ℝ ∞ fun v : ℝ × EuclideanSpace ℝ (Fin 3) => first t v.2 := by
    unfold first second
    fun_prop
  have h3 := first_pos ht hv
  have hr {f : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiffAt ℝ ∞ f v) :
      ContDiffAt ℝ ∞ (fun u => (f u : ℂ)) v :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp v hf
  have h4 := hr ((h1.contDiffAt.div h2.contDiffAt h3.ne').sqrt (div_pos (second_pos ht hv) h3).ne')
  have h5 := hr ((contDiffAt_const.div h2.contDiffAt h3.ne').sqrt
    (div_pos (latitudeScale_pos ht) h3).ne')
  have h6 : ContDiffAt ℝ ∞ (fun v : ℝ × EuclideanSpace ℝ (Fin 3) =>
      Complex.exp (2 * v.1 * Complex.I)) v :=
    ((contDiffAt_const.mul (hr contDiffAt_fst)).mul contDiffAt_const).cexp
  have h7 := toR4.contDiff.contDiffAt.comp v ((h6.mul h4).prodMk (h5.mul
    ((hr (hy 2).contDiffAt).add
      ((hr (hy 1).contDiffAt).mul (contDiffAt_const (c := Complex.I))))))
  rw [funext (latitudeMap_eq t)]
  exact ((ProjectivePlane.contMDiff_chartInv 0).contMDiffAt.comp v
    h7.contMDiffAt).contMDiffWithinAt

theorem latitudeMap_mem_source (ht : t ∈ Ioo 0 1) (hy : ‖y‖ < 1 / 8) (s : ℝ) :
    latitudeMap t (s, y) ∈ latitudeCover.source none :=
  (lift_latitudeMap (v := (s, y)) (second_pos ht hy) (first_pos ht hy) (latitudeScale_pos ht)).1

/-- The place of a point with given coordinates. -/
theorem latitudeCoord_latitudeMap (ht : t ∈ Ioo 0 1) (hy : ‖y‖ < 1 / 8) (s : ℝ) :
    latitudeCoord t (latitudeMap t (s, y)) = y := by
  have h1 := second_pos ht hy
  have h2 := latitudeScale_pos ht
  have h3 := (lift_latitudeMap (v := (s, y)) h1 (first_pos ht hy) h2).2
  have h4 : ‖Complex.exp (2 * s * Complex.I)‖ = 1 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have h5 := (Real.sqrt_pos.2 h2).ne'
  have h6 : t - second t y = latitudeScale t * y 0 := sub_sub_cancel _ _
  rw [latitudeCoord, h3]
  ext i
  fin_cases i
  · simp [h4, Real.sq_sqrt h1.le, h6, h2.ne']
  · simp [h5]
  · simp [h5]

/-- The coordinates are unique up to half turns. -/
theorem latitudeMap_eq_iff (ht : t ∈ Ioo 0 1) {v w : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hv : ‖v.2‖ < 1 / 8) (hw : ‖w.2‖ < 1 / 8) :
    latitudeMap t v = latitudeMap t w ↔ v.2 = w.2 ∧ ∃ n : ℤ, w.1 = v.1 + n * Real.pi := by
  have h0 : (∃ n : ℤ, w.1 = v.1 + n * Real.pi) ↔
      Complex.exp (2 * w.1 * Complex.I) = Complex.exp (2 * v.1 * Complex.I) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine exists_congr fun n => ?_
    have h (a b : ℝ) : a = b ↔ 2 * (a : ℂ) * Complex.I = 2 * b * Complex.I := by
      simp
    rw [h]
    push_cast
    ring_nf
  rw [h0]
  have h2 := latitudeScale_pos ht
  constructor
  · intro h
    have h1 : v.2 = w.2 := by
      rw [← latitudeCoord_latitudeMap ht hv v.1, ← latitudeCoord_latitudeMap ht hw w.1]
      exact congrArg (latitudeCoord t) h
    refine ⟨h1, ?_⟩
    have h3 := second_pos ht hv
    have h4 := (lift_latitudeMap h3 (first_pos ht hv) h2).2
    rw [h, (lift_latitudeMap (second_pos ht hw) (first_pos ht hw) h2).2, h1] at h4
    have h5 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) => u 1) h4
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (h1 ▸ h3)).ne') h5
  · rintro ⟨h1, h3⟩
    rw [latitudeMap_eq, latitudeMap_eq, h1, h3]

/-- Every point outside two lines has coordinates. -/
theorem exists_latitudeMap_eq (ht : t ∈ Ioo 0 1) (hx : x ∈ latitudeCover.source none) :
    ∃ s, latitudeMap t (s, latitudeCoord t x) = x := by
  obtain ⟨a, b, z, w, -, ha, hb, hz, h1, -, h2⟩ := exists_lift_eq hx
  have h3 := latitudeScale_pos ht
  have h4 := (Real.sqrt_pos.2 h3).ne'
  have h5 : latitudeCoord t x = !₂[(t - b ^ 2) / latitudeScale t, w.im / √(latitudeScale t),
      w.re / √(latitudeScale t)] := by
    simp [latitudeCoord, h2, hz]
  have h6 : second t (latitudeCoord t x) = b ^ 2 := by
    rw [second, h5]
    show t - latitudeScale t * ((t - b ^ 2) / latitudeScale t) = b ^ 2
    rw [mul_div_cancel₀ _ h3.ne', sub_sub_cancel]
  have h7 : first t (latitudeCoord t x) = a ^ 2 := by
    rw [first, h6, h5]
    show 1 - b ^ 2 - latitudeScale t * ((w.im / √(latitudeScale t)) ^ 2 +
      (w.re / √(latitudeScale t)) ^ 2) = a ^ 2
    have e := norm_sq_eq (a := a) (b := b) (w := w) hz
    rw [h1, Complex.sq_norm, Complex.normSq_apply] at e
    rw [div_pow, div_pow, Real.sq_sqrt h3.le, ← add_div, mul_div_cancel₀ _ h3.ne']
    linarith
  obtain ⟨h8, h9⟩ := lift_latitudeMap (v := (z.arg / 2, latitudeCoord t x))
    (h6 ▸ pow_pos hb 2) (h7 ▸ pow_pos ha 2) h3
  refine ⟨z.arg / 2, eq_of_lift_latitudeCover_eq h8 hx (a := 1) ?_⟩
  rw [h9, h2, one_smul, h6, h7, Real.sqrt_sq ha.le, Real.sqrt_sq hb.le, h5]
  have h10 : Complex.exp (2 * (z.arg / 2 : ℝ) * Complex.I) = z := by
    have e := Complex.norm_mul_exp_arg_mul_I z
    rw [hz] at e
    simpa [mul_div_cancel₀] using e
  have h11 : (√(latitudeScale t) : ℂ) * ((w.re / √(latitudeScale t) : ℝ) +
      (w.im / √(latitudeScale t) : ℝ) * Complex.I) = w := by
    have h12 : (√(latitudeScale t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h4
    push_cast
    field_simp
    exact Complex.re_add_im w
  simp only [h10]
  congr 4

/-- The place in the slice is smooth. -/
theorem contMDiffOn_latitudeCoord (t : ℝ) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (latitudeCoord t)
      (latitudeCover.source none) := by
  have hn (i : Fin 3) : ContDiff ℝ ∞ fun u : EuclideanSpace ℂ (Fin 3) => u i := by fun_prop
  have h : ContDiff ℝ ∞ fun u : EuclideanSpace ℂ (Fin 3) =>
      (!₂[(t - ‖u 1‖ ^ 2) / latitudeScale t, (u 2).im / √(latitudeScale t),
        (u 2).re / √(latitudeScale t)] : EuclideanSpace ℝ (Fin 3)) := by
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i
    · exact (contDiff_const.sub ((hn 1).norm_sq ℝ)).div_const _
    · exact (Complex.imCLM.contDiff.comp (hn 2)).div_const _
    · exact (Complex.reCLM.contDiff.comp (hn 2)).div_const _
  exact h.contMDiff.comp_contMDiffOn (latitudeCover.contMDiffOn_lift none planeBasis.point)

/-- The points of the two lines are not near the circle. -/
private theorem sq_lt_of_eq (ht : t ∈ Ioo 0 1) (h0 : 0 ≤ r) (hr : r < 1 / 8) {a b : ℝ} (hb : 0 ≤ b)
    (h : a = 0 ∨ a + b = 1) :
    r ^ 2 < ((t - a) / latitudeScale t) ^ 2 + b / latitudeScale t := by
  have h1 := latitudeScale_pos ht
  have h2 : r * latitudeScale t < t * (1 - t) / 2 := by
    refine (mul_lt_mul_of_pos_right hr h1).trans_eq ?_
    rw [latitudeScale]
    ring
  have h3 : (r * latitudeScale t) ^ 2 < (t * (1 - t) / 2) ^ 2 :=
    pow_lt_pow_left₀ h2 (mul_nonneg h0 h1.le) two_ne_zero
  have h4 : (t * (1 - t) / 2) ^ 2 ≤ (t - a) ^ 2 + b * latitudeScale t := by
    have ht0 := ht.1.le
    have ht1 := sub_nonneg.2 ht.2.le
    rcases h with rfl | h
    · rw [sub_zero]
      refine le_add_of_le_of_nonneg (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity)
      nlinarith
    · have h5 : t * (1 - t) / 2 ≤ (1 - t) / 2 := by nlinarith [ht.2.le]
      have h6 : (t * (1 - t) / 2) ^ 2 ≤ ((1 - t) / 2) * (t * (1 - t) / 2) := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right h5 (by positivity)
      rcases le_total ((1 - t) / 2) b with h7 | h7
      · have h8 := mul_le_mul_of_nonneg_right h7 h1.le
        rw [latitudeScale] at h8 ⊢
        nlinarith [sq_nonneg (t - a), mul_nonneg ht1 (mul_nonneg ht0 ht1)]
      · have h8 : (1 - t) / 2 ≤ a - t := by linarith
        nlinarith [mul_nonneg hb h1.le]
  have h5 : ((t - a) / latitudeScale t) ^ 2 + b / latitudeScale t =
      ((t - a) ^ 2 + b * latitudeScale t) / latitudeScale t ^ 2 := by
    field_simp
  rw [h5, lt_div_iff₀ (pow_pos h1 2), ← mul_pow]
  exact h3.trans_le h4

/-- **The tubes** about a circle of latitude are closed. -/
theorem isClosed_latitudeTube (ht : t ∈ Ioo 0 1) (hr : r < 1 / 8) :
    IsClosed (latitudeTube t r) := by
  have hl := latitudeScale_pos ht
  rcases lt_or_ge r 0 with h0 | h0
  · rw [show latitudeTube t r = ∅ from eq_empty_of_forall_notMem fun x hx =>
      (hx.2.trans_lt h0).not_ge (norm_nonneg _)]
    exact isClosed_empty
  let f (i : Fin 3) : ProjectivePlane → ℝ := latitudeCover.cosineSq (EuclideanSpace.single i 1)
  have hf (i : Fin 3) : Continuous (f i) := (latitudeCover.contMDiff_cosineSq _).continuous
  have h1 {k : latitudeCover.Index} {x : ProjectivePlane} (hx : x ∈ latitudeCover.source k)
      (i : Fin 3) : f i x = ‖latitudeCover.lift k x planeBasis.point i‖ ^ 2 := by
    simp [f, ProjectiveCover.cosineSq_eq hx, EuclideanSpace.inner_single_left]
  have h2 : latitudeTube t r =
      {x | ((t - f 1 x) / latitudeScale t) ^ 2 + f 2 x / latitudeScale t ≤ r ^ 2} := by
    ext x
    rw [mem_ofPred_eq]
    by_cases hx : x ∈ latitudeCover.source none
    · have h3 : ‖latitudeCoord t x‖ ^ 2 =
          ((t - f 1 x) / latitudeScale t) ^ 2 + f 2 x / latitudeScale t := by
        rw [h1 hx, h1 hx, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, latitudeCoord,
          Complex.sq_norm (latitudeCover.lift none x planeBasis.point 2), Complex.normSq_apply]
        simp [div_pow, Real.sq_sqrt hl.le]
        ring
      rw [← h3, sq_le_sq₀ (norm_nonneg _) h0]
      exact and_iff_right hx
    · refine iff_of_false (fun h => hx h.1) (not_le.2 ?_)
      obtain ⟨i, hi⟩ := ProjectivePlane.exists_mem_affine x
      obtain ⟨v, hv, rfl, h3, s, hs, h4⟩ := exists_norm_eq_one hi
      have h5 (j : Fin 3) : f j (ProjectivePlane.mk ⟨v, hv⟩) = ‖v j‖ ^ 2 := by
        rw [h1 (k := some i) hi, latitudeCover_lift_some, lift_planeCover_point hv h3 hs h4]
      rw [h5, h5]
      refine sq_lt_of_eq ht h0 hr (by positivity) ?_
      by_cases h6 : v 1 = 0
      · exact .inl (by simp [h6])
      have h7 : v 0 = 0 := by
        by_contra h
        exact hx ⟨ProjectivePlane.mk_mem_affine.2 h, ProjectivePlane.mk_mem_affine.2 h6⟩
      have h8 := congrArg (· ^ 2) h3
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, h7] at h8
      exact .inr (by simpa using h8)
  rw [h2]
  exact isClosed_le ((((continuous_const.sub (hf 1)).div_const _).pow 2).add
    ((hf 2).div_const _)) continuous_const

end FurtherProofs.InstantonKnot
