/-
The collar of the Clifford annulus in the exterior of the trefoil.
-/
import Canon.Knot.TorusKnot
import Canon.Lemmas.Knot.CliffordCurves
import Canon.Lemmas.Knot.TrefoilCliffordAnnulus
import Canon.Lemmas.Knot.TrefoilPolarCoordinates
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The collar of the Clifford annulus of the trefoil

The Clifford torus meets the exterior of the trefoil `T(2, 3)` in an annulus.  In the coordinates
`Knot.TorusKnotTube.polar 2 3` of the sphere near the Clifford torus, the annulus is the set of
the points `(t, c)` with `ε/√2 ≤ c ≤ 2π/13 - ε/√2`, and the tube of the trefoil is the set of the
points `(t, c + i σ)` whose coordinate `c + i σ` is at distance less than `ε/√2` from a multiple
of `2π/13`.  Pushing the annulus off the Clifford torus by `σ`, and moving its two boundary
circles along the boundary of the tube, gives a product neighbourhood of the annulus in the
exterior: the point of the circle coordinate `e^{it}`, at the position `u ∈ [0, 1]` across the
annulus and at the level `s`, goes to the point with polar coordinates `(t, c + i σ)`, where
`σ = (ε/√2) s / 2` and `c` runs from `√((ε/√2)² - σ²)` to `2π/13 - √((ε/√2)² - σ²)`.

## Main results

* `Knot.TorusKnotTube.collarFun`: the collar, as a map of `S¹ × [0, 1] × ℝ` into `ℝ⁴`.
* `Knot.TorusKnotTube.collarFun_mem_exterior`, `Knot.TorusKnotTube.collarFun_injOn`: on the
  levels `|s| ≤ 1` the collar is injective, with values in the exterior of the trefoil.
* `Knot.TorusKnotTube.exists_collarFun_eq_iff`: the image of the levels `|s| < 1` is an open
  subset of the exterior.
* `Knot.TorusKnotTube.exists_cliffordCollar`: an open embedding of `S¹ × [0, 1] × ℝ` into the
  exterior of the trefoil whose level `0` is the Clifford annulus.
-/

open Set Metric Topology unitInterval Real

noncomputable section

namespace Knot.TorusKnotTube

/-- The displacement across the Clifford torus at the level `s` of the collar: `s` times half
the radius `ε/√2` of the tube of the trefoil. -/
def collarShift (s : ℝ) : ℝ := eps 2 3 / √2 / 2 * s

/-- The distance `√(r² - σ²)` along the torus displaced by `σ = collarShift s` from the knot to
the boundary of its tube of radius `r = ε/√2`. -/
def collarReach (s : ℝ) : ℝ := √((eps 2 3 / √2) ^ 2 - collarShift s ^ 2)

/-- The polar coordinate of the point of the collar at the position `u` across the annulus and
at the level `s`: its real part runs from `collarReach s` to `2π/13 - collarReach s`, from one
side of the tube to the other, and its imaginary part is `collarShift s`. -/
def collarCoord (u s : ℝ) : ℂ :=
  ⟨(1 - u) * collarReach s + u * (2 * π / 13 - collarReach s), collarShift s⟩

/-- The collar of the Clifford annulus, as a map into `ℝ⁴`: the point `((e^{it}, u), s)` goes to
the point with polar coordinates `(t, collarCoord u s)`. -/
def collarFun (y : (Circle × I) × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[cos (π / 4 - collarShift y.2) *
      ((y.1.1 ^ 3 * Circle.exp (-(2 * (collarCoord y.1.2 y.2).re)) : Circle) : ℂ).re,
    cos (π / 4 - collarShift y.2) *
      ((y.1.1 ^ 3 * Circle.exp (-(2 * (collarCoord y.1.2 y.2).re)) : Circle) : ℂ).im,
    sin (π / 4 - collarShift y.2) *
      ((y.1.1 ^ 2 * Circle.exp (3 * (collarCoord y.1.2 y.2).re) : Circle) : ℂ).re,
    sin (π / 4 - collarShift y.2) *
      ((y.1.1 ^ 2 * Circle.exp (3 * (collarCoord y.1.2 y.2).re) : Circle) : ℂ).im]

/-- The collar in the polar coordinates of the sphere near the Clifford torus. -/
theorem collarFun_exp (t : ℝ) (u : I) (s : ℝ) :
    collarFun ((Circle.exp t, u), s) = polar 2 3 (t, collarCoord u s) := by
  have h3 : Circle.exp t ^ 3 * Circle.exp (-(2 * (collarCoord u s).re)) =
      Circle.exp (3 * t - 2 * (collarCoord u s).re) := by
    rw [sub_eq_add_neg, Circle.exp_add]
    congr 1
    exact_mod_cast (Circle.exp_natCast_mul t 3).symm
  have h2 : Circle.exp t ^ 2 * Circle.exp (3 * (collarCoord u s).re) =
      Circle.exp (2 * t + 3 * (collarCoord u s).re) := by
    rw [Circle.exp_add]
    congr 1
    exact_mod_cast (Circle.exp_natCast_mul t 2).symm
  unfold collarFun polar
  simp only [h3, h2, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [euclidean_four_ext_iff]
  simp [collarCoord]

/-- The collar is continuous. -/
theorem continuous_collarFun : Continuous collarFun := by
  have hσ : Continuous fun y : (Circle × I) × ℝ => collarShift y.2 := by
    unfold collarShift; fun_prop
  have hR : Continuous fun y : (Circle × I) × ℝ => collarReach y.2 := by
    unfold collarReach collarShift; fun_prop
  have hx : Continuous fun y : (Circle × I) × ℝ => (collarCoord y.1.2 y.2).re := by
    unfold collarCoord
    simp only
    fun_prop
  have ha : Continuous fun y : (Circle × I) × ℝ =>
      ((y.1.1 ^ 3 * Circle.exp (-(2 * (collarCoord y.1.2 y.2).re)) : Circle) : ℂ) := by
    fun_prop
  have hb : Continuous fun y : (Circle × I) × ℝ =>
      ((y.1.1 ^ 2 * Circle.exp (3 * (collarCoord y.1.2 y.2).re) : Circle) : ℂ) := by
    fun_prop
  unfold collarFun
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (Real.continuous_cos.comp (continuous_const.sub hσ)).mul (Complex.continuous_re.comp ha)
  · exact (Real.continuous_cos.comp (continuous_const.sub hσ)).mul (Complex.continuous_im.comp ha)
  · exact (Real.continuous_sin.comp (continuous_const.sub hσ)).mul (Complex.continuous_re.comp hb)
  · exact (Real.continuous_sin.comp (continuous_const.sub hσ)).mul (Complex.continuous_im.comp hb)

/-- The collar takes its values in the unit sphere. -/
theorem collarFun_mem_sphere (y : (Circle × I) × ℝ) :
    collarFun y ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  obtain ⟨⟨w, u⟩, s⟩ := y
  obtain ⟨t, rfl⟩ := Circle.exp_surjective w
  rw [collarFun_exp]
  exact torusPoint.mem_sphere _ _ (Real.cos_sq_add_sin_sq _)

/-- The displacement across the Clifford torus at a level `s` with `|s| ≤ 1` is at most half
the radius of the tube. -/
theorem abs_collarShift_le {s : ℝ} (hs : |s| ≤ 1) : |collarShift s| ≤ eps 2 3 / √2 / 2 := by
  have hr := eps_div_sqrt_two_pos
  unfold collarShift
  rw [abs_mul, abs_of_pos (half_pos hr)]
  exact mul_le_of_le_one_right (half_pos hr).le hs

/-- At a level `s` with `|s| ≤ 1` the point at the distance `collarReach s` from the knot along
the displaced torus lies on the boundary of the tube. -/
theorem collarReach_sq {s : ℝ} (hs : |s| ≤ 1) :
    collarReach s ^ 2 + collarShift s ^ 2 = (eps 2 3 / √2) ^ 2 := by
  have hr := eps_div_sqrt_two_pos
  have h1 := abs_le.1 (abs_collarShift_le hs)
  unfold collarReach
  rw [Real.sq_sqrt (by nlinarith [h1.1, h1.2])]
  ring

/-- At a level `s` with `|s| ≤ 1` the distance `collarReach s` is positive. -/
theorem collarReach_pos {s : ℝ} (hs : |s| ≤ 1) : 0 < collarReach s := by
  have hr := eps_div_sqrt_two_pos
  have h1 := abs_le.1 (abs_collarShift_le hs)
  unfold collarReach
  exact Real.sqrt_pos.2 (by nlinarith [h1.1, h1.2])

/-- The distance `collarReach s` is at most the radius of the tube. -/
theorem collarReach_le (s : ℝ) : collarReach s ≤ eps 2 3 / √2 := by
  unfold collarReach
  calc √((eps 2 3 / √2) ^ 2 - collarShift s ^ 2) ≤ √((eps 2 3 / √2) ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg (collarShift s)])
    _ = eps 2 3 / √2 := Real.sqrt_sq eps_div_sqrt_two_pos.le

/-- The distance `collarReach s` is less than half the distance `2π/13` between neighbouring
strands of the knot on the Clifford torus. -/
theorem collarReach_lt (s : ℝ) : collarReach s < π / 13 :=
  lt_of_le_of_lt (collarReach_le s) eps_div_sqrt_two_lt

/-- The real part of the polar coordinate of a point of the collar lies between `collarReach s`
and `2π/13 - collarReach s`. -/
theorem collarCoord_re_mem (u : I) {s : ℝ} :
    (collarCoord u s).re ∈ Icc (collarReach s) (2 * π / 13 - collarReach s) := by
  have hR := collarReach_lt s
  have h0 := u.2.1
  have h1 := u.2.2
  show (1 - (u : ℝ)) * collarReach s + u * (2 * π / 13 - collarReach s) ∈ _
  constructor <;> nlinarith

/-- A complex number whose squared coordinates add up to at least `r²` has norm at least `r`. -/
theorem le_norm_of_sq_le {r : ℝ} {z : ℂ} (h : r ^ 2 ≤ z.re ^ 2 + z.im ^ 2) : r ≤ ‖z‖ := by
  have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  by_contra hlt
  rw [not_le] at hlt
  nlinarith [norm_nonneg z]

/-- The imaginary part of the polar coordinate of a point of the collar at a level `s` with
`|s| ≤ 1` is less than `π/4` in absolute value. -/
theorem abs_collarCoord_im_lt (u : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    |(collarCoord u s).im| < π / 4 := by
  have h1 := abs_collarShift_le hs
  have h2 := eps_div_sqrt_two_lt
  have hπ := Real.pi_pos
  show |collarShift s| < π / 4
  linarith

/-- The points of the collar at the levels `s` with `|s| ≤ 1` lie in the exterior of the
trefoil, for any twist of its tube. -/
theorem collarFun_mem_exterior (h : Int.gcd 2 3 = 1) (k : ℤ) {y : (Circle × I) × ℝ}
    (hy : |y.2| ≤ 1) :
    (⟨collarFun y, collarFun_mem_sphere y⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
      (tube 2 3 h k).exterior := by
  obtain ⟨⟨w, u⟩, s⟩ := y
  obtain ⟨t, rfl⟩ := Circle.exp_surjective w
  replace hy : |s| ≤ 1 := hy
  rw [polar_mem_exterior_iff h k _ (abs_collarCoord_im_lt u hy) (collarFun_exp t u s)]
  intro j
  have hr : eps 2 3 / √2 ∈ Ioo 0 (π / 13) := ⟨eps_div_sqrt_two_pos, eps_div_sqrt_two_lt⟩
  have hsq := collarReach_sq hy
  have hR := collarReach_pos hy
  have hx := collarCoord_re_mem u (s := s)
  have hπ := Real.pi_pos
  have hre : (collarCoord u s - ((j * (2 * π / 13) : ℝ) : ℂ)).re =
      (collarCoord u s).re - j * (2 * π / 13) := by simp
  have him : (collarCoord u s - ((j * (2 * π / 13) : ℝ) : ℂ)).im = collarShift s := by
    simp [collarCoord]
  obtain hj | hj | hj | hj : j ≤ -1 ∨ j = 0 ∨ j = 1 ∨ 2 ≤ j := by omega
  · refine le_trans ?_ (Complex.abs_re_le_norm _)
    have hj' : (j : ℝ) ≤ -1 := by exact_mod_cast hj
    have h5 : (j : ℝ) * (2 * π / 13) ≤ -1 * (2 * π / 13) :=
      mul_le_mul_of_nonneg_right hj' (by positivity)
    rw [hre, abs_of_nonneg (by linarith [hx.1])]
    linarith [hx.1, hr.2]
  · refine le_norm_of_sq_le ?_
    rw [hre, him, hj]
    nlinarith [hx.1]
  · refine le_norm_of_sq_le ?_
    rw [hre, him, hj]
    nlinarith [hx.1, hx.2]
  · refine le_trans ?_ (Complex.abs_re_le_norm _)
    have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
    have h5 : 2 * (2 * π / 13) ≤ (j : ℝ) * (2 * π / 13) :=
      mul_le_mul_of_nonneg_right hj' (by positivity)
    rw [hre, abs_of_nonpos (by linarith [hx.2])]
    linarith [hx.2, hr.2]

/-- The collar is injective on the levels `s` with `|s| ≤ 1`. -/
theorem collarFun_injOn {y y' : (Circle × I) × ℝ} (hy : |y.2| ≤ 1) (hy' : |y'.2| ≤ 1)
    (h : collarFun y = collarFun y') : y = y' := by
  obtain ⟨⟨w, u⟩, s⟩ := y
  obtain ⟨⟨w', u'⟩, s'⟩ := y'
  obtain ⟨t, rfl⟩ := Circle.exp_surjective w
  obtain ⟨t', rfl⟩ := Circle.exp_surjective w'
  replace hy : |s| ≤ 1 := hy
  replace hy' : |s'| ≤ 1 := hy'
  rw [collarFun_exp, collarFun_exp] at h
  obtain ⟨him, m, n, ht, hre⟩ :=
    polar_two_three_eq_imp (abs_collarCoord_im_lt u hy) (abs_collarCoord_im_lt u' hy') h
  have hr : eps 2 3 / √2 ∈ Ioo 0 (π / 13) := ⟨eps_div_sqrt_two_pos, eps_div_sqrt_two_lt⟩
  -- the levels agree
  obtain rfl : s = s' := by
    have h1 : collarShift s' = collarShift s := him
    unfold collarShift at h1
    exact (mul_left_cancel₀ (half_pos hr.1).ne' h1).symm
  have hR := collarReach_pos hy
  have hR' := collarReach_le s
  have hx := collarCoord_re_mem u (s := s)
  have hx' := collarCoord_re_mem u' (s := s)
  have hℓ := eps_div_sqrt_two_lt
  -- the positions across the annulus agree
  have hz : -2 * m + 3 * n = 0 := by
    have habs : |((-2 * m + 3 * n : ℤ) : ℝ)| < 1 := by
      push_cast
      rw [abs_lt]
      constructor <;> nlinarith [hx.1, hx.2, hx'.1, hx'.2]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast habs)
  have hz' : (-2 * (m : ℝ) + 3 * n) = 0 := by exact_mod_cast hz
  rw [hz', zero_mul] at hre
  have hu : (u' : ℝ) = u := by
    have h1 : ((u' : ℝ) - u) * (2 * π / 13 - 2 * collarReach s) = 0 := by
      have h2 : (collarCoord u' s).re - (collarCoord u s).re =
          ((u' : ℝ) - u) * (2 * π / 13 - 2 * collarReach s) := by
        show (1 - (u' : ℝ)) * collarReach s + u' * (2 * π / 13 - collarReach s) -
          ((1 - (u : ℝ)) * collarReach s + u * (2 * π / 13 - collarReach s)) = _
        ring
      rw [← h2, hre]
    rcases mul_eq_zero.1 h1 with h3 | h3
    · linarith
    · linarith
  -- the points of the circle agree
  have hmn : 3 * m + 2 * n = 13 * (m - n) := by omega
  have hmn' : (3 * (m : ℝ) + 2 * n) = 13 * ((m : ℝ) - n) := by exact_mod_cast hmn
  have hw : Circle.exp t' = Circle.exp t := by
    rw [Circle.exp_eq_exp]
    refine ⟨m - n, ?_⟩
    push_cast
    rw [hmn'] at ht
    linarith
  rw [hw, Subtype.ext hu]

/-- For angles between `-π/2` and `π/2`, the sine of one is less in absolute value than the sine
of the other exactly when the angle is. -/
theorem abs_sin_lt_sin_iff {a b : ℝ} (ha : |a| ≤ π / 2) (hb : |b| ≤ π / 2) :
    |sin a| < sin b ↔ |a| < b := by
  have ha' := abs_le.1 ha
  have hb' := abs_le.1 hb
  have h1 : sin a < sin b ↔ a < b :=
    Real.strictMonoOn_sin.lt_iff_lt ⟨ha'.1, ha'.2⟩ ⟨hb'.1, hb'.2⟩
  have h2 : sin (-b) < sin a ↔ -b < a :=
    Real.strictMonoOn_sin.lt_iff_lt ⟨by linarith [hb'.2], by linarith [hb'.1]⟩ ⟨ha'.1, ha'.2⟩
  rw [Real.sin_neg] at h2
  rw [abs_lt, abs_lt, h1, h2]

/-- The squared modulus of the first complex coordinate of a point of the collar. -/
theorem collarFun_sq_add_sq (y : (Circle × I) × ℝ) :
    collarFun y 0 ^ 2 + collarFun y 1 ^ 2 = (1 + sin (2 * collarShift y.2)) / 2 := by
  obtain ⟨⟨w, u⟩, s⟩ := y
  obtain ⟨t, rfl⟩ := Circle.exp_surjective w
  rw [collarFun_exp, polar_sq_add_sq]
  rfl

/-- The points of the exterior of the trefoil that lie in the collar, at a level `s` with
`|s| < 1`, are those whose first complex coordinate has squared modulus within `sin (ε/√2) / 2`
of `1/2`. -/
theorem exists_collarFun_eq_iff (h : Int.gcd 2 3 = 1) (k : ℤ)
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ (tube 2 3 h k).exterior) :
    (∃ y : (Circle × I) × ℝ, |y.2| < 1 ∧ collarFun y = x) ↔
      |x.1 0 ^ 2 + x.1 1 ^ 2 - 1 / 2| < sin (eps 2 3 / √2) / 2 := by
  have hr : eps 2 3 / √2 ∈ Ioo 0 (π / 13) := ⟨eps_div_sqrt_two_pos, eps_div_sqrt_two_lt⟩
  have hπ := Real.pi_pos
  have hrπ : |eps 2 3 / √2| ≤ π / 2 := by
    rw [abs_of_pos hr.1]; linarith [hr.2]
  constructor
  · rintro ⟨y, hy, hyx⟩
    rw [← hyx]
    have h1 : |2 * collarShift y.2| ≤ π / 2 := by
      have := abs_collarShift_le hy.le
      rw [abs_mul, abs_two]
      linarith [hr.2]
    have h2 : |2 * collarShift y.2| < eps 2 3 / √2 := by
      unfold collarShift
      rw [show 2 * (eps 2 3 / √2 / 2 * y.2) = eps 2 3 / √2 * y.2 by ring, abs_mul,
        abs_of_pos hr.1]
      exact mul_lt_of_lt_one_right hr.1 hy
    have h3 := (abs_sin_lt_sin_iff h1 hrπ).2 h2
    rw [collarFun_sq_add_sq, show (1 + sin (2 * collarShift y.2)) / 2 - 1 / 2 =
      sin (2 * collarShift y.2) / 2 by ring, abs_div, abs_two]
    linarith
  · intro hlt
    have hlt' := abs_lt.1 hlt
    have hs1 := Real.sin_le_one (eps 2 3 / √2)
    obtain ⟨t, z, hz, hxz⟩ := exists_polar_two_three_eq x (by linarith [hlt'.1])
      (by linarith [hlt'.2])
    -- the displacement across the torus is small
    have hq := polar_sq_add_sq 2 3 t z
    rw [← hxz] at hq
    have h1 : |2 * z.im| ≤ π / 2 := by
      rw [abs_mul, abs_two]; linarith
    have h2 : |2 * z.im| < eps 2 3 / √2 := by
      rw [← abs_sin_lt_sin_iff h1 hrπ]
      rw [hq, show (1 + sin (2 * z.im)) / 2 - 1 / 2 = sin (2 * z.im) / 2 by ring, abs_div,
        abs_two] at hlt
      linarith
    rw [abs_mul, abs_two] at h2
    -- move the real part into the first period
    set j₀ : ℤ := ⌊z.re / (2 * π / 13)⌋ with hj₀
    have hℓ := eps_div_sqrt_two_lt
    have hfl := Int.floor_le (z.re / (2 * π / 13))
    have hfl' := Int.lt_floor_add_one (z.re / (2 * π / 13))
    rw [← hj₀] at hfl hfl'
    rw [le_div_iff₀ (by linarith)] at hfl
    rw [div_lt_iff₀ (by linarith)] at hfl'
    have hadd := polar_two_three_add t z (-j₀) (-j₀)
    set t' : ℝ := t + (3 * ((-j₀ : ℤ) : ℝ) + 2 * ((-j₀ : ℤ) : ℝ)) * (2 * π / 13) with ht'
    set z' : ℂ := z + (((-2 * ((-j₀ : ℤ) : ℝ) + 3 * ((-j₀ : ℤ) : ℝ)) * (2 * π / 13) : ℝ) : ℂ)
      with hz'
    have hre : z'.re = z.re - j₀ * (2 * π / 13) := by
      rw [hz']
      simp only [Complex.add_re, Complex.ofReal_re]
      push_cast
      ring
    have him : z'.im = z.im := by
      rw [hz']
      simp
    have hxz' : (x : EuclideanSpace ℝ (Fin 4)) = polar 2 3 (t', z') := by rw [hadd, hxz]
    have hext := (polar_mem_exterior_iff h k x (by rw [him]; exact hz) hxz').1 hx
    -- the level and the position across the annulus
    set s : ℝ := z.im / (eps 2 3 / √2 / 2) with hs
    have hσ : collarShift s = z.im := by
      unfold collarShift
      rw [hs, ← mul_div_assoc, mul_div_cancel_left₀ _ (half_pos hr.1).ne']
    have hs1' : |s| < 1 := by
      rw [hs, abs_div, abs_of_pos (half_pos hr.1), div_lt_one (half_pos hr.1)]
      linarith
    have hsq := collarReach_sq hs1'.le
    have hR := collarReach_pos hs1'.le
    have hR' := collarReach_le s
    rw [hσ] at hsq
    have h0 : 0 ≤ z'.re := by rw [hre]; linarith
    have h0' : z'.re < 2 * π / 13 := by rw [hre]; linarith
    have e0 : (eps 2 3 / √2) ^ 2 ≤ z'.re ^ 2 + z.im ^ 2 := by
      have hn0 : ‖z' - (((0 : ℤ) * (2 * π / 13) : ℝ) : ℂ)‖ ^ 2 = z'.re ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [him]
        ring
      rw [← hn0]
      exact pow_le_pow_left₀ hr.1.le (hext 0) 2
    have e1 : (eps 2 3 / √2) ^ 2 ≤ (z'.re - 2 * π / 13) ^ 2 + z.im ^ 2 := by
      have hn1 : ‖z' - (((1 : ℤ) * (2 * π / 13) : ℝ) : ℂ)‖ ^ 2 =
          (z'.re - 2 * π / 13) ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [him]
        ring
      rw [← hn1]
      exact pow_le_pow_left₀ hr.1.le (hext 1) 2
    have hlo : collarReach s ≤ z'.re := by
      by_contra hcon
      rw [not_le] at hcon
      nlinarith
    have hhi : z'.re ≤ 2 * π / 13 - collarReach s := by
      by_contra hcon
      rw [not_le] at hcon
      nlinarith
    have hden : 0 < 2 * π / 13 - 2 * collarReach s := by linarith
    have hu : (z'.re - collarReach s) / (2 * π / 13 - 2 * collarReach s) ∈ I := by
      refine ⟨div_nonneg (by linarith) hden.le, ?_⟩
      rw [div_le_one hden]
      linarith
    have hcoord : collarCoord (⟨_, hu⟩ : I) s = z' := by
      apply Complex.ext
      · show (1 - (z'.re - collarReach s) / (2 * π / 13 - 2 * collarReach s)) * collarReach s +
          (z'.re - collarReach s) / (2 * π / 13 - 2 * collarReach s) *
            (2 * π / 13 - collarReach s) = z'.re
        have hdiv := div_mul_cancel₀ (z'.re - collarReach s) hden.ne'
        linear_combination hdiv
      · rw [him]
        exact hσ
    exact ⟨((Circle.exp t', ⟨_, hu⟩), s), hs1', by rw [collarFun_exp, hcoord, ← hxz']⟩

/-- The polar coordinate of the points of the collar at the level `0`. -/
theorem collarCoord_zero (u : ℝ) : collarCoord u 0 = ((annulusPos u : ℝ) : ℂ) := by
  have hR : collarReach 0 = eps 2 3 / √2 := by
    unfold collarReach collarShift
    rw [mul_zero, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq eps_div_sqrt_two_pos.le]
  apply Complex.ext
  · show (1 - u) * collarReach 0 + u * (2 * π / 13 - collarReach 0) = _
    rw [hR, Complex.ofReal_re]
    rfl
  · show collarShift 0 = _
    rw [Complex.ofReal_im]
    unfold collarShift
    ring

/-- **The collar of the Clifford annulus of the trefoil.**  The part of the Clifford torus in the
exterior of the trefoil, for the tube whose parallel lies on the torus, is an annulus with a
product neighbourhood: there is an open embedding of `S¹ × [0, 1] × ℝ` into the exterior whose
restriction to the level `0` is the parametrisation
`(e^{it}, u) ↦ polar 2 3 (t, annulusPos u)` of that annulus. -/
theorem exists_cliffordCollar (h : Int.gcd 2 3 = 1) :
    ∃ c : (Circle × I) × ℝ → ↥(tube 2 3 h (-(2 * 3))).exterior,
      IsOpenEmbedding c ∧
      (∀ (t : ℝ) (u : I), (((c ((Circle.exp t, u), 0) : ↥(tube 2 3 h (-(2 * 3))).exterior) :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
        polar 2 3 (t, ((annulusPos u : ℝ) : ℂ))) ∧
      range (fun y : Circle × I => c (y, 0)) = Subtype.val ⁻¹' cliffordTorus := by
  have hK : ∀ s : closedBall (0 : ℝ) 1, |(s : ℝ)| ≤ 1 := fun s => by
    have h1 := s.2
    rwa [mem_closedBall_zero_iff, Real.norm_eq_abs] at h1
  have hB : ∀ v : ℝ, |(Homeomorph.unitBall v : ℝ)| < 1 := fun v => by
    have h1 := (Homeomorph.unitBall v).2
    rwa [mem_ball_zero_iff, Real.norm_eq_abs] at h1
  -- the collar on the compact cylinder `S¹ × [0, 1] × [-1, 1]`
  let c₁ : (Circle × I) × closedBall (0 : ℝ) 1 → ↥(tube 2 3 h (-(2 * 3))).exterior := fun y =>
    ⟨⟨collarFun (y.1, y.2), collarFun_mem_sphere _⟩, collarFun_mem_exterior h _ (hK y.2)⟩
  have hc₁ : Continuous c₁ :=
    ((continuous_collarFun.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _).subtype_mk _
  have hinj : Function.Injective c₁ := fun y y' hyy' => by
    have h1 := collarFun_injOn (y := (y.1, y.2)) (y' := (y'.1, y'.2)) (hK y.2) (hK y'.2)
      (congrArg (fun x : ↥(tube 2 3 h (-(2 * 3))).exterior =>
        ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))) hyy')
    exact Prod.ext (Prod.mk.inj h1).1 (Subtype.ext (Prod.mk.inj h1).2)
  have hemb₁ : IsEmbedding c₁ := (hc₁.isClosedEmbedding hinj).isEmbedding
  -- the open cylinder inside it
  let j : (Circle × I) × ℝ → (Circle × I) × closedBall (0 : ℝ) 1 :=
    Prod.map id (Set.inclusion ball_subset_closedBall ∘ Homeomorph.unitBall)
  have hj : IsEmbedding j :=
    IsEmbedding.id.prodMap ((IsEmbedding.inclusion _).comp Homeomorph.unitBall.isEmbedding)
  have hval : ∀ y : (Circle × I) × ℝ,
      (((c₁ (j y) : ↥(tube 2 3 h (-(2 * 3))).exterior) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      collarFun (y.1, (Homeomorph.unitBall y.2 : ℝ)) := fun y => rfl
  have hrange : range (c₁ ∘ j) = {x : ↥(tube 2 3 h (-(2 * 3))).exterior |
      |x.1.1 0 ^ 2 + x.1.1 1 ^ 2 - 1 / 2| < sin (eps 2 3 / √2) / 2} := by
    ext x
    change x ∈ range (c₁ ∘ j) ↔ |x.1.1 0 ^ 2 + x.1.1 1 ^ 2 - 1 / 2| < sin (eps 2 3 / √2) / 2
    rw [← exists_collarFun_eq_iff h _ x.2]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(y.1, (Homeomorph.unitBall y.2 : ℝ)), hB y.2, hval y⟩
    · rintro ⟨y, hy, hyx⟩
      refine ⟨(y.1, Homeomorph.unitBall.symm
        ⟨y.2, by rwa [mem_ball_zero_iff, Real.norm_eq_abs]⟩), Subtype.ext (Subtype.ext ?_)⟩
      rw [Function.comp_apply, hval, ← hyx, Homeomorph.apply_symm_apply]
  refine ⟨c₁ ∘ j, ⟨hemb₁.comp hj, ?_⟩, fun t u => ?_, ?_⟩
  · -- the range is open
    rw [hrange]
    have hcoord : ∀ i : Fin 4, Continuous fun x : ↥(tube 2 3 h (-(2 * 3))).exterior =>
        x.1.1 i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)
    exact isOpen_lt ((((hcoord 0).pow 2).add ((hcoord 1).pow 2)).sub continuous_const).abs
      continuous_const
  · -- the level `0`
    rw [Function.comp_apply, hval, Homeomorph.coe_unitBall_apply_zero, collarFun_exp,
      collarCoord_zero]
  · -- the level `0` is the Clifford annulus
    ext x
    have hsum := sum_sq_apply_sphere x.1
    have hr : eps 2 3 / √2 ∈ Ioo 0 (π / 13) := ⟨eps_div_sqrt_two_pos, eps_div_sqrt_two_lt⟩
    have hπ := Real.pi_pos
    rw [mem_preimage]
    show x ∈ range (fun y : Circle × I => (c₁ ∘ j) (y, 0)) ↔
      x.1.1 0 ^ 2 + x.1.1 1 ^ 2 = x.1.1 2 ^ 2 + x.1.1 3 ^ 2
    constructor
    · rintro ⟨y, rfl⟩
      have h3 : ((c₁ (j (y, 0)) : ↥(tube 2 3 h (-(2 * 3))).exterior).1.1 0) ^ 2 +
          ((c₁ (j (y, 0)) : ↥(tube 2 3 h (-(2 * 3))).exterior).1.1 1) ^ 2 =
          (1 + sin (2 * collarShift (Homeomorph.unitBall (0 : ℝ) : ℝ))) / 2 :=
        collarFun_sq_add_sq (y, (Homeomorph.unitBall (0 : ℝ) : ℝ))
      have h2 : collarShift 0 = 0 := by unfold collarShift; ring
      rw [Homeomorph.coe_unitBall_apply_zero, h2, mul_zero, Real.sin_zero, add_zero] at h3
      have h4 := sum_sq_apply_sphere (c₁ (j (y, 0))).1
      show ((c₁ (j (y, 0)) : ↥(tube 2 3 h (-(2 * 3))).exterior).1.1 0) ^ 2 +
          ((c₁ (j (y, 0)) : ↥(tube 2 3 h (-(2 * 3))).exterior).1.1 1) ^ 2 =
        ((c₁ (j (y, 0)) : ↥(tube 2 3 h (-(2 * 3))).exterior).1.1 2) ^ 2 +
          ((c₁ (j (y, 0)) : ↥(tube 2 3 h (-(2 * 3))).exterior).1.1 3) ^ 2
      linarith
    · intro hx
      have hhalf : x.1.1 0 ^ 2 + x.1.1 1 ^ 2 = 1 / 2 := by linarith
      have hsin : 0 < sin (eps 2 3 / √2) :=
        Real.sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2])
      obtain ⟨y, hy, hyx⟩ := (exists_collarFun_eq_iff h _ x.2).2
        (by rw [hhalf, sub_self, abs_zero]; linarith)
      -- the level of the point is `0`
      have h1 := collarFun_sq_add_sq y
      rw [hyx, hhalf] at h1
      have h2 : sin (2 * collarShift y.2) = sin 0 := by rw [Real.sin_zero]; linarith
      have h3 := abs_le.1 (abs_collarShift_le hy.le)
      have h4 : 2 * collarShift y.2 = 0 :=
        Real.injOn_sin ⟨by linarith [h3.1, hr.2], by linarith [h3.2, hr.2]⟩
          ⟨by linarith, by linarith⟩ h2
      have h5 : y.2 = 0 := by
        unfold collarShift at h4
        have h6 : eps 2 3 / √2 * y.2 = 0 := by linarith
        exact (mul_eq_zero.1 h6).resolve_left hr.1.ne'
      refine ⟨y.1, Subtype.ext (Subtype.ext ?_)⟩
      show collarFun (y.1, (Homeomorph.unitBall (0 : ℝ) : ℝ)) = x.1.1
      rw [Homeomorph.coe_unitBall_apply_zero, ← hyx, ← h5]

end Knot.TorusKnotTube
