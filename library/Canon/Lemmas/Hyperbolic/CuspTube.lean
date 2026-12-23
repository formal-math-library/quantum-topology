/-
Cylindrical coordinates about the axis of the model deformation of a cusp.
-/
import Canon.Hyperbolic.ComplexLength
import Canon.Lemmas.Hyperbolic.CuspDeformation
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The deformed model cusp as a deleted tube

For `w ≠ 0` the developing map `Hyperbolic.cuspDev w` of the model deformation of a cusp wraps
the upper half-space around the geodesic from `-1 / w` to the point at infinity. In cylindrical
coordinates `(ξ, ρ)` about this geodesic, where `ρ` is the distance to the geodesic, `re ξ` the
position along it and `im ξ` the angle about it, a point of the upper half-space at height `t`
is developed to a point at distance `arsinh (1 / (|w| t))` from the geodesic, and the horizontal
translation by `c` becomes `ξ ↦ ξ + w c`.

* `Hyperbolic.cuspTubeCoord w`: the coordinates `(ξ, ρ)` of the developed point.
* `Hyperbolic.cuspDev_eq_smul_axial`: the developing map in these coordinates.
* `Hyperbolic.bijOn_cuspTubeCoord`: the coordinates map the horoball `{t > T}` bijectively onto
  `ℂ × (0, arsinh (1 / (|w| T)))`, the universal cover of a deleted tube about the geodesic.
* `Hyperbolic.cuspTubeCoord_shift`: horizontal translations in these coordinates.
* `Hyperbolic.mem_thickening_setOf_z_eq_zero_iff`: the points at distance less than `r` from the
  vertical geodesic over `0` are the points `(z, t)` with `|z| < sinh r * t`.
* `Hyperbolic.mem_thickening_smul_setOf_z_eq_zero_iff`: the same for the image of that geodesic
  under an element of `SL(2, ℂ)`, in the frame it defines.
* `Hyperbolic.image_cuspDev_setOf_lt_t_eq_thickening_diff`: the developing map sends the horoball
  `{t > T}` onto the deleted neighbourhood of radius `arsinh (1 / (|w| T))` of the geodesic over
  `-1 / w`.
* `Hyperbolic.cuspTubeLog w`: a continuous logarithm of the complex coordinate of the developed
  point in the frame of the axis (`Hyperbolic.inv_smul_cuspDev_z`), shifted by `w c` under the
  horizontal translation by `c` (`Hyperbolic.cuspTubeLog_mk_add`).
-/

open Complex

noncomputable section

namespace Hyperbolic

/-- The cylindrical coordinates `(ξ, ρ)`, about the geodesic from `-1 / w` to the point at
infinity, of the image of the point `p = (z, t)` under the developing map of the model
deformation of a cusp with parameter `w ≠ 0`: `ρ = arsinh (1 / (|w| t))` and
`ξ = w z - i arg w + log (t / √(1 + |w|² t²))`. -/
def cuspTubeCoord (w : ℂ) (p : UpperHalfSpace) : ℂ × ℝ :=
  (w * p.z - (Complex.arg w : ℂ) * I + (Real.log (p.t / √(1 + ‖w‖ ^ 2 * p.t ^ 2)) : ℝ),
    Real.arsinh (1 / (‖w‖ * p.t)))

/-- The developing map of the model deformation of a cusp in cylindrical coordinates: the image
of `p` is, in the coordinate that moves the vertical geodesic over `0` to the one over `-1 / w`,
the image of the point `(sinh ρ, 1)`, which is at distance `ρ` from the vertical geodesic over
`0`, under the isometry with this geodesic as axis and complex length `ξ`. -/
theorem cuspDev_eq_smul_axial {w : ℂ} (hw : w ≠ 0) (p : UpperHalfSpace) :
    cuspDev w p = affineMatrix 0 (-1 / w) • UpperHalfSpace.axial (cuspTubeCoord w p).1
      (UpperHalfSpace.mk (Real.sinh (cuspTubeCoord w p).2) 1 one_pos) := by
  have ht := p.t_pos
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  set r : ℝ := √(1 + ‖w‖ ^ 2 * p.t ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hsinh : Real.sinh (cuspTubeCoord w p).2 = 1 / (‖w‖ * p.t) := Real.sinh_arsinh _
  have hre : (cuspTubeCoord w p).1.re = (w * p.z).re + Real.log (p.t / r) := by
    simp [cuspTubeCoord, hr]
  have hexp : Complex.exp (cuspTubeCoord w p).1 =
      Complex.exp (w * p.z) * Complex.exp (-((Complex.arg w : ℂ) * I)) * ((p.t / r : ℝ) : ℂ) := by
    show Complex.exp (w * p.z - (Complex.arg w : ℂ) * I + (Real.log (p.t / r) : ℝ)) = _
    rw [Complex.exp_add, sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log (div_pos ht hr0)]
  have harg : (‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * I) = w :=
    Complex.norm_mul_exp_arg_mul_I w
  have hne : Complex.exp ((Complex.arg w : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
  refine UpperHalfSpace.ext ?_ ?_
  · rw [affineMatrix_smul_z, Complex.exp_zero, one_mul]
    show (cuspDev w p).z = Complex.exp (cuspTubeCoord w p).1 *
      ((Real.sinh (cuspTubeCoord w p).2 : ℝ) : ℂ) + -1 / w
    have h1 := mul_cuspDev_z_add_one w p
    rw [hsinh, hexp, Complex.exp_neg]
    apply mul_left_cancel₀ hw
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
    have ht' : (p.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    have hw'' : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hw'.ne'
    have h2 : w * (cuspDev w p).z = Complex.exp (w * p.z) / (r : ℂ) - 1 := by
      rw [← h1]
      ring
    have hwe : w * (Complex.exp ((Complex.arg w : ℂ) * I))⁻¹ = (‖w‖ : ℂ) := by
      rw [mul_inv_eq_iff_eq_mul₀ hne]
      exact harg.symm
    have e1 : w * (Complex.exp (w * p.z) * (Complex.exp ((Complex.arg w : ℂ) * I))⁻¹ *
        ((p.t / r : ℝ) : ℂ) * ((1 / (‖w‖ * p.t) : ℝ) : ℂ) + -1 / w) =
        w * (Complex.exp ((Complex.arg w : ℂ) * I))⁻¹ *
          (Complex.exp (w * p.z) * ((p.t / r : ℝ) : ℂ) * ((1 / (‖w‖ * p.t) : ℝ) : ℂ)) +
          w * (-1 / w) := by
      ring
    rw [h2, e1, hwe, mul_div_cancel₀ _ hw]
    push_cast
    field_simp
    ring
  · rw [affineMatrix_smul_t, Complex.zero_re, Real.exp_zero, one_mul]
    show (cuspDev w p).t = Real.exp (cuspTubeCoord w p).1.re * 1
    rw [cuspDev_t, hre, Real.exp_add, Real.exp_log (div_pos ht hr0), mul_one, Complex.norm_exp]
    ring

/-- A horizontal translation by `c` adds `w c` to the coordinate `ξ` and keeps `ρ`. -/
theorem cuspTubeCoord_shift (w c : ℂ) (p : UpperHalfSpace) :
    cuspTubeCoord w (UpperHalfSpace.mk (p.z + c) p.t p.t_pos) =
      ((cuspTubeCoord w p).1 + w * c, (cuspTubeCoord w p).2) := by
  refine Prod.ext ?_ rfl
  show w * (p.z + c) - (Complex.arg w : ℂ) * I + (Real.log (p.t / √(1 + ‖w‖ ^ 2 * p.t ^ 2)) : ℝ) =
    w * p.z - (Complex.arg w : ℂ) * I + (Real.log (p.t / √(1 + ‖w‖ ^ 2 * p.t ^ 2)) : ℝ) + w * c
  ring

/-- The cylindrical coordinates depend continuously on the point. -/
theorem continuous_cuspTubeCoord {w : ℂ} (hw : w ≠ 0) : Continuous (cuspTubeCoord w) := by
  have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have hz : Continuous fun p : UpperHalfSpace => p.z :=
    continuous_fst.comp UpperHalfSpace.continuous_coords
  have ht : Continuous fun p : UpperHalfSpace => p.t :=
    continuous_snd.comp UpperHalfSpace.continuous_coords
  have hr : Continuous fun p : UpperHalfSpace => √(1 + ‖w‖ ^ 2 * p.t ^ 2) := by fun_prop
  refine Continuous.prodMk ?_ ?_
  · refine ((continuous_const.mul hz).sub continuous_const).add
      (Complex.continuous_ofReal.comp (Real.continuousOn_log.comp_continuous
        (ht.div hr fun p => (Real.sqrt_pos.2 (by positivity)).ne') fun p => ?_))
    exact (div_pos p.t_pos (Real.sqrt_pos.2 (by positivity))).ne'
  · exact Real.continuous_arsinh.comp
      (continuous_const.div (continuous_const.mul ht) fun p => mul_ne_zero hw' p.t_pos.ne')

/-- The cylindrical coordinates map the horoball of the points of height greater than `T`
bijectively onto the product of the complex line and the interval `(0, arsinh (1 / (|w| T)))`:
the part of the model cusp above height `T` is developed onto the deleted tube of radius
`arsinh (1 / (|w| T))` about the geodesic over `-1 / w`, as its universal cover. -/
theorem bijOn_cuspTubeCoord {w : ℂ} (hw : w ≠ 0) {T : ℝ} (hT : 0 < T) :
    Set.BijOn (cuspTubeCoord w) {p | T < p.t}
      (Set.univ ×ˢ Set.Ioo 0 (Real.arsinh (1 / (‖w‖ * T)))) := by
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  refine ⟨fun p hp => ?_, fun p _ q _ hpq => ?_, fun x hx => ?_⟩
  · have hp' : T < p.t := hp
    refine ⟨Set.mem_univ _, ?_, ?_⟩
    · exact Real.arsinh_pos_iff.2 (one_div_pos.2 (mul_pos hw' p.t_pos))
    · exact Real.arsinh_lt_arsinh.2
        (one_div_lt_one_div_of_lt (mul_pos hw' hT) (mul_lt_mul_of_pos_left hp' hw'))
  · have h2 : 1 / (‖w‖ * p.t) = 1 / (‖w‖ * q.t) :=
      Real.arsinh_injective (congrArg Prod.snd hpq)
    have ht : p.t = q.t := by
      have h3 : (‖w‖ * p.t)⁻¹ = (‖w‖ * q.t)⁻¹ := by simpa only [one_div] using h2
      exact mul_left_cancel₀ hw'.ne' (inv_injective h3)
    have h1 := congrArg Prod.fst hpq
    have hz : w * p.z = w * q.z := by
      have h4 : w * p.z - (Complex.arg w : ℂ) * I +
          (Real.log (p.t / √(1 + ‖w‖ ^ 2 * p.t ^ 2)) : ℝ) =
          w * q.z - (Complex.arg w : ℂ) * I +
          (Real.log (q.t / √(1 + ‖w‖ ^ 2 * q.t ^ 2)) : ℝ) := h1
      rw [ht] at h4
      linear_combination h4
    exact UpperHalfSpace.ext (mul_left_cancel₀ hw hz) ht
  · obtain ⟨-, hρ0, hρ1⟩ := hx
    have hs : 0 < Real.sinh x.2 := Real.sinh_pos_iff.2 hρ0
    have hs1 : Real.sinh x.2 < 1 / (‖w‖ * T) := by
      have := Real.sinh_lt_sinh.2 hρ1
      rwa [Real.sinh_arsinh] at this
    set t : ℝ := 1 / (‖w‖ * Real.sinh x.2) with ht
    have ht0 : 0 < t := one_div_pos.2 (mul_pos hw' hs)
    have hTt : T < t := by
      rw [ht, lt_div_iff₀ (mul_pos hw' hs)]
      rw [lt_div_iff₀ (mul_pos hw' hT)] at hs1
      linarith
    refine ⟨UpperHalfSpace.mk ((x.1 + (Complex.arg w : ℂ) * I -
      (Real.log (t / √(1 + ‖w‖ ^ 2 * t ^ 2)) : ℝ)) / w) t ht0, hTt, Prod.ext ?_ ?_⟩
    · show w * ((x.1 + (Complex.arg w : ℂ) * I -
        (Real.log (t / √(1 + ‖w‖ ^ 2 * t ^ 2)) : ℝ)) / w) - (Complex.arg w : ℂ) * I +
        (Real.log (t / √(1 + ‖w‖ ^ 2 * t ^ 2)) : ℝ) = x.1
      rw [mul_div_cancel₀ _ hw]
      ring
    · show Real.arsinh (1 / (‖w‖ * t)) = x.2
      have h5 : 1 / (‖w‖ * t) = Real.sinh x.2 := by
        rw [ht]
        field_simp
      rw [h5, Real.arsinh_sinh]

/-! ### The deleted neighbourhood of the axis -/

/-- The points at distance less than `r` from the vertical geodesic over `0` are the points
`(z, t)` with `|z| < sinh r * t`. -/
theorem mem_thickening_setOf_z_eq_zero_iff {r : ℝ} (hr : 0 < r) (q : UpperHalfSpace) :
    q ∈ Metric.thickening r {p : UpperHalfSpace | p.z = 0} ↔ ‖q.z‖ < Real.sinh r * q.t := by
  have ht := q.t_pos
  have hsr : 0 < Real.sinh r := Real.sinh_pos_iff.2 hr
  rw [Metric.mem_thickening_iff]
  constructor
  · rintro ⟨y, hy, hd⟩
    have hy0 : y.z = 0 := hy
    have hs := y.t_pos
    have h1 : Real.cosh (dist q y) < Real.cosh r := by
      rw [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_pos hr]
      exact hd
    rw [UpperHalfSpace.cosh_dist, hy0, sub_zero, Complex.normSq_eq_norm_sq] at h1
    -- `√(‖z‖² + t²) / t ≤ cosh (dist q y) < cosh r`
    have h2 : 2 * q.t * y.t + (‖q.z‖ ^ 2 + (q.t - y.t) ^ 2) < 2 * q.t * y.t * Real.cosh r := by
      have h3 : 0 < 2 * q.t * y.t := by positivity
      have h4 := mul_lt_mul_of_pos_left h1 h3
      rwa [mul_add, mul_one, mul_div_cancel₀ _ h3.ne'] at h4
    have h5 : ‖q.z‖ ^ 2 + q.t ^ 2 < (q.t * Real.cosh r) ^ 2 := by
      nlinarith [sq_nonneg (y.t - q.t * Real.cosh r), Real.cosh_pos r]
    have h6 : ‖q.z‖ ^ 2 < (Real.sinh r * q.t) ^ 2 := by
      have := Real.cosh_sq r
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h6
  · intro h
    set s : ℝ := √(‖q.z‖ ^ 2 + q.t ^ 2) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
    have hs2 : s ^ 2 = ‖q.z‖ ^ 2 + q.t ^ 2 := Real.sq_sqrt (by positivity)
    refine ⟨UpperHalfSpace.mk 0 s hs0, rfl, ?_⟩
    have h1 : Real.cosh (dist q (UpperHalfSpace.mk 0 s hs0)) = s / q.t := by
      rw [UpperHalfSpace.cosh_dist, UpperHalfSpace.mk_z, UpperHalfSpace.mk_t, sub_zero,
        Complex.normSq_eq_norm_sq]
      field_simp
      nlinarith
    have h2 : s / q.t < Real.cosh r := by
      rw [div_lt_iff₀ ht]
      have h3 : s ^ 2 < (Real.cosh r * q.t) ^ 2 := by
        have := Real.cosh_sq r
        have h4 : ‖q.z‖ ^ 2 < (Real.sinh r * q.t) ^ 2 :=
          pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
        nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h3
    rw [← h1, Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_pos hr] at h2
    exact h2

/-- The points at distance less than `r` from the image under `g` of the vertical geodesic over
`0` are the points whose coordinates `(z, t)` in the frame `g` satisfy `|z| < sinh r * t`. -/
theorem mem_thickening_smul_setOf_z_eq_zero_iff (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (r : ℝ) (q : UpperHalfSpace) :
    q ∈ Metric.thickening r ((fun p : UpperHalfSpace => g • p) '' {p | p.z = 0}) ↔
      ‖(g⁻¹ • q).z‖ < Real.sinh r * (g⁻¹ • q).t := by
  rcases le_or_gt r 0 with hr | hr
  · rw [Metric.thickening_of_nonpos hr]
    have h1 : Real.sinh r * (g⁻¹ • q).t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (Real.sinh_nonpos_iff.2 hr) (g⁻¹ • q).t_pos.le
    simp only [Set.mem_empty_iff_false, false_iff, not_lt]
    exact h1.trans (norm_nonneg _)
  · rw [← mem_thickening_setOf_z_eq_zero_iff hr, Metric.mem_thickening_iff,
      Metric.mem_thickening_iff]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hd⟩
      refine ⟨y, hy, ?_⟩
      rwa [← dist_smul g, smul_inv_smul]
    · rintro ⟨y, hy, hd⟩
      refine ⟨g • y, ⟨y, hy, rfl⟩, ?_⟩
      rwa [← dist_smul g, smul_inv_smul] at hd

/-- The developing map of the model deformation of a cusp with parameter `w ≠ 0` maps the
horoball of the points of height greater than `T` onto the deleted neighbourhood of radius
`arsinh (1 / (|w| T))` of the geodesic from `-1 / w` to the point at infinity. -/
theorem image_cuspDev_setOf_lt_t_eq_thickening_diff {w : ℂ} (hw : w ≠ 0) {T : ℝ}
    (hT : 0 < T) :
    cuspDev w '' {p | T < p.t} =
      Metric.thickening (Real.arsinh (1 / (‖w‖ * T)))
          ((fun p : UpperHalfSpace => affineMatrix 0 (-1 / w) • p) '' {p | p.z = 0}) \
        ((fun p : UpperHalfSpace => affineMatrix 0 (-1 / w) • p) '' {p | p.z = 0}) := by
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  set g := affineMatrix 0 (-1 / w) with hg
  set r : ℝ := Real.arsinh (1 / (‖w‖ * T)) with hr
  have hr0 : 0 < r := Real.arsinh_pos_iff.2 (one_div_pos.2 (mul_pos hw' hT))
  -- membership in the right-hand side, in the coordinate `g`
  have hR : ∀ q : UpperHalfSpace,
      g • q ∈ Metric.thickening r ((fun p : UpperHalfSpace => g • p) '' {p | p.z = 0}) \
        ((fun p : UpperHalfSpace => g • p) '' {p | p.z = 0}) ↔
      ‖q.z‖ < Real.sinh r * q.t ∧ q.z ≠ 0 := by
    intro q
    have h1 : g • q ∈ Metric.thickening r ((fun p : UpperHalfSpace => g • p) '' {p | p.z = 0}) ↔
        ‖q.z‖ < Real.sinh r * q.t := by
      rw [mem_thickening_smul_setOf_z_eq_zero_iff, inv_smul_smul]
    have h2 : g • q ∈ (fun p : UpperHalfSpace => g • p) '' {p | p.z = 0} ↔ q.z = 0 := by
      constructor
      · rintro ⟨y, hy, hyq⟩
        have : y = q := smul_left_cancel g hyq
        rw [← this]
        exact hy
      · intro h
        exact ⟨q, h, rfl⟩
    rw [Set.mem_sdiff, h1, h2]
  ext x
  obtain ⟨q, rfl⟩ : ∃ q : UpperHalfSpace, g • q = x := ⟨g⁻¹ • x, smul_inv_smul g x⟩
  rw [hR]
  constructor
  · rintro ⟨p, hp, hpq⟩
    have hmem := (bijOn_cuspTubeCoord hw hT).mapsTo hp
    obtain ⟨-, hρ0, hρ1⟩ := hmem
    rw [cuspDev_eq_smul_axial hw] at hpq
    have hq : q = UpperHalfSpace.axial (cuspTubeCoord w p).1
        (UpperHalfSpace.mk (Real.sinh (cuspTubeCoord w p).2) 1 one_pos) :=
      (smul_left_cancel g hpq).symm
    have hs0 : 0 < Real.sinh (cuspTubeCoord w p).2 := Real.sinh_pos_iff.2 hρ0
    have hs1 : Real.sinh (cuspTubeCoord w p).2 < Real.sinh r := Real.sinh_lt_sinh.2 hρ1
    have hz : q.z = Complex.exp (cuspTubeCoord w p).1 *
        ((Real.sinh (cuspTubeCoord w p).2 : ℝ) : ℂ) := by rw [hq]; rfl
    have ht : q.t = Real.exp (cuspTubeCoord w p).1.re * 1 := by rw [hq]; rfl
    refine ⟨?_, ?_⟩
    · rw [hz, ht, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hs0, mul_one]
      have := Real.exp_pos (cuspTubeCoord w p).1.re
      nlinarith
    · rw [hz]
      exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.2 hs0.ne')
  · rintro ⟨hlt, hz⟩
    have ht := q.t_pos
    have hn : 0 < ‖q.z‖ := norm_pos_iff.2 hz
    set ρ : ℝ := Real.arsinh (‖q.z‖ / q.t) with hρ
    have hsρ : Real.sinh ρ = ‖q.z‖ / q.t := Real.sinh_arsinh _
    have hρ0 : 0 < ρ := Real.arsinh_pos_iff.2 (div_pos hn ht)
    have hρ1 : ρ < r := by
      rw [← Real.sinh_lt_sinh, hsρ, div_lt_iff₀ ht]
      exact hlt
    have hsρ0 : ((Real.sinh ρ : ℝ) : ℂ) ≠ 0 := by
      rw [hsρ]
      exact Complex.ofReal_ne_zero.2 (div_pos hn ht).ne'
    set ξ : ℂ := Complex.log (q.z / ((Real.sinh ρ : ℝ) : ℂ)) with hξ
    have hexp : Complex.exp ξ = q.z / ((Real.sinh ρ : ℝ) : ℂ) :=
      Complex.exp_log (div_ne_zero hz hsρ0)
    obtain ⟨p, hp, hpc⟩ := (bijOn_cuspTubeCoord hw hT).surjOn
      (show ((ξ, ρ) : ℂ × ℝ) ∈ Set.univ ×ˢ Set.Ioo 0 r from ⟨Set.mem_univ _, hρ0, hρ1⟩)
    refine ⟨p, hp, ?_⟩
    rw [cuspDev_eq_smul_axial hw, hpc]
    congr 1
    refine UpperHalfSpace.ext ?_ ?_
    · show Complex.exp ξ * ((Real.sinh ρ : ℝ) : ℂ) = q.z
      rw [hexp, div_mul_cancel₀ _ hsρ0]
    · show Real.exp ξ.re * 1 = q.t
      rw [mul_one, ← Complex.norm_exp, hexp, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.sinh_pos_iff.2 hρ0), hsρ]
      field_simp

/-! ### A logarithm of the developed point -/

/-- A logarithm of the complex coordinate of the developed point in the frame of the axis: the
sum of the cylindrical coordinate `ξ` and `log (sinh ρ)`. -/
def cuspTubeLog (w : ℂ) (p : UpperHalfSpace) : ℂ :=
  (cuspTubeCoord w p).1 + (Real.log (Real.sinh (cuspTubeCoord w p).2) : ℝ)

/-- In the frame that moves the vertical geodesic over `0` to the axis of the model deformation
of a cusp with parameter `w ≠ 0`, the complex coordinate of the developed point is the
exponential of `cuspTubeLog w`. -/
theorem inv_smul_cuspDev_z {w : ℂ} (hw : w ≠ 0) (p : UpperHalfSpace) :
    ((affineMatrix 0 (-1 / w))⁻¹ • cuspDev w p).z = Complex.exp (cuspTubeLog w p) := by
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hs : 0 < Real.sinh (cuspTubeCoord w p).2 := by
    rw [show (cuspTubeCoord w p).2 = Real.arsinh (1 / (‖w‖ * p.t)) from rfl, Real.sinh_arsinh]
    exact one_div_pos.2 (mul_pos hw' p.t_pos)
  rw [cuspDev_eq_smul_axial hw, inv_smul_smul, cuspTubeLog, Complex.exp_add,
    ← Complex.ofReal_exp, Real.exp_log hs]
  rfl

/-- A horizontal translation by `c` adds `w c` to `cuspTubeLog w`. -/
theorem cuspTubeLog_mk_add (w c : ℂ) (p : UpperHalfSpace) :
    cuspTubeLog w (UpperHalfSpace.mk (p.z + c) p.t p.t_pos) = cuspTubeLog w p + w * c := by
  rw [cuspTubeLog, cuspTubeCoord_shift, cuspTubeLog]
  ring

/-- The logarithm `cuspTubeLog w` depends continuously on the point. -/
theorem continuous_cuspTubeLog {w : ℂ} (hw : w ≠ 0) : Continuous (cuspTubeLog w) := by
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hc := continuous_cuspTubeCoord hw
  refine hc.fst.add (Complex.continuous_ofReal.comp (Real.continuousOn_log.comp_continuous
    (Real.continuous_sinh.comp hc.snd) fun p => ?_))
  have hs : 0 < Real.sinh (cuspTubeCoord w p).2 := by
    rw [show (cuspTubeCoord w p).2 = Real.arsinh (1 / (‖w‖ * p.t)) from rfl, Real.sinh_arsinh]
    exact one_div_pos.2 (mul_pos hw' p.t_pos)
  exact hs.ne'

end Hyperbolic
