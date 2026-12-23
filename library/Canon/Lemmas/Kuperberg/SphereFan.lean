/-
Fans on the two hemispheres of the 3-sphere for the quaternion frame.
-/
import Canon.Lemmas.Kuperberg.FramedSphere

/-!
# Fans on the hemispheres of the 3-sphere

The first vector field `p ↦ p i` of the quaternion frame of the 3-sphere is normal to the
equator `x₀ = 0` at the two points `i` and `-i`; at `i` it points into the hemisphere `x₀ ≤ 0`
and at `-i` into the hemisphere `x₀ ≥ 0`. This file spreads a half space over each hemisphere,
so that the images of the vertical lines are arcs of circles which leave `± i` and end on the
equator, and shows that `p ↦ p i` never points against these arcs.

* `Kuperberg.sphereFanMap s`, `Kuperberg.sphereFan s` for a sign `s`: the map
  `v ↦ (-2 v₂, 2 v₁ + s |v|², -2 v₀, 2 + 2 s v₁) / (2 + 2 s v₁ + |v|²)` from `ℝ³` to the
  3-sphere. It is smooth and injective.
* `Kuperberg.equatorChart_add_inversion`: away from the origin the fan is the chart
  `Kuperberg.equatorChart` after an inversion and the translation by `(0, s / 2, 0)`.
* `Kuperberg.image_sphereFan_halfSpace`, `Kuperberg.sphereFan_apply_zero_eq_zero`: the fan takes
  the half space `s v₂ > 0` onto the open hemisphere `s x₀ < 0` and the plane `v₂ = 0` into the
  equator.
* `Kuperberg.quatFrame_symm_mfderiv_sphereFan`, `Kuperberg.norm_quatFrame_symm_mfderiv_sphereFan`,
  `Kuperberg.sphereFan_angle`: the vertical derivative of the fan in the quaternion frame; its
  angle with `p i`, times `s`, stays away from zero.
* `Kuperberg.bijective_mfderiv_sphereFan`: the differential of the fan is invertible.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter Metric Module

namespace Kuperberg

/-! ### The fans -/

/-- The map `v ↦ (-2 v₂, 2 v₁ + s |v|², -2 v₀, 2 + 2 s v₁) / (2 + 2 s v₁ + |v|²)` from `ℝ³` to
`ℝ⁴`, for a real number `s`. -/
noncomputable def sphereFanMap (s : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[-2 * v 2 / (2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)),
    (2 * v 1 + s * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) /
      (2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)),
    -2 * v 0 / (2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)),
    (2 + 2 * s * v 1) / (2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2))]

/-- The coordinate `x₀` of `Kuperberg.sphereFanMap`. -/
theorem sphereFanMap_apply_zero (s : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    sphereFanMap s v 0 = -2 * v 2 / (2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) := rfl

/-- The coordinate `x₁` of `Kuperberg.sphereFanMap`. -/
theorem sphereFanMap_apply_one (s : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    sphereFanMap s v 1 = (2 * v 1 + s * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) /
      (2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) := rfl

/-- The coordinate `x₂` of `Kuperberg.sphereFanMap`. -/
theorem sphereFanMap_apply_two (s : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    sphereFanMap s v 2 = -2 * v 0 / (2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) := rfl

/-- The coordinate `x₃` of `Kuperberg.sphereFanMap`. -/
theorem sphereFanMap_apply_three (s : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    sphereFanMap s v 3 =
      (2 + 2 * s * v 1) / (2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) := rfl

/-- The denominator of `Kuperberg.sphereFanMap` is positive when `s` is a sign. -/
theorem sphereFanDen_pos {s : ℝ} (hs : s ^ 2 = 1) (v : EuclideanSpace ℝ (Fin 3)) :
    0 < 2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
  nlinarith [sq_nonneg (v 1 + s), sq_nonneg (v 0), sq_nonneg (v 2)]

/-- The map `Kuperberg.sphereFanMap` takes its values in the unit sphere when `s` is a sign. -/
theorem norm_sphereFanMap {s : ℝ} (hs : s ^ 2 = 1) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖sphereFanMap s v‖ = 1 := by
  have hD := sphereFanDen_pos hs v
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs, sphereFanMap_apply_zero, sphereFanMap_apply_one,
    sphereFanMap_apply_two, sphereFanMap_apply_three, div_pow]
  rw [← add_div, ← add_div, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hD.ne')]
  linear_combination (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ^ 2 * hs

/-- The map `Kuperberg.sphereFanMap` is smooth when `s` is a sign. -/
theorem contDiff_sphereFanMap {s : ℝ} (hs : s ^ 2 = 1) : ContDiff ℝ ∞ (sphereFanMap s) := by
  rw [contDiff_euclidean]
  intro i
  have hp : ∀ k : Fin 3, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hr : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 :=
    (((hp 0).pow 2).add ((hp 1).pow 2)).add ((hp 2).pow 2)
  have hD : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) =>
      2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) :=
    (contDiff_const.add (contDiff_const.mul (hp 1))).add hr
  have hD0 : ∀ v : EuclideanSpace ℝ (Fin 3),
      2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ≠ 0 := fun v => (sphereFanDen_pos hs v).ne'
  fin_cases i
  · exact (contDiff_const.mul (hp 2)).div hD hD0
  · exact ((contDiff_const.mul (hp 1)).add (contDiff_const.mul hr)).div hD hD0
  · exact (contDiff_const.mul (hp 0)).div hD hD0
  · exact (contDiff_const.add (contDiff_const.mul (hp 1))).div hD hD0

/-- The fan `Kuperberg.sphereFanMap` as a map into the 3-sphere, for a sign `s`; for other `s`
it is constant. -/
noncomputable def sphereFan (s : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  if hs : s ^ 2 = 1 then ⟨sphereFanMap s v, mem_sphere_zero_iff_norm.2 (norm_sphereFanMap hs v)⟩
  else equatorChart 0

/-- The fan `Kuperberg.sphereFan`, followed by the inclusion of the 3-sphere in `ℝ⁴`, is
`Kuperberg.sphereFanMap`. -/
theorem coe_sphereFan {s : ℝ} (hs : s ^ 2 = 1) (v : EuclideanSpace ℝ (Fin 3)) :
    (sphereFan s v : EuclideanSpace ℝ (Fin 4)) = sphereFanMap s v := by
  simp [sphereFan, hs]

/-- The fan `Kuperberg.sphereFan` is smooth. -/
theorem contMDiff_sphereFan {s : ℝ} (hs : s ^ 2 = 1) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (sphereFan s) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have e : sphereFan s = fun v => (⟨sphereFanMap s v,
      mem_sphere_zero_iff_norm.2 (norm_sphereFanMap hs v)⟩ :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    funext v
    simp [sphereFan, hs]
  rw [e]
  exact ContMDiff.codRestrict_sphere (n := 3)
    (contMDiff_iff_contDiff.2 (contDiff_sphereFanMap hs))
    fun v => mem_sphere_zero_iff_norm.2 (norm_sphereFanMap hs v)

/-! ### Injectivity, images and the behaviour at infinity -/

/-- The coordinate `x₁` of the fan determines its denominator: `1 - s x₁ = 2 / D`. -/
theorem one_sub_mul_sphereFanMap_apply_one {s : ℝ} (hs : s ^ 2 = 1)
    (v : EuclideanSpace ℝ (Fin 3)) :
    1 - s * sphereFanMap s v 1 = 2 / (2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) := by
  have hD := (sphereFanDen_pos hs v).ne'
  rw [sphereFanMap_apply_one, eq_div_iff hD, sub_mul, mul_div_assoc', div_mul_cancel₀ _ hD]
  linear_combination -(v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * hs

/-- The fan `Kuperberg.sphereFanMap` is injective. -/
theorem sphereFanMap_injective {s : ℝ} (hs : s ^ 2 = 1) : Function.Injective (sphereFanMap s) := by
  intro v w h
  have hv := sphereFanDen_pos hs v
  have hw := sphereFanDen_pos hs w
  have hD : 2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) =
      2 + 2 * s * w 1 + (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by
    have e := one_sub_mul_sphereFanMap_apply_one hs v
    rw [h, one_sub_mul_sphereFanMap_apply_one hs w, div_eq_div_iff hw.ne' hv.ne'] at e
    linarith
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) h
  have h3 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) h
  simp only [sphereFanMap_apply_zero, sphereFanMap_apply_two, sphereFanMap_apply_three] at h0 h2 h3
  rw [hD, div_left_inj' hw.ne'] at h0 h2 h3
  have h1 : v 1 = w 1 := by
    have e : s * v 1 = s * w 1 := by linarith
    have e' := congrArg (fun t => s * t) e
    simp only [← mul_assoc, ← sq, hs, one_mul] at e'
    exact e'
  ext i
  fin_cases i
  · simpa using h2
  · simpa using h1
  · simpa using h0

/-- The fan `Kuperberg.sphereFan` is injective. -/
theorem sphereFan_injective {s : ℝ} (hs : s ^ 2 = 1) : Function.Injective (sphereFan s) :=
  fun v w h => sphereFanMap_injective hs (by
    rw [← coe_sphereFan hs v, ← coe_sphereFan hs w, h])

/-- Every point `x` of the unit sphere of `ℝ⁴` with `s x₁ < 1`, that is, every point other than
`(0, s, 0, 0)`, is a value of the fan, at a point whose last coordinate is
`-x₀ / (1 - s x₁)`. -/
theorem exists_sphereFanMap_eq {s : ℝ} (hs : s ^ 2 = 1) (x : EuclideanSpace ℝ (Fin 4))
    (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1) (h1 : s * x 1 < 1) :
    ∃ v : EuclideanSpace ℝ (Fin 3), sphereFanMap s v = x ∧ v 2 = -x 0 / (1 - s * x 1) := by
  have hc : 0 < 1 - s * x 1 := by linarith
  set c := 1 - s * x 1 with hcdef
  obtain ⟨v, hv0, hv1, hv2⟩ : ∃ v : EuclideanSpace ℝ (Fin 3),
      v 0 = -x 2 / c ∧ v 1 = s * (x 3 - c) / c ∧ v 2 = -x 0 / c :=
    ⟨!₂[-x 2 / c, s * (x 3 - c) / c, -x 0 / c], rfl, rfl, rfl⟩
  refine ⟨v, ?_, hv2⟩
  have hcc : c ^ 2 = 1 - 2 * s * x 1 + x 1 ^ 2 := by
    rw [hcdef]
    linear_combination x 1 ^ 2 * hs
  have hden : 2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) = 2 / c := by
    rw [hv0, hv1, hv2]
    field_simp
    linear_combination (2 * c * x 3 - 2 * c ^ 2 + (x 3 - c) ^ 2) * hs + hx + hcc - 2 * hcdef
  ext i
  fin_cases i
  · change sphereFanMap s v 0 = x 0
    rw [sphereFanMap_apply_zero, hden, hv2]
    field_simp
  · change sphereFanMap s v 1 = x 1
    have e := one_sub_mul_sphereFanMap_apply_one hs v
    rw [hden] at e
    have e2 : s * sphereFanMap s v 1 = s * x 1 := by
      have : (2 : ℝ) / (2 / c) = c := by field_simp
      rw [this, hcdef] at e
      linarith
    have e3 := congrArg (fun t => s * t) e2
    simp only [← mul_assoc, ← sq, hs, one_mul] at e3
    exact e3
  · change sphereFanMap s v 2 = x 2
    rw [sphereFanMap_apply_two, hden, hv0]
    field_simp
  · change sphereFanMap s v 3 = x 3
    rw [sphereFanMap_apply_three, hden, hv1]
    field_simp
    linear_combination (x 3 - c) * hs

/-- Away from the origin the fan is the chart `Kuperberg.equatorChartMap` after the inversion
`v ↦ (-v₀, v₁, v₂) / |v|²` and the translation by `(0, s / 2, 0)`. -/
theorem equatorChartMap_add_inversion {s : ℝ} (hs : s ^ 2 = 1) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ≠ 0) :
    equatorChartMap (!₂[0, s / 2, 0] + (‖v‖ ^ 2)⁻¹ • !₂[-v 0, v 1, v 2]) = sphereFanMap s v := by
  have hr : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have hr0 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≠ 0 := by
    rw [← hr]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  have hD := (sphereFanDen_pos hs v).ne'
  rw [hr]
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = r := ⟨_, rfl⟩
  rw [hrdef] at hr0 hD ⊢
  obtain ⟨y, hy, hy0, hy1, hy2⟩ : ∃ y : EuclideanSpace ℝ (Fin 3),
      y = !₂[0, s / 2, 0] + r⁻¹ • !₂[-v 0, v 1, v 2] ∧
      y 0 = -v 0 / r ∧ y 1 = s / 2 + v 1 / r ∧ y 2 = v 2 / r := by
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · simp [PiLp.add_apply, PiLp.smul_apply]
      ring
    · simp [PiLp.add_apply, PiLp.smul_apply]
      ring
    · simp [PiLp.add_apply, PiLp.smul_apply]
      ring
  rw [← hy]
  have hden : 4 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) + 1 = 2 * (2 + 2 * s * v 1 + r) / r := by
    have h1 : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 =
        (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) / r ^ 2 + s ^ 2 / 4 + s * v 1 / r := by
      rw [hy0, hy1, hy2]
      field_simp
      ring
    rw [h1, hrdef, hs]
    field_simp
    ring
  ext i
  fin_cases i
  · change equatorChartMap y 0 = sphereFanMap s v 0
    rw [equatorChartMap_apply_zero, hden, hy2, sphereFanMap_apply_zero, hrdef]
    field_simp
    ring
  · change equatorChartMap y 1 = sphereFanMap s v 1
    rw [equatorChartMap_apply_one, hden, hy1, sphereFanMap_apply_one, hrdef]
    field_simp
    ring
  · change equatorChartMap y 2 = sphereFanMap s v 2
    rw [equatorChartMap_apply_two, hden, hy0, sphereFanMap_apply_two, hrdef]
    field_simp
    ring
  · change equatorChartMap y 3 = sphereFanMap s v 3
    have hnum : 4 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) - 1 = 2 * (2 + 2 * s * v 1) / r := by
      have : 4 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) - 1 =
          (4 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) + 1) - 2 := by ring
      rw [this, hden]
      field_simp
      ring
    rw [equatorChartMap_apply_three, hnum, hden, sphereFanMap_apply_three, hrdef]
    field_simp

/-- Away from the origin the fan `Kuperberg.sphereFan` is the chart `Kuperberg.equatorChart`
after the inversion `v ↦ (-v₀, v₁, v₂) / |v|²` and the translation by `(0, s / 2, 0)`. -/
theorem equatorChart_add_inversion {s : ℝ} (hs : s ^ 2 = 1) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ≠ 0) :
    equatorChart (!₂[0, s / 2, 0] + (‖v‖ ^ 2)⁻¹ • !₂[-v 0, v 1, v 2]) = sphereFan s v :=
  Subtype.ext (by rw [coe_equatorChart, coe_sphereFan hs, equatorChartMap_add_inversion hs hv])

/-- The coordinate `x₀` of the fan has the sign opposite to that of `v₂`. -/
theorem sphereFan_apply_zero {s : ℝ} (hs : s ^ 2 = 1) (v : EuclideanSpace ℝ (Fin 3)) :
    (sphereFan s v : EuclideanSpace ℝ (Fin 4)) 0 =
      -2 * v 2 / (2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) := by
  rw [coe_sphereFan hs, sphereFanMap_apply_zero]

/-- The fan takes the open half space `s v₂ > 0` onto the open hemisphere `s x₀ < 0`. -/
theorem image_sphereFan_halfSpace {s : ℝ} (hs : s ^ 2 = 1) :
    sphereFan s '' {v | 0 < s * v 2} =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | s * (x : EuclideanSpace ℝ (Fin 4)) 0 < 0} := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hD := sphereFanDen_pos hs v
    have hv' : 0 < s * v 2 := hv
    change s * (sphereFan s v : EuclideanSpace ℝ (Fin 4)) 0 < 0
    rw [sphereFan_apply_zero hs, mul_div_assoc', div_neg_iff]
    right
    exact ⟨by nlinarith, hD⟩
  · intro hx
    have hx' : s * (x : EuclideanSpace ℝ (Fin 4)) 0 < 0 := hx
    have hsq := Manifold.sum_sq_of_mem_sphere_fin_four x
    have h1 : s * (x : EuclideanSpace ℝ (Fin 4)) 1 < 1 := by
      have hx0 : (x : EuclideanSpace ℝ (Fin 4)) 0 ≠ 0 := by
        rintro h0
        rw [h0, mul_zero] at hx'
        exact lt_irrefl _ hx'
      have : 0 < (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 := by positivity
      nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 4)) 1 - s),
        sq_nonneg ((x : EuclideanSpace ℝ (Fin 4)) 2), sq_nonneg ((x : EuclideanSpace ℝ (Fin 4)) 3)]
    obtain ⟨v, hv, hv2⟩ := exists_sphereFanMap_eq hs (x : EuclideanSpace ℝ (Fin 4)) hsq h1
    refine ⟨v, ?_, Subtype.ext (by rw [coe_sphereFan hs, hv])⟩
    change 0 < s * v 2
    rw [hv2, mul_div_assoc', div_pos_iff]
    left
    exact ⟨by linarith, by linarith⟩

/-- The fan takes the plane `v₂ = 0` into the equator `x₀ = 0`. -/
theorem sphereFan_apply_zero_eq_zero {s : ℝ} (hs : s ^ 2 = 1) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v 2 = 0) : (sphereFan s v : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
  rw [sphereFan_apply_zero hs, hv]
  simp

/-! ### The vertical derivative of the fans in the quaternion frame -/

/-- The map `Kuperberg.sphereFanMap` is differentiable at every point. -/
theorem differentiableAt_sphereFanMap {s : ℝ} (hs : s ^ 2 = 1) (v : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (sphereFanMap s) v :=
  ((contDiff_sphereFanMap hs).differentiable (by simp)).differentiableAt

/-- The third partial derivative of the fan `Kuperberg.sphereFanMap`. -/
theorem fderiv_sphereFanMap_single_two {s : ℝ} (hs : s ^ 2 = 1) (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (sphereFanMap s) v (EuclideanSpace.single 2 1) =
      !₂[(-2 * (2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) - -2 * v 2 * (2 * v 2)) /
          (2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) ^ 2,
        (2 * s * v 2 * (2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) -
            (2 * v 1 + s * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) * (2 * v 2)) /
          (2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) ^ 2,
        (0 * (2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) - -2 * v 0 * (2 * v 2)) /
          (2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) ^ 2,
        (0 * (2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) - (2 + 2 * s * v 1) * (2 * v 2)) /
          (2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) ^ 2] := by
  have hd := differentiableAt_sphereFanMap hs v
  have hD := (sphereFanDen_pos hs v).ne'
  ext i
  fin_cases i
  · refine Manifold3.fderiv_single_apply_eq hd 2 0 ?_
    refine (hasDerivAt_quadratic_div (-2 * v 2) (-2) 0
        (2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) (2 * v 2) 1
      hD).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [sphereFanMap_apply_zero, PiLp.add_apply, PiLp.single_apply]
    simp
    ring
  · refine Manifold3.fderiv_single_apply_eq hd 2 1 ?_
    refine (hasDerivAt_quadratic_div (2 * v 1 + s * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) (2 * s * v 2) s
        (2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) (2 * v 2) 1
      hD).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [sphereFanMap_apply_one, PiLp.add_apply, PiLp.single_apply]
    simp
    ring
  · refine Manifold3.fderiv_single_apply_eq hd 2 2 ?_
    refine (hasDerivAt_quadratic_div (-2 * v 0) 0 0
        (2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) (2 * v 2) 1
      hD).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [sphereFanMap_apply_two, PiLp.add_apply, PiLp.single_apply]
    simp
    ring
  · refine Manifold3.fderiv_single_apply_eq hd 2 3 ?_
    refine (hasDerivAt_quadratic_div (2 + 2 * s * v 1) 0 0
        (2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) (2 * v 2) 1
      hD).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [sphereFanMap_apply_three, PiLp.add_apply, PiLp.single_apply]
    simp
    ring

/-- The derivative of the fan `Kuperberg.sphereFan`, seen in `ℝ⁴`, is the derivative of
`Kuperberg.sphereFanMap`. -/
theorem mvfderiv_coe_mfderiv_sphereFan {s : ℝ} (hs : s ^ 2 = 1)
    (u e : EuclideanSpace ℝ (Fin 3)) :
    mvfderiv (𝓡 3)
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
        (sphereFan s u)
        (mfderiv (𝓡 3) (𝓡 3) (sphereFan s) u e) = fderiv ℝ (sphereFanMap s) u e := by
  have h := (Manifold.fderiv_coe_sphere_comp_apply 3
    ((contMDiff_sphereFan hs).mdifferentiableAt (by simp) : MDifferentiableAt (𝓡 3) (𝓡 3)
      (sphereFan s) u) e).symm
  have e' : (fun y => (sphereFan s y : EuclideanSpace ℝ (Fin 4))) = sphereFanMap s :=
    funext fun y => coe_sphereFan hs y
  rw [e'] at h
  exact h

/-- The coordinates of a tangent vector of the 3-sphere in the quaternion frame have the norm
of the vector in `ℝ⁴`. -/
theorem norm_quatFrame_symm (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (w : TangentSpace (𝓡 3) p) :
    ‖(Manifold.quatFrame p).symm w‖ = ‖mvfderiv (𝓡 3)
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) p w‖ := by
  have hw : w = Manifold.quatFrame p ((Manifold.quatFrame p).symm w) :=
    ((Manifold.quatFrame p).apply_symm_apply w).symm
  conv_rhs => rw [hw]
  rw [Manifold.mvfderiv_coe_quatFrame]
  have h := Manifold.inner_quatMul_quatMul (p : EuclideanSpace ℝ (Fin 4))
    ((Manifold.quatFrame p).symm w) ((Manifold.quatFrame p).symm w)
  rw [norm_eq_of_mem_sphere p, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  have h' : ‖Manifold.quatMul (p : EuclideanSpace ℝ (Fin 4)) ((Manifold.quatFrame p).symm w)‖ ^ 2 =
      ‖(Manifold.quatFrame p).symm w‖ ^ 2 := by simpa using h
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h').symm

/-- The first coordinate, in the quaternion frame, of the vertical derivative of the fan. -/
theorem quatFrame_symm_mfderiv_sphereFan {s : ℝ} (hs : s ^ 2 = 1)
    (v : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.quatFrame (sphereFan s v)).symm
        (mfderiv (𝓡 3) (𝓡 3) (sphereFan s) v (EuclideanSpace.single 2 (1 : ℝ))) 0 =
      (4 * v 1 + 2 * s * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - 4 * s * v 2 ^ 2) /
        (2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) ^ 2 := by
  have hD := (sphereFanDen_pos hs v).ne'
  rw [Manifold.quatFrame_symm_apply, mvfderiv_coe_mfderiv_sphereFan hs, coe_sphereFan hs,
    fderiv_sphereFanMap_single_two hs]
  simp [PiLp.inner_apply, Fin.sum_univ_four, Manifold.quatMul_apply_zero,
    Manifold.quatMul_apply_one, Manifold.quatMul_apply_two, Manifold.quatMul_apply_three,
    sphereFanMap_apply_zero, sphereFanMap_apply_one, sphereFanMap_apply_two,
    sphereFanMap_apply_three]
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, 2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) = D := ⟨_, rfl⟩
  rw [hDdef] at hD ⊢
  field_simp
  ring

/-- The vertical derivative of the fan has the length `2 / D` in the quaternion frame, where
`D` is the denominator of the fan. -/
theorem norm_quatFrame_symm_mfderiv_sphereFan {s : ℝ} (hs : s ^ 2 = 1)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ‖(Manifold.quatFrame (sphereFan s v)).symm
        (mfderiv (𝓡 3) (𝓡 3) (sphereFan s) v (EuclideanSpace.single 2 (1 : ℝ)))‖ =
      2 / (2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) := by
  have hD := sphereFanDen_pos hs v
  rw [norm_quatFrame_symm, mvfderiv_coe_mfderiv_sphereFan hs, fderiv_sphereFanMap_single_two hs,
    EuclideanSpace.norm_eq, Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity),
    Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, 2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) = D := ⟨_, rfl⟩
  rw [hDdef] at hD ⊢
  have hD' := hD.ne'
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hs.trans (one_pow 2).symm) with rfl | rfl
  · simp
    field_simp
    rw [← hDdef]
    ring
  · simp
    field_simp
    rw [← hDdef]
    ring

/-- The first vector of the quaternion frame nowhere points against the fan: near every point
the angle between `p i` and the vertical derivative of the fan, times the sign, stays away
from zero. -/
theorem sphereFan_angle {s : ℝ} (hs : s ^ 2 = 1) (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ δ > 0, ∀ᶠ v in 𝓝 x,
      s * (Manifold.quatFrame (sphereFan s v)).symm
          (mfderiv (𝓡 3) (𝓡 3) (sphereFan s) v (EuclideanSpace.single 2 (1 : ℝ))) 0 ≤
        (1 - δ) * ‖(Manifold.quatFrame (sphereFan s v)).symm
          (mfderiv (𝓡 3) (𝓡 3) (sphereFan s) v (EuclideanSpace.single 2 (1 : ℝ)))‖ := by
  have hDx := sphereFanDen_pos hs x
  obtain ⟨Dx, hDxdef⟩ : ∃ Dx : ℝ, 2 + 2 * s * x 1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) = Dx := ⟨_, rfl⟩
  rw [hDxdef] at hDx
  refine ⟨2 / (Dx + 1), by positivity, ?_⟩
  have hp : ∀ k : Fin 3, Continuous fun v : EuclideanSpace ℝ (Fin 3) => v k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  have hcont : Continuous fun v : EuclideanSpace ℝ (Fin 3) =>
      2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) :=
    (continuous_const.add (continuous_const.mul (hp 1))).add
      ((((hp 0).pow 2).add ((hp 1).pow 2)).add ((hp 2).pow 2))
  have hev : ∀ᶠ v in 𝓝 x, 2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) < Dx + 1 :=
    (hcont.tendsto x).eventually (gt_mem_nhds (by rw [hDxdef]; linarith))
  filter_upwards [hev] with v hv
  have hD := sphereFanDen_pos hs v
  rw [quatFrame_symm_mfderiv_sphereFan hs, norm_quatFrame_symm_mfderiv_sphereFan hs]
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, 2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) = D := ⟨_, rfl⟩
  rw [hDdef] at hD hv ⊢
  have e : s * (4 * v 1 + 2 * s * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - 4 * s * v 2 ^ 2) =
      2 * D - 4 - 4 * v 2 ^ 2 := by
    linear_combination (2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - 4 * v 2 ^ 2) * hs + 2 * hDdef
  rw [mul_div_assoc', e, div_le_iff₀ (by positivity)]
  have e2 : (1 - 2 / (Dx + 1)) * (2 / D) * D ^ 2 = 2 * D - 4 * (D / (Dx + 1)) := by
    field_simp
    ring
  have h1 : D / (Dx + 1) < 1 := (div_lt_one (by positivity)).2 hv
  rw [e2]
  nlinarith [sq_nonneg (v 2)]

/-! ### The differential of the fans -/

/-- A left inverse of the fan `Kuperberg.sphereFanMap`, defined on all of `ℝ⁴`. -/
noncomputable def sphereFanInv (s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-x 2 / (1 - s * x 1), s * (x 3 - (1 - s * x 1)) / (1 - s * x 1), -x 0 / (1 - s * x 1)]

/-- The map `Kuperberg.sphereFanInv` is a left inverse of the fan. -/
theorem sphereFanInv_sphereFanMap {s : ℝ} (hs : s ^ 2 = 1) (v : EuclideanSpace ℝ (Fin 3)) :
    sphereFanInv s (sphereFanMap s v) = v := by
  have hD := (sphereFanDen_pos hs v).ne'
  have hc := one_sub_mul_sphereFanMap_apply_one hs v
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, 2 + 2 * s * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) = D := ⟨_, rfl⟩
  rw [hDdef] at hD hc
  ext i
  fin_cases i
  · change -sphereFanMap s v 2 / (1 - s * sphereFanMap s v 1) = v 0
    rw [hc, sphereFanMap_apply_two, hDdef]
    field_simp
  · change s * (sphereFanMap s v 3 - (1 - s * sphereFanMap s v 1)) /
      (1 - s * sphereFanMap s v 1) = v 1
    rw [hc, sphereFanMap_apply_three, hDdef]
    field_simp
    linear_combination v 1 * hs
  · change -sphereFanMap s v 0 / (1 - s * sphereFanMap s v 1) = v 2
    rw [hc, sphereFanMap_apply_zero, hDdef]
    field_simp

/-- The map `Kuperberg.sphereFanInv` is differentiable at the points of the fan. -/
theorem differentiableAt_sphereFanInv {s : ℝ} (hs : s ^ 2 = 1) (v : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (sphereFanInv s) (sphereFanMap s v) := by
  have hc : 1 - s * sphereFanMap s v 1 ≠ 0 := by
    rw [one_sub_mul_sphereFanMap_apply_one hs v]
    exact (div_pos two_pos (sphereFanDen_pos hs v)).ne'
  have hp : ∀ k : Fin 4, ContDiffAt ℝ 1 (fun x : EuclideanSpace ℝ (Fin 4) => x k)
      (sphereFanMap s v) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt
  have hden : ContDiffAt ℝ 1 (fun x : EuclideanSpace ℝ (Fin 4) => 1 - s * x 1)
      (sphereFanMap s v) := contDiffAt_const.sub (contDiffAt_const.mul (hp 1))
  rw [differentiableAt_euclidean]
  intro i
  fin_cases i
  · exact ((hp 2).neg.div hden hc).differentiableAt (by simp)
  · exact ((contDiffAt_const.mul ((hp 3).sub hden)).div hden hc).differentiableAt (by simp)
  · exact ((hp 0).neg.div hden hc).differentiableAt (by simp)

/-- The derivative of the fan `Kuperberg.sphereFanMap` is injective. -/
theorem injective_fderiv_sphereFanMap {s : ℝ} (hs : s ^ 2 = 1) (v : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (fderiv ℝ (sphereFanMap s) v) := by
  have hcomp : sphereFanInv s ∘ sphereFanMap s = id :=
    funext fun w => sphereFanInv_sphereFanMap hs w
  have h := fderiv_comp v (differentiableAt_sphereFanInv hs v) (differentiableAt_sphereFanMap hs v)
  rw [hcomp, fderiv_id] at h
  intro a b hab
  have ha := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L a) h
  have hb := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L b) h
  simp only [ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.coe_comp,
    Function.comp_apply] at ha hb
  rw [ha, hb, hab]

/-- The differential of the fan `Kuperberg.sphereFan` is invertible at every point. -/
theorem bijective_mfderiv_sphereFan {s : ℝ} (hs : s ^ 2 = 1) (v : EuclideanSpace ℝ (Fin 3)) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (sphereFan s) v) := by
  have hinj : Function.Injective (mfderiv (𝓡 3) (𝓡 3) (sphereFan s) v) := by
    intro a b hab
    have ha := mvfderiv_coe_mfderiv_sphereFan hs v a
    rw [hab, mvfderiv_coe_mfderiv_sphereFan hs v b] at ha
    exact (injective_fderiv_sphereFanMap hs v ha).symm
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (mfderiv (𝓡 3) (𝓡 3) (sphereFan s) v).toLinearMap
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := L)).1 hinj⟩

end Kuperberg
