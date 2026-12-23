/-
Round circles of the 3-sphere are carried onto one another by homeomorphisms of the sphere.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Round circles of the 3-sphere

The 3-sphere is the unit sphere of `EuclideanSpace ℝ (Fin 4)`.  A round circle of the 3-sphere is
its intersection with an affine plane of `ℝ⁴` at distance less than `1` from the origin: the circle
with centre `c`, `‖c‖ < 1`, and radius `√(1 - ‖c‖²)` in the plane through `c` spanned by an
orthonormal pair `u`, `v` orthogonal to `c`.  The great circles are the round circles with centre
the origin.

Every round circle is the image of the great circle `x₂ = x₃ = 0` under a homeomorphism of the
sphere: a linear isometry moves the plane of the circle to a plane `x₂ = 0`, `x₃ = a`, and the
Möbius transformation
`x ↦ (√(1 - a²) x₀, √(1 - a²) x₁, √(1 - a²) x₂, x₃ - a) / (1 - a x₃)`
of the sphere moves the level `x₃ = a` to the equator `x₃ = 0`.

## Main definitions and results

* `Sphere3.boost`: the Möbius transformation above, a homeomorphism of the 3-sphere, for `|a| < 1`.
* `Sphere3.exists_homeomorph_image_eq_roundCircle`: every round circle of the 3-sphere is the image
  of the great circle `x₂ = x₃ = 0` under a homeomorphism of the sphere.
-/

open Metric

namespace Sphere3

/-- The map `x ↦ (√(1 - a²) x₀, √(1 - a²) x₁, √(1 - a²) x₂, x₃ - a) / (1 - a x₃)` of `ℝ⁴`.  For
`|a| < 1` it maps the unit sphere onto itself. -/
noncomputable def boostFun (a : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  (1 - a * x 3)⁻¹ • !₂[Real.sqrt (1 - a ^ 2) * x 0, Real.sqrt (1 - a ^ 2) * x 1,
    Real.sqrt (1 - a ^ 2) * x 2, x 3 - a]

/-- The first coordinate of `boostFun a x`. -/
theorem boostFun_apply_zero (a : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    boostFun a x 0 = (1 - a * x 3)⁻¹ * (Real.sqrt (1 - a ^ 2) * x 0) := by
  simp [boostFun]

/-- The second coordinate of `boostFun a x`. -/
theorem boostFun_apply_one (a : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    boostFun a x 1 = (1 - a * x 3)⁻¹ * (Real.sqrt (1 - a ^ 2) * x 1) := by
  simp [boostFun]

/-- The third coordinate of `boostFun a x`. -/
theorem boostFun_apply_two (a : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    boostFun a x 2 = (1 - a * x 3)⁻¹ * (Real.sqrt (1 - a ^ 2) * x 2) := by
  simp [boostFun]

/-- The last coordinate of `boostFun a x`. -/
theorem boostFun_apply_three (a : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    boostFun a x 3 = (1 - a * x 3)⁻¹ * (x 3 - a) := by
  simp [boostFun]

/-- On the unit sphere the denominator `1 - a x₃` is positive when `|a| < 1`. -/
theorem one_sub_mul_apply_three_pos {a : ℝ} (ha : |a| < 1) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : ‖x‖ = 1) : 0 < 1 - a * x 3 := by
  have h3 : |x 3| ≤ 1 := by
    have := PiLp.norm_apply_le x 3
    rwa [hx, Real.norm_eq_abs] at this
  have h : |a * x 3| < 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg a, abs_nonneg (x 3)]
  linarith [(abs_lt.1 h).2]

/-- The square of `√(1 - a²)` when `|a| < 1`. -/
theorem sqrt_one_sub_sq_mul_self {a : ℝ} (ha : |a| < 1) :
    Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - a ^ 2) = 1 - a ^ 2 := by
  apply Real.mul_self_sqrt
  have := (sq_lt_one_iff_abs_lt_one a).2 ha
  linarith

/-- The squares of the coordinates of a unit vector of `ℝ⁴` add up to `1`. -/
theorem sum_sq_eq_one_of_norm_eq_one {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) :
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq x
  rw [hx, Fin.sum_univ_four] at h
  linarith

/-- For `|a| < 1` the map `boostFun a` maps the unit sphere into itself. -/
theorem norm_boostFun {a : ℝ} (ha : |a| < 1) {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) :
    ‖boostFun a x‖ = 1 := by
  have hd := one_sub_mul_apply_three_pos ha hx
  have hr := sqrt_one_sub_sq_mul_self ha
  have hs := sum_sq_eq_one_of_norm_eq_one hx
  have h : ‖boostFun a x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    simp only [boostFun, PiLp.smul_apply, smul_eq_mul]
    simp
    field_simp
    linear_combination (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * hr + (1 - a ^ 2) * hs
  nlinarith [norm_nonneg (boostFun a x)]

/-- On the unit sphere, `boostFun (-a)` is a left inverse of `boostFun a` when `|a| < 1`. -/
theorem boostFun_neg_boostFun {a : ℝ} (ha : |a| < 1) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : ‖x‖ = 1) : boostFun (-a) (boostFun a x) = x := by
  have hd : 1 - a * x 3 ≠ 0 := (one_sub_mul_apply_three_pos ha hx).ne'
  have hr := sqrt_one_sub_sq_mul_self ha
  have ha2 : 1 - a ^ 2 ≠ 0 := by
    have := (sq_lt_one_iff_abs_lt_one a).2 ha
    linarith
  have h2 : (1 - -a * boostFun a x 3)⁻¹ = (1 - a * x 3) / (1 - a ^ 2) := by
    rw [boostFun_apply_three, ← inv_div]
    congr 1
    field_simp
    ring
  ext i
  fin_cases i
  · change boostFun (-a) (boostFun a x) 0 = x 0
    rw [boostFun_apply_zero, h2, boostFun_apply_zero, neg_sq]
    field_simp
    linear_combination x 0 * hr
  · change boostFun (-a) (boostFun a x) 1 = x 1
    rw [boostFun_apply_one, h2, boostFun_apply_one, neg_sq]
    field_simp
    linear_combination x 1 * hr
  · change boostFun (-a) (boostFun a x) 2 = x 2
    rw [boostFun_apply_two, h2, boostFun_apply_two, neg_sq]
    field_simp
    linear_combination x 2 * hr
  · change boostFun (-a) (boostFun a x) 3 = x 3
    rw [boostFun_apply_three, h2, boostFun_apply_three]
    field_simp
    ring

/-- For `|a| < 1` the map `boostFun a` is continuous on the unit sphere. -/
theorem continuous_boostFun {a : ℝ} (ha : |a| < 1) :
    Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      boostFun a (x : EuclideanSpace ℝ (Fin 4)) := by
  have h1 : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (1 - a * (x : EuclideanSpace ℝ (Fin 4)) 3)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun x =>
      (one_sub_mul_apply_three_pos ha (mem_sphere_zero_iff_norm.1 x.2)).ne'
  have h2 : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (!₂[Real.sqrt (1 - a ^ 2) * (x : EuclideanSpace ℝ (Fin 4)) 0,
        Real.sqrt (1 - a ^ 2) * (x : EuclideanSpace ℝ (Fin 4)) 1,
        Real.sqrt (1 - a ^ 2) * (x : EuclideanSpace ℝ (Fin 4)) 2,
        (x : EuclideanSpace ℝ (Fin 4)) 3 - a] : EuclideanSpace ℝ (Fin 4)) := by
    fun_prop
  exact h1.smul h2

/-- The Möbius transformation
`x ↦ (√(1 - a²) x₀, √(1 - a²) x₁, √(1 - a²) x₂, x₃ - a) / (1 - a x₃)` of the 3-sphere, for
`|a| < 1`: a homeomorphism of the sphere onto itself, with inverse the transformation of
parameter `-a`.  It fixes the poles `(0, 0, 0, ±1)` and moves the level `x₃ = a` to the equator
`x₃ = 0`. -/
noncomputable def boost (a : ℝ) (ha : |a| < 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun x := ⟨boostFun a x,
    mem_sphere_zero_iff_norm.2 (norm_boostFun ha (mem_sphere_zero_iff_norm.1 x.2))⟩
  invFun x := ⟨boostFun (-a) x, mem_sphere_zero_iff_norm.2
    (norm_boostFun (by rwa [abs_neg]) (mem_sphere_zero_iff_norm.1 x.2))⟩
  left_inv x := Subtype.ext (boostFun_neg_boostFun ha (mem_sphere_zero_iff_norm.1 x.2))
  right_inv x := Subtype.ext (by
    simpa using boostFun_neg_boostFun (a := -a) (by rwa [abs_neg])
      (mem_sphere_zero_iff_norm.1 x.2))
  continuous_toFun := (continuous_boostFun ha).subtype_mk _
  continuous_invFun := (continuous_boostFun (a := -a) (by rwa [abs_neg])).subtype_mk _

/-- A unit vector of `ℝ⁴` whose last two coordinates vanish is `(cos t, sin t, 0, 0)` for some
real number `t`. -/
theorem exists_cos_sin_of_norm_eq_one {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1)
    (h2 : x 2 = 0) (h3 : x 3 = 0) : ∃ t : ℝ, x = !₂[Real.cos t, Real.sin t, 0, 0] := by
  have hs := sum_sq_eq_one_of_norm_eq_one hx
  rw [h2, h3] at hs
  have hn : ‖(⟨x 0, x 1⟩ : ℂ)‖ = 1 := by
    have h : ‖(⟨x 0, x 1⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      nlinarith
    nlinarith [norm_nonneg (⟨x 0, x 1⟩ : ℂ)]
  have hz0 : (⟨x 0, x 1⟩ : ℂ) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    exact zero_ne_one hn
  refine ⟨Complex.arg ⟨x 0, x 1⟩, ?_⟩
  ext i
  fin_cases i
  · simp [Complex.cos_arg hz0, hn]
  · simp [Complex.sin_arg, hn]
  · simpa using h2
  · simpa using h3

/-- For an orthonormal triple `u`, `v`, `w` of `ℝ⁴` and a real number `a` with `|a| < 1`, the
round circle with centre `a • w` in the plane spanned by `u` and `v` is the image of the great
circle `x₂ = x₃ = 0` under a homeomorphism of the 3-sphere. -/
theorem exists_homeomorph_image_eq_of_orthonormal {u v w : EuclideanSpace ℝ (Fin 4)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (huv : inner ℝ u v = 0)
    (huw : inner ℝ u w = 0) (hvw : inner ℝ v w = 0) {a : ℝ} (ha : |a| < 1) :
    ∃ f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      f '' {x | (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} =
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∃ t : ℝ, (x : EuclideanSpace ℝ (Fin 4)) =
          a • w + Real.sqrt (1 - a ^ 2) • (Real.cos t • u + Real.sin t • v)} := by
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm]; exact huv
  have hwu : inner ℝ w u = 0 := by rw [real_inner_comm]; exact huw
  have hwv : inner ℝ w v = 0 := by rw [real_inner_comm]; exact hvw
  have horth : Orthonormal ℝ (({0, 1, 3} : Set (Fin 4)).domRestrict ![u, v, 0, w]) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : i = 0 ∨ i = 1 ∨ i = 3 := by simpa using hi
    have hj' : j = 0 ∨ j = 1 ∨ j = 3 := by simpa using hj
    rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;>
      simp [Set.domRestrict, hu, hv, hw, huv, huw, hvw, hvu, hwu, hwv]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = Fintype.card (Fin 4))
  have hb0 : b 0 = u := by simpa using hb 0 (by simp)
  have hb1 : b 1 = v := by simpa using hb 1 (by simp)
  have hb3 : b 3 = w := by simpa using hb 3 (by simp)
  have hsymm : ∀ c s d : ℝ, b.repr.symm (!₂[c, s, 0, d] : EuclideanSpace ℝ (Fin 4)) =
      c • u + s • v + d • w := by
    intro c s d
    rw [← b.sum_repr_symm, Fin.sum_univ_four]
    simp [hb0, hb1, hb3]
  let R : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    b.repr.symm.toHomeomorph.subtype (fun x => by simp)
  have ha' : |-a| < 1 := by rwa [abs_neg]
  have key : ∀ (t : ℝ) (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (y : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0] →
      ((R (boost (-a) ha' y) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) =
        a • w + Real.sqrt (1 - a ^ 2) • (Real.cos t • u + Real.sin t • v) := by
    intro t y hy
    change b.repr.symm (boostFun (-a) (y : EuclideanSpace ℝ (Fin 4))) = _
    have h : boostFun (-a) (y : EuclideanSpace ℝ (Fin 4)) =
        !₂[Real.sqrt (1 - a ^ 2) * Real.cos t, Real.sqrt (1 - a ^ 2) * Real.sin t, 0, a] := by
      rw [hy]
      ext i
      fin_cases i <;> simp [boostFun]
    rw [h, hsymm]
    module
  refine ⟨(boost (-a) ha').trans R, ?_⟩
  ext x
  constructor
  · rintro ⟨y, ⟨h2, h3⟩, rfl⟩
    obtain ⟨t, ht⟩ := exists_cos_sin_of_norm_eq_one (mem_sphere_zero_iff_norm.1 y.2) h2 h3
    exact ⟨t, key t y ht⟩
  · rintro ⟨t, ht⟩
    have hy : ‖(!₂[Real.cos t, Real.sin t, 0, 0] : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
      have h : ‖(!₂[Real.cos t, Real.sin t, 0, 0] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
        simp
      nlinarith [norm_nonneg (!₂[Real.cos t, Real.sin t, 0, 0] : EuclideanSpace ℝ (Fin 4))]
    refine ⟨⟨_, mem_sphere_zero_iff_norm.2 hy⟩, ⟨by simp, by simp⟩, Subtype.ext ?_⟩
    rw [ht]
    exact key t _ rfl

/-- **Round circles are unknotted.**  Every round circle of the 3-sphere, the circle with centre
`c`, `‖c‖ < 1`, and radius `√(1 - ‖c‖²)` in the plane through `c` spanned by an orthonormal pair
`u`, `v` orthogonal to `c`, is the image of the great circle `x₂ = x₃ = 0` under a homeomorphism
of the sphere. -/
theorem exists_homeomorph_image_eq_roundCircle {c u v : EuclideanSpace ℝ (Fin 4)}
    (hc : ‖c‖ < 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0)
    (hcu : inner ℝ c u = 0) (hcv : inner ℝ c v = 0) :
    ∃ f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      f '' {x | (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} =
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∃ t : ℝ, (x : EuclideanSpace ℝ (Fin 4)) =
          c + Real.sqrt (1 - ‖c‖ ^ 2) • (Real.cos t • u + Real.sin t • v)} := by
  obtain ⟨w, hw, huw, hvw, hcw⟩ : ∃ w : EuclideanSpace ℝ (Fin 4),
      ‖w‖ = 1 ∧ inner ℝ u w = 0 ∧ inner ℝ v w = 0 ∧ c = ‖c‖ • w := by
    by_cases h0 : c = 0
    · have hvu : inner ℝ v u = 0 := by rw [real_inner_comm]; exact huv
      have horth : Orthonormal ℝ (({0, 1} : Set (Fin 4)).domRestrict ![u, v, 0, 0]) := by
        rw [orthonormal_iff_ite]
        rintro ⟨i, hi⟩ ⟨j, hj⟩
        have hi' : i = 0 ∨ i = 1 := by simpa using hi
        have hj' : j = 0 ∨ j = 1 := by simpa using hj
        rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;>
          simp [Set.domRestrict, hu, hv, huv, hvu]
      obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
        (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = Fintype.card (Fin 4))
      have hb0 : b 0 = u := by simpa using hb 0 (by simp)
      have hb1 : b 1 = v := by simpa using hb 1 (by simp)
      refine ⟨b 2, b.orthonormal.1 2, ?_, ?_, by simp [h0]⟩
      · rw [← hb0]
        exact b.orthonormal.2 (by decide)
      · rw [← hb1]
        exact b.orthonormal.2 (by decide)
    · have hn : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 h0
      refine ⟨‖c‖⁻¹ • c, ?_, ?_, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      · rw [inner_smul_right, real_inner_comm, hcu, mul_zero]
      · rw [inner_smul_right, real_inner_comm, hcv, mul_zero]
      · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  obtain ⟨f, hf⟩ := exists_homeomorph_image_eq_of_orthonormal hu hv hw huv huw hvw
    (a := ‖c‖) (by rwa [abs_norm])
  refine ⟨f, ?_⟩
  rw [hf, ← hcw]

end Sphere3
