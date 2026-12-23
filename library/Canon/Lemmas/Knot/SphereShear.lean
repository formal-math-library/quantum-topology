/-
The homeomorphisms of the 3-sphere that shear the first complex coordinate along a power of the
second.
-/
import Canon.Lemmas.Knot.SphereStretch

/-!
# Shearing the 3-sphere

The 3-sphere is the unit sphere of `ℝ⁴ = ℂ²`, with complex coordinates `z₁ = x₀ + i x₁` and
`z₂ = x₂ + i x₃`.  For a natural number `k` and a real number `s` the map
`(z₁, z₂) ↦ (z₁ - s z₂ ^ (k + 1) / |z₂| ^ k, z₂)` commutes with the multiplication by positive
numbers, and, followed by the radial projection onto the sphere, it is a homeomorphism of the
3-sphere.  These homeomorphisms form a flow in `s`, so each of them moves every subset by an
ambient isotopy.  A suitable one carries the curve `z₁ = z₂ ^ (k + 1)` onto the great circle
`z₁ = 0`, and all of them keep the great circle `z₂ = 0`.

## Main definitions and results

* `Knot.unitPow k w`: the complex number `w ^ (k + 1) / |w| ^ k`, of the modulus of `w`.
* `Knot.shear k s`: the homeomorphism induced by `(z₁, z₂) ↦ (z₁ - s z₂ ^ (k + 1) / |z₂| ^ k, z₂)`.
* `Knot.ambientIsotopic_shear_image`: it moves every subset by an ambient isotopy.
* `Knot.ambientIsotopic_setOf_eq_pow_union`: the curve `z₁ = z₂ ^ (k + 1)` of the 3-sphere is
  ambient isotopic to the great circle `z₁ = 0`, by an ambient isotopy that keeps the great
  circle `z₂ = 0`.
-/

namespace Knot

open Topology Filter

/-! ### The power rescaled to the modulus of the base -/

/-- The complex number `w ^ (k + 1) / |w| ^ k`: the power `w ^ (k + 1)`, rescaled to the modulus
of `w`.  It is `0` for `w = 0`. -/
noncomputable def unitPow (k : ℕ) (w : ℂ) : ℂ :=
  w ^ (k + 1) / ((‖w‖ ^ k : ℝ) : ℂ)

/-- The rescaled power of `0` is `0`. -/
theorem unitPow_zero (k : ℕ) : unitPow k 0 = 0 := by
  simp [unitPow]

/-- The rescaled power of `w` has the modulus of `w`. -/
theorem norm_unitPow (k : ℕ) (w : ℂ) : ‖unitPow k w‖ = ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [unitPow]
  · have h0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    rw [unitPow, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      pow_succ]
    field_simp

/-- The rescaled power commutes with the multiplication by a positive number. -/
theorem unitPow_real_mul (k : ℕ) {c : ℝ} (hc : 0 < c) (w : ℂ) :
    unitPow k ((c : ℂ) * w) = (c : ℂ) * unitPow k w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [unitPow]
  · have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
    have hw0 : ((‖w‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
    simp only [unitPow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, mul_pow,
      Complex.ofReal_mul, Complex.ofReal_pow]
    field_simp
    ring

/-- The rescaled power is continuous. -/
theorem continuous_unitPow (k : ℕ) : Continuous (unitPow k) := by
  rw [continuous_iff_continuousAt]
  intro w
  rcases eq_or_ne w 0 with rfl | hw
  · rw [ContinuousAt, unitPow_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_unitPow]
    have h : Tendsto (fun w : ℂ => ‖w‖) (𝓝 0) (𝓝 ‖(0 : ℂ)‖) := continuous_norm.continuousAt
    simpa using h
  · have h0 : ((‖w‖ ^ k : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (pow_ne_zero k (norm_ne_zero_iff.2 hw))
    unfold unitPow
    exact ContinuousAt.div (by fun_prop) (by fun_prop) h0

/-- The squares of the real and imaginary parts of the rescaled power of `a + i b` add up to
`a² + b²`. -/
theorem unitPow_re_sq_add_im_sq (k : ℕ) (a b : ℝ) :
    (unitPow k ⟨a, b⟩).re ^ 2 + (unitPow k ⟨a, b⟩).im ^ 2 = a ^ 2 + b ^ 2 := by
  have h := norm_unitPow k ⟨a, b⟩
  have h1 := Complex.sq_norm (unitPow k ⟨a, b⟩)
  have h2 := Complex.sq_norm (⟨a, b⟩ : ℂ)
  rw [Complex.normSq_apply] at h1 h2
  rw [h, h2] at h1
  simp only at h1
  nlinarith

/-- The rescaled power of `(a + i b)/n`, for a positive number `n`. -/
theorem unitPow_div (k : ℕ) (a b : ℝ) {n : ℝ} (hn : 0 < n) :
    unitPow k ⟨a / n, b / n⟩ = ((n⁻¹ : ℝ) : ℂ) * unitPow k ⟨a, b⟩ := by
  rw [← unitPow_real_mul k (inv_pos.2 hn)]
  congr 1
  apply Complex.ext <;>
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, div_eq_inv_mul]

/-! ### The shear -/

/-- The square of the norm of `(z₁ - s z₂ ^ (k + 1) / |z₂| ^ k, z₂)`, for a point `(z₁, z₂)` of
the 3-sphere. -/
noncomputable def shearNormSq (k : ℕ) (s : ℝ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ℝ :=
  (x.1 0 - s * (unitPow k ⟨x.1 2, x.1 3⟩).re) ^ 2 +
    (x.1 1 - s * (unitPow k ⟨x.1 2, x.1 3⟩).im) ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2

/-- The vector `(z₁ - s z₂ ^ (k + 1) / |z₂| ^ k, z₂)` does not vanish on the 3-sphere. -/
theorem shearNormSq_pos (k : ℕ) (s : ℝ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    0 < shearNormSq k s x := by
  have h := sum_sq_apply_sphere x
  have hu := unitPow_re_sq_add_im_sq k (x.1 2) (x.1 3)
  unfold shearNormSq
  by_contra hneg
  have h0 : (x.1 0 - s * (unitPow k ⟨x.1 2, x.1 3⟩).re) ^ 2 +
      (x.1 1 - s * (unitPow k ⟨x.1 2, x.1 3⟩).im) ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2 = 0 :=
    le_antisymm (not_lt.1 hneg) (by positivity)
  have h2 : x.1 2 ^ 2 + x.1 3 ^ 2 = 0 := by
    nlinarith [sq_nonneg (x.1 0 - s * (unitPow k ⟨x.1 2, x.1 3⟩).re),
      sq_nonneg (x.1 1 - s * (unitPow k ⟨x.1 2, x.1 3⟩).im), sq_nonneg (x.1 2), sq_nonneg (x.1 3)]
  rw [h2] at hu
  have hre : (unitPow k ⟨x.1 2, x.1 3⟩).re = 0 := by
    nlinarith [sq_nonneg (unitPow k ⟨x.1 2, x.1 3⟩).re, sq_nonneg (unitPow k ⟨x.1 2, x.1 3⟩).im]
  have him : (unitPow k ⟨x.1 2, x.1 3⟩).im = 0 := by
    nlinarith [sq_nonneg (unitPow k ⟨x.1 2, x.1 3⟩).re, sq_nonneg (unitPow k ⟨x.1 2, x.1 3⟩).im]
  rw [hre, him] at h0
  simp only [mul_zero, sub_zero] at h0
  linarith

/-- The point `(z₁ - s z₂ ^ (k + 1) / |z₂| ^ k, z₂)`, projected radially onto the 3-sphere. -/
noncomputable def shearFun (k : ℕ) (s : ℝ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  sphereMk ((x.1 0 - s * (unitPow k ⟨x.1 2, x.1 3⟩).re) / √(shearNormSq k s x))
    ((x.1 1 - s * (unitPow k ⟨x.1 2, x.1 3⟩).im) / √(shearNormSq k s x))
    (x.1 2 / √(shearNormSq k s x)) (x.1 3 / √(shearNormSq k s x)) (by
      have hN := shearNormSq_pos k s x
      have hn : √(shearNormSq k s x) ^ 2 = shearNormSq k s x := Real.sq_sqrt hN.le
      rw [div_pow, div_pow, div_pow, div_pow, hn, ← add_div, ← add_div, ← add_div,
        div_eq_one_iff_eq hN.ne']
      rfl)

/-- The rescaled power of the second complex coordinate of a sheared point. -/
theorem unitPow_shearFun (k : ℕ) (s : ℝ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    unitPow k ⟨(shearFun k s x).1 2, (shearFun k s x).1 3⟩ =
      (((√(shearNormSq k s x))⁻¹ : ℝ) : ℂ) * unitPow k ⟨x.1 2, x.1 3⟩ :=
  unitPow_div k (x.1 2) (x.1 3) (Real.sqrt_pos.2 (shearNormSq_pos k s x))

/-- Shearing by `-s` a point sheared by `s`: the norm to divide by is the inverse one. -/
theorem shearNormSq_neg_shearFun (k : ℕ) (s : ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    shearNormSq k (-s) (shearFun k s x) = (shearNormSq k s x)⁻¹ := by
  have hN := shearNormSq_pos k s x
  have h := sum_sq_apply_sphere x
  have hn : √(shearNormSq k s x) ^ 2 = shearNormSq k s x := Real.sq_sqrt hN.le
  have hn0 : √(shearNormSq k s x) ≠ 0 := (Real.sqrt_pos.2 hN).ne'
  have e : shearNormSq k (-s) (shearFun k s x) =
      (x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2) / √(shearNormSq k s x) ^ 2 := by
    conv_lhs => rw [shearNormSq, unitPow_shearFun]
    simp only [shearFun, sphereMk_apply_zero, sphereMk_apply_one, sphereMk_apply_two,
      sphereMk_apply_three, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    field_simp
    ring
  rw [e, h, hn, one_div]

/-- Shearing by `s` and then by `-s` gives the point back. -/
theorem shearFun_neg_shearFun (k : ℕ) (s : ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    shearFun k (-s) (shearFun k s x) = x := by
  have hN := shearNormSq_pos k s x
  have hn0 : √(shearNormSq k s x) ≠ 0 := (Real.sqrt_pos.2 hN).ne'
  have hsq : √(shearNormSq k (-s) (shearFun k s x)) = (√(shearNormSq k s x))⁻¹ := by
    rw [shearNormSq_neg_shearFun, Real.sqrt_inv]
  have hu := unitPow_shearFun k s x
  apply sphere_ext_apply
  · show ((shearFun k s x).1 0 -
        -s * (unitPow k ⟨(shearFun k s x).1 2, (shearFun k s x).1 3⟩).re) /
      √(shearNormSq k (-s) (shearFun k s x)) = x.1 0
    rw [hsq, hu]
    simp only [shearFun, sphereMk_apply_zero, Complex.re_ofReal_mul]
    field_simp
    ring
  · show ((shearFun k s x).1 1 -
        -s * (unitPow k ⟨(shearFun k s x).1 2, (shearFun k s x).1 3⟩).im) /
      √(shearNormSq k (-s) (shearFun k s x)) = x.1 1
    rw [hsq, hu]
    simp only [shearFun, sphereMk_apply_one, Complex.im_ofReal_mul]
    field_simp
    ring
  · show (shearFun k s x).1 2 / √(shearNormSq k (-s) (shearFun k s x)) = x.1 2
    rw [hsq]
    simp only [shearFun, sphereMk_apply_two]
    field_simp
  · show (shearFun k s x).1 3 / √(shearNormSq k (-s) (shearFun k s x)) = x.1 3
    rw [hsq]
    simp only [shearFun, sphereMk_apply_three]
    field_simp

/-- The maps `shearFun k s` depend continuously on the parameter `s` and on the point. -/
theorem continuous_shearFun (k : ℕ) :
    Continuous fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      shearFun k p.1 p.2 := by
  have hs : Continuous fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => p.1 :=
    continuous_fst
  have hx : ∀ i : Fin 4, Continuous fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      p.2.1 i := fun i => (continuous_apply_sphere i).comp continuous_snd
  have hw : Continuous fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      unitPow k ⟨p.2.1 2, p.2.1 3⟩ := by
    refine (continuous_unitPow k).comp ?_
    have e : (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (⟨p.2.1 2, p.2.1 3⟩ : ℂ)) =
        fun p => ((p.2.1 2 : ℝ) : ℂ) + ((p.2.1 3 : ℝ) : ℂ) * Complex.I := by
      funext p
      apply Complex.ext <;> simp
    rw [e]
    exact (Complex.continuous_ofReal.comp (hx 2)).add
      ((Complex.continuous_ofReal.comp (hx 3)).mul continuous_const)
  have hre := Complex.continuous_re.comp hw
  have him := Complex.continuous_im.comp hw
  have hN : Continuous fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      √(shearNormSq k p.1 p.2) := by
    unfold shearNormSq
    exact Real.continuous_sqrt.comp ((((((hx 0).sub (hs.mul hre)).pow 2).add
      (((hx 1).sub (hs.mul him)).pow 2)).add ((hx 2).pow 2)).add ((hx 3).pow 2))
  have h0 : ∀ p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      √(shearNormSq k p.1 p.2) ≠ 0 := fun p => (Real.sqrt_pos.2 (shearNormSq_pos k p.1 p.2)).ne'
  exact continuous_sphereMk (((hx 0).sub (hs.mul hre)).div hN h0)
    (((hx 1).sub (hs.mul him)).div hN h0) ((hx 2).div hN h0) ((hx 3).div hN h0) _

/-- Each map `shearFun k s` is continuous. -/
theorem continuous_shearFun_right (k : ℕ) (s : ℝ) : Continuous (shearFun k s) := by
  have h : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (s, x) :=
    continuous_const.prodMk continuous_id
  have h2 := Continuous.comp (continuous_shearFun k) h
  exact h2

/-- The map `(z₁, z₂) ↦ (z₁ - s z₂ ^ (k + 1) / |z₂| ^ k, z₂)`, followed by the radial projection,
as a homeomorphism of the 3-sphere onto itself. -/
noncomputable def shear (k : ℕ) (s : ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun := shearFun k s
  invFun := shearFun k (-s)
  left_inv := shearFun_neg_shearFun k s
  right_inv x := by
    have h := shearFun_neg_shearFun k (-s) x
    rw [neg_neg] at h
    exact h
  continuous_toFun := continuous_shearFun_right k s
  continuous_invFun := continuous_shearFun_right k (-s)

/-- Shearing by `0` is the identity. -/
theorem shear_zero (k : ℕ) : shear k 0 = Homeomorph.refl _ := by
  ext x : 1
  have h := sum_sq_apply_sphere x
  have hN : shearNormSq k 0 x = 1 := by
    unfold shearNormSq
    simp only [zero_mul, sub_zero]
    exact h
  apply sphere_ext_apply <;> simp [shear, shearFun, hN]

/-- Every subset of the 3-sphere is ambient isotopic to its image under `shear k s`: the maps
`shear k (t s)`, `0 ≤ t ≤ 1`, form an ambient isotopy. -/
theorem ambientIsotopic_shear_image (k : ℕ) (s : ℝ)
    (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    AmbientIsotopic K (shear k s '' K) := by
  have h := AmbientIsotopic.of_family (fun t : unitInterval => shear k (t * s)) (by
    have h1 : Continuous fun p : unitInterval × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        ((p.1 : ℝ) * s, p.2) :=
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const).prodMk continuous_snd
    have h2 := Continuous.comp (continuous_shearFun k) h1
    exact h2) (by simp [shear_zero]) K
  simpa using h

/-! ### The curve `z₁ = z₂ ^ (k + 1)` -/

/-- The sheared point lies on the great circle `z₁ = 0` exactly when
`z₁ = s z₂ ^ (k + 1) / |z₂| ^ k`. -/
theorem shear_apply_fst_eq_zero_iff (k : ℕ) (s : ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ((shear k s x).1 0 = 0 ∧ (shear k s x).1 1 = 0) ↔
      (⟨x.1 0, x.1 1⟩ : ℂ) = (s : ℂ) * unitPow k ⟨x.1 2, x.1 3⟩ := by
  have hn0 : √(shearNormSq k s x) ≠ 0 := (Real.sqrt_pos.2 (shearNormSq_pos k s x)).ne'
  have e0 : (shear k s x).1 0 =
      (x.1 0 - s * (unitPow k ⟨x.1 2, x.1 3⟩).re) / √(shearNormSq k s x) := rfl
  have e1 : (shear k s x).1 1 =
      (x.1 1 - s * (unitPow k ⟨x.1 2, x.1 3⟩).im) / √(shearNormSq k s x) := rfl
  rw [e0, e1, div_eq_zero_iff, div_eq_zero_iff, Complex.ext_iff]
  simp only [hn0, or_false, sub_eq_zero, Complex.re_ofReal_mul, Complex.im_ofReal_mul]

/-- The sheared point lies on the great circle `z₂ = 0` exactly when the point does. -/
theorem shear_apply_snd_eq_zero_iff (k : ℕ) (s : ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ((shear k s x).1 2 = 0 ∧ (shear k s x).1 3 = 0) ↔ (x.1 2 = 0 ∧ x.1 3 = 0) := by
  have hn0 : √(shearNormSq k s x) ≠ 0 := (Real.sqrt_pos.2 (shearNormSq_pos k s x)).ne'
  have e2 : (shear k s x).1 2 = x.1 2 / √(shearNormSq k s x) := rfl
  have e3 : (shear k s x).1 3 = x.1 3 / √(shearNormSq k s x) := rfl
  rw [e2, e3, div_eq_zero_iff, div_eq_zero_iff]
  simp only [hn0, or_false]

/-- On the 3-sphere the equation `z₁ = z₂ ^ (k + 1)` says that
`z₁ = r' ^ k z₂ ^ (k + 1) / |z₂| ^ k`, where `r'` is the positive number with
`r' ^ (2 k + 2) + r'² = 1`: both equations force `|z₂| = r'`. -/
theorem eq_pow_iff_eq_mul_unitPow (k : ℕ) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : r ^ 2 + r' ^ 2 = 1) (hrr : r ^ 1 = r' ^ (k + 1))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (⟨x.1 0, x.1 1⟩ : ℂ) = (⟨x.1 2, x.1 3⟩ : ℂ) ^ (k + 1) ↔
      (⟨x.1 0, x.1 1⟩ : ℂ) = ((r' ^ k : ℝ) : ℂ) * unitPow k ⟨x.1 2, x.1 3⟩ := by
  have hs : ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ ^ 2 + ‖(⟨x.1 2, x.1 3⟩ : ℂ)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    have := sum_sq_apply_sphere x
    simp only
    linarith
  have hr'k : ((r' ^ k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (pow_ne_zero k hr'.ne')
  -- both sides reduce to `z₂ ^ (k + 1)` once `|z₂| = r'`
  have hval : ‖(⟨x.1 2, x.1 3⟩ : ℂ)‖ = r' →
      ((r' ^ k : ℝ) : ℂ) * unitPow k ⟨x.1 2, x.1 3⟩ = (⟨x.1 2, x.1 3⟩ : ℂ) ^ (k + 1) := by
    intro hb
    rw [unitPow, hb, mul_div_cancel₀ _ hr'k]
  constructor
  · intro hx
    have hnorm : ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ ^ 1 = ‖(⟨x.1 2, x.1 3⟩ : ℂ)‖ ^ (k + 1) := by
      rw [pow_one, hx, norm_pow]
    have hb := (eq_and_eq_of_sq_add_sq_eq_one_of_pow_eq_pow (p := 1) (q := k + 1) one_pos
      (Nat.succ_pos k) (norm_nonneg _) (norm_nonneg _) hs hnorm hr hr' h hrr).2
    rw [hval hb]
    exact hx
  · intro hx
    have hnorm : ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ = r' ^ k * ‖(⟨x.1 2, x.1 3⟩ : ℂ)‖ := by
      rw [hx, norm_mul, norm_unitPow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hb : ‖(⟨x.1 2, x.1 3⟩ : ℂ)‖ = r' := by
      have hr1 : r = r' ^ k * r' := by
        rw [← pow_succ, ← hrr, pow_one]
      rw [hnorm] at hs
      rw [hr1] at h
      have hmul : ((r' ^ k) ^ 2 + 1) * (‖(⟨x.1 2, x.1 3⟩ : ℂ)‖ ^ 2 - r' ^ 2) = 0 := by
        nlinarith
      have hne : (r' ^ k) ^ 2 + 1 ≠ 0 := by positivity
      have hsq : ‖(⟨x.1 2, x.1 3⟩ : ℂ)‖ ^ 2 = r' ^ 2 :=
        sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left hne)
      exact (sq_eq_sq₀ (norm_nonneg _) hr'.le).1 hsq
    rw [hx, hval hb]

/-- The curve `z₁ = z₂ ^ (k + 1)` of the 3-sphere is ambient isotopic to the great circle
`z₁ = 0`, by an ambient isotopy that keeps the great circle `z₂ = 0`: for every proposition `P`,
the union of the curve with the set of the points with `P` and `z₂ = 0` is ambient isotopic to
the union of the great circle `z₁ = 0` with that set. -/
theorem ambientIsotopic_setOf_eq_pow_union (k : ℕ) (P : Prop) :
    AmbientIsotopic
      ({x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (⟨x.1 0, x.1 1⟩ : ℂ) = (⟨x.1 2, x.1 3⟩ : ℂ) ^ (k + 1)} ∪
        {x | P ∧ x.1 2 = 0 ∧ x.1 3 = 0})
      ({x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 = 0 ∧ x.1 1 = 0} ∪
        {x | P ∧ x.1 2 = 0 ∧ x.1 3 = 0}) := by
  obtain ⟨r, r', hr, hr', h, hrr⟩ :=
    exists_pos_sq_add_sq_eq_one_and_pow_eq_pow (p := 1) (q := k + 1) one_pos (Nat.succ_pos k)
  have key : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      x ∈ ({x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (⟨x.1 0, x.1 1⟩ : ℂ) = (⟨x.1 2, x.1 3⟩ : ℂ) ^ (k + 1)} ∪
        {x | P ∧ x.1 2 = 0 ∧ x.1 3 = 0}) ↔
      shear k (r' ^ k) x ∈
        ({x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 = 0 ∧ x.1 1 = 0} ∪
          {x | P ∧ x.1 2 = 0 ∧ x.1 3 = 0}) := by
    intro x
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    rw [shear_apply_fst_eq_zero_iff, shear_apply_snd_eq_zero_iff,
      eq_pow_iff_eq_mul_unitPow k hr hr' h hrr]
  have himg : shear k (r' ^ k) ''
      ({x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (⟨x.1 0, x.1 1⟩ : ℂ) = (⟨x.1 2, x.1 3⟩ : ℂ) ^ (k + 1)} ∪
        {x | P ∧ x.1 2 = 0 ∧ x.1 3 = 0}) =
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 = 0 ∧ x.1 1 = 0} ∪
        {x | P ∧ x.1 2 = 0 ∧ x.1 3 = 0} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (key x).1 hx
    · intro hy
      refine ⟨(shear k (r' ^ k)).symm y, (key _).2 ?_, (shear k (r' ^ k)).apply_symm_apply y⟩
      rw [(shear k (r' ^ k)).apply_symm_apply]
      exact hy
  rw [← himg]
  exact ambientIsotopic_shear_image k (r' ^ k) _

end Knot
