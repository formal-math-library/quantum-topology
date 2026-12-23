/-
The homeomorphisms of the 3-sphere that stretch the second complex coordinate.
-/
import Canon.Lemmas.Knot.CliffordCurves
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Stretching the second complex coordinate of the 3-sphere

The 3-sphere is the unit sphere of `ℝ⁴ = ℂ²`, with complex coordinates `z₁ = x₀ + i x₁` and
`z₂ = x₂ + i x₃`.  For a real number `s` the map `(z₁, z₂) ↦ (z₁, e ^ s z₂)`, followed by the
radial projection onto the sphere, is a homeomorphism of the 3-sphere; these homeomorphisms form
a flow, so each of them moves every subset by an ambient isotopy.  They permute the tori
`|z₁|² = c`, `0 < c < 1`, which are the boundaries of the round tubes about the great circle
`z₂ = 0`.

## Main definitions and results

* `Knot.stretch s`: the homeomorphism `(z₁, z₂) ↦ (z₁, e ^ s z₂)/‖(z₁, e ^ s z₂)‖`.
* `Knot.ambientIsotopic_stretch_image`: it moves every subset by an ambient isotopy.
* `Knot.stretch_sq_eq_iff`: it carries the torus `|z₁|² = e ^ (2 s) |z₂|²` onto the torus
  `|z₁|² = |z₂|²`; `Knot.exists_stretch_sq_eq_iff`: every torus `|z₁|² = c`, `0 < c < 1`, is
  carried onto the torus `|z₁|² = |z₂|²` by some `Knot.stretch s`.
* `Knot.roundMap r r' h u v`: the point `(r u, r' v)` of the torus `|z₁| = r`, `|z₂| = r'`.
* `Knot.isEmbedding_roundMap_pow_and_range_eq`: for coprime positive integers `p`, `q` the set
  `z₁ ^ p = z₂ ^ q` of the 3-sphere is the simple closed curve `z ↦ (r z ^ q, r' z ^ p)`, where
  `r` and `r'` are the positive numbers with `r² + r'² = 1` and `r ^ p = r' ^ q`
  (`Knot.exists_pos_sq_add_sq_eq_one_and_pow_eq_pow`).
-/

namespace Knot

open Topology

/-- The square of the norm of `(z₁, e ^ s z₂)`, for a point `(z₁, z₂)` of the 3-sphere. -/
noncomputable def stretchNormSq (s : ℝ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℝ :=
  x.1 0 ^ 2 + x.1 1 ^ 2 + Real.exp s ^ 2 * (x.1 2 ^ 2 + x.1 3 ^ 2)

/-- The vector `(z₁, e ^ s z₂)` does not vanish on the 3-sphere. -/
theorem stretchNormSq_pos (s : ℝ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    0 < stretchNormSq s x := by
  have h := sum_sq_apply_sphere x
  have hE : 0 < Real.exp s ^ 2 := pow_pos (Real.exp_pos s) 2
  unfold stretchNormSq
  rcases le_or_gt (Real.exp s ^ 2) 1 with h1 | h1
  · nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1), sq_nonneg (x.1 2), sq_nonneg (x.1 3)]
  · nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1), sq_nonneg (x.1 2), sq_nonneg (x.1 3)]

/-- The point `(z₁, e ^ s z₂)/‖(z₁, e ^ s z₂)‖` of the 3-sphere. -/
noncomputable def stretchFun (s : ℝ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  sphereMk (x.1 0 / √(stretchNormSq s x)) (x.1 1 / √(stretchNormSq s x))
    (Real.exp s * x.1 2 / √(stretchNormSq s x)) (Real.exp s * x.1 3 / √(stretchNormSq s x)) (by
      have hN := stretchNormSq_pos s x
      have hn : √(stretchNormSq s x) ^ 2 = stretchNormSq s x := Real.sq_sqrt hN.le
      have hn0 : √(stretchNormSq s x) ≠ 0 := (Real.sqrt_pos.2 hN).ne'
      rw [div_pow, div_pow, div_pow, div_pow, hn, ← add_div, ← add_div, ← add_div,
        div_eq_one_iff_eq hN.ne']
      unfold stretchNormSq
      ring)

/-- The squared modulus of the first complex coordinate of the stretched point. -/
theorem stretchFun_sq_fst (s : ℝ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (stretchFun s x).1 0 ^ 2 + (stretchFun s x).1 1 ^ 2 =
      (x.1 0 ^ 2 + x.1 1 ^ 2) / stretchNormSq s x := by
  have hN := stretchNormSq_pos s x
  have hn : √(stretchNormSq s x) ^ 2 = stretchNormSq s x := Real.sq_sqrt hN.le
  simp only [stretchFun, sphereMk_apply_zero, sphereMk_apply_one]
  rw [div_pow, div_pow, hn, ← add_div]

/-- The squared modulus of the second complex coordinate of the stretched point. -/
theorem stretchFun_sq_snd (s : ℝ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (stretchFun s x).1 2 ^ 2 + (stretchFun s x).1 3 ^ 2 =
      Real.exp s ^ 2 * (x.1 2 ^ 2 + x.1 3 ^ 2) / stretchNormSq s x := by
  have hN := stretchNormSq_pos s x
  have hn : √(stretchNormSq s x) ^ 2 = stretchNormSq s x := Real.sq_sqrt hN.le
  simp only [stretchFun, sphereMk_apply_two, sphereMk_apply_three]
  rw [div_pow, div_pow, hn, ← add_div]
  congr 1
  ring

/-- Stretching by `-s` a point stretched by `s`: the norm to divide by is the inverse one. -/
theorem stretchNormSq_neg_stretchFun (s : ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    stretchNormSq (-s) (stretchFun s x) = (stretchNormSq s x)⁻¹ := by
  have hN := stretchNormSq_pos s x
  have h := sum_sq_apply_sphere x
  have hE : Real.exp (-s) ^ 2 * Real.exp s ^ 2 = 1 := by
    rw [← mul_pow, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_pow]
  have h1 := stretchFun_sq_fst s x
  have h2 := stretchFun_sq_snd s x
  unfold stretchNormSq at h1 h2 ⊢
  rw [h1, h2]
  unfold stretchNormSq at hN
  field_simp
  nlinarith [hE]

/-- Stretching by `s` and then by `-s` gives the point back. -/
theorem stretchFun_neg_stretchFun (s : ℝ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    stretchFun (-s) (stretchFun s x) = x := by
  have hN := stretchNormSq_pos s x
  have hn0 : √(stretchNormSq s x) ≠ 0 := (Real.sqrt_pos.2 hN).ne'
  have hE : Real.exp (-s) * Real.exp s = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hsq : √(stretchNormSq (-s) (stretchFun s x)) = (√(stretchNormSq s x))⁻¹ := by
    rw [stretchNormSq_neg_stretchFun, Real.sqrt_inv]
  apply sphere_ext_apply
  · show (stretchFun s x).1 0 / √(stretchNormSq (-s) (stretchFun s x)) = x.1 0
    rw [hsq]
    simp only [stretchFun, sphereMk_apply_zero]
    field_simp
  · show (stretchFun s x).1 1 / √(stretchNormSq (-s) (stretchFun s x)) = x.1 1
    rw [hsq]
    simp only [stretchFun, sphereMk_apply_one]
    field_simp
  · show Real.exp (-s) * (stretchFun s x).1 2 / √(stretchNormSq (-s) (stretchFun s x)) = x.1 2
    rw [hsq]
    simp only [stretchFun, sphereMk_apply_two]
    field_simp
    linear_combination (x.1 2) * hE
  · show Real.exp (-s) * (stretchFun s x).1 3 / √(stretchNormSq (-s) (stretchFun s x)) = x.1 3
    rw [hsq]
    simp only [stretchFun, sphereMk_apply_three]
    field_simp
    linear_combination (x.1 3) * hE

/-- The maps `stretchFun s` depend continuously on the parameter and on the point. -/
theorem continuous_stretchFun :
    Continuous fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      stretchFun p.1 p.2 := by
  have he : Continuous fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      Real.exp p.1 := Real.continuous_exp.comp continuous_fst
  have hx : ∀ i : Fin 4, Continuous fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      p.2.1 i := fun i => (continuous_apply_sphere i).comp continuous_snd
  have hN : Continuous fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      √(stretchNormSq p.1 p.2) := by
    unfold stretchNormSq
    exact Real.continuous_sqrt.comp ((((hx 0).pow 2).add ((hx 1).pow 2)).add
      ((he.pow 2).mul (((hx 2).pow 2).add ((hx 3).pow 2))))
  have h0 : ∀ p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      √(stretchNormSq p.1 p.2) ≠ 0 := fun p => (Real.sqrt_pos.2 (stretchNormSq_pos p.1 p.2)).ne'
  exact continuous_sphereMk ((hx 0).div hN h0) ((hx 1).div hN h0) ((he.mul (hx 2)).div hN h0)
    ((he.mul (hx 3)).div hN h0) _

/-- Each map `stretchFun s` is continuous. -/
theorem continuous_stretchFun_right (s : ℝ) : Continuous (stretchFun s) := by
  have h : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (s, x) :=
    continuous_const.prodMk continuous_id
  have h2 := Continuous.comp continuous_stretchFun h
  exact h2

/-- The map `(z₁, z₂) ↦ (z₁, e ^ s z₂)/‖(z₁, e ^ s z₂)‖` as a homeomorphism of the 3-sphere onto
itself. -/
noncomputable def stretch (s : ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun := stretchFun s
  invFun := stretchFun (-s)
  left_inv := stretchFun_neg_stretchFun s
  right_inv x := by
    have h := stretchFun_neg_stretchFun (-s) x
    rw [neg_neg] at h
    exact h
  continuous_toFun := continuous_stretchFun_right s
  continuous_invFun := continuous_stretchFun_right (-s)

/-- Stretching by `0` is the identity. -/
theorem stretch_zero : stretch 0 = Homeomorph.refl _ := by
  ext x : 1
  have h := sum_sq_apply_sphere x
  have hN : stretchNormSq 0 x = 1 := by
    unfold stretchNormSq
    rw [Real.exp_zero]
    linarith
  apply sphere_ext_apply <;> simp [stretch, stretchFun, hN]

/-- Every subset of the 3-sphere is ambient isotopic to its image under `stretch s`: the maps
`stretch (t s)`, `0 ≤ t ≤ 1`, form an ambient isotopy. -/
theorem ambientIsotopic_stretch_image (s : ℝ)
    (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    AmbientIsotopic K (stretch s '' K) := by
  have h := AmbientIsotopic.of_family (fun t : unitInterval => stretch (t * s)) (by
    have h1 : Continuous fun p : unitInterval × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        ((p.1 : ℝ) * s, p.2) :=
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const).prodMk continuous_snd
    have h2 := Continuous.comp continuous_stretchFun h1
    exact h2) (by simp [stretch_zero]) K
  simpa using h

/-- The map `stretch s` carries the torus `|z₁|² = e ^ (2 s) |z₂|²` onto the torus
`|z₁|² = |z₂|²`. -/
theorem stretch_sq_eq_iff (s : ℝ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (stretch s x).1 0 ^ 2 + (stretch s x).1 1 ^ 2 =
        (stretch s x).1 2 ^ 2 + (stretch s x).1 3 ^ 2 ↔
      x.1 0 ^ 2 + x.1 1 ^ 2 = Real.exp s ^ 2 * (x.1 2 ^ 2 + x.1 3 ^ 2) := by
  have hN := stretchNormSq_pos s x
  show (stretchFun s x).1 0 ^ 2 + (stretchFun s x).1 1 ^ 2 =
    (stretchFun s x).1 2 ^ 2 + (stretchFun s x).1 3 ^ 2 ↔ _
  rw [stretchFun_sq_fst, stretchFun_sq_snd, div_left_inj' hN.ne']

/-- Every torus `|z₁|² = c` with `0 < c < 1` is carried onto the torus `|z₁|² = |z₂|²` by some
`stretch s`. -/
theorem exists_stretch_sq_eq_iff {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ s : ℝ, ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (stretch s x).1 0 ^ 2 + (stretch s x).1 1 ^ 2 =
          (stretch s x).1 2 ^ 2 + (stretch s x).1 3 ^ 2 ↔
        x.1 0 ^ 2 + x.1 1 ^ 2 = c := by
  have hpos : 0 < c / (1 - c) := div_pos hc0 (by linarith)
  refine ⟨Real.log (c / (1 - c)) / 2, fun x => ?_⟩
  have hE : Real.exp (Real.log (c / (1 - c)) / 2) ^ 2 = c / (1 - c) := by
    have h2 : ((2 : ℕ) : ℝ) * (Real.log (c / (1 - c)) / 2) = Real.log (c / (1 - c)) := by
      push_cast
      ring
    rw [← Real.exp_nat_mul, h2, Real.exp_log hpos]
  have h := sum_sq_apply_sphere x
  have h1 : (1 : ℝ) - c ≠ 0 := by linarith
  rw [stretch_sq_eq_iff, hE]
  constructor
  · intro hx
    field_simp at hx
    nlinarith
  · intro hx
    field_simp
    nlinarith

/-! ### Curves on the tori `|z₁|² = c` -/

/-- For positive integers `p` and `q` there are positive real numbers `r` and `r'` with
`r² + r'² = 1` and `r ^ p = r' ^ q`. -/
theorem exists_pos_sq_add_sq_eq_one_and_pow_eq_pow {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∃ r r' : ℝ, 0 < r ∧ 0 < r' ∧ r ^ 2 + r' ^ 2 = 1 ∧ r ^ p = r' ^ q := by
  have hf : Continuous fun t : ℝ => t ^ p - √(1 - t ^ 2) ^ q := by fun_prop
  have h0 : (0 : ℝ) ^ p - √(1 - (0 : ℝ) ^ 2) ^ q = -1 := by
    simp [hp.ne']
  have h1 : (1 : ℝ) ^ p - √(1 - (1 : ℝ) ^ 2) ^ q = 1 := by
    simp [hq.ne']
  have hmem : (0 : ℝ) ∈ Set.Icc ((0 : ℝ) ^ p - √(1 - (0 : ℝ) ^ 2) ^ q)
      ((1 : ℝ) ^ p - √(1 - (1 : ℝ) ^ 2) ^ q) := by
    rw [h0, h1]
    constructor <;> norm_num
  obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ := intermediate_value_Icc (zero_le_one' ℝ) hf.continuousOn hmem
  have ht' : t ^ p - √(1 - t ^ 2) ^ q = 0 := ht
  have hne0 : t ≠ 0 := by
    rintro rfl
    rw [h0] at ht'
    norm_num at ht'
  have hne1 : t ≠ 1 := by
    rintro rfl
    rw [h1] at ht'
    norm_num at ht'
  have hlt0 : 0 < t := lt_of_le_of_ne ht0 (Ne.symm hne0)
  have hlt1 : t < 1 := lt_of_le_of_ne ht1 hne1
  have hpos : 0 < 1 - t ^ 2 := by nlinarith
  refine ⟨t, √(1 - t ^ 2), hlt0, Real.sqrt_pos.2 hpos, ?_, sub_eq_zero.1 ht'⟩
  rw [Real.sq_sqrt hpos.le]
  ring

/-- The positive solution of `r² + r'² = 1`, `r ^ p = r' ^ q` is unique, for positive integers
`p` and `q`. -/
theorem eq_and_eq_of_sq_add_sq_eq_one_of_pow_eq_pow {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {a b r r' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (h : a ^ p = b ^ q)
    (hr : 0 < r) (hr' : 0 < r') (hrr : r ^ 2 + r' ^ 2 = 1) (h' : r ^ p = r' ^ q) :
    a = r ∧ b = r' := by
  rcases lt_trichotomy a r with hlt | heq | hgt
  · exfalso
    have hb' : r' < b := lt_of_pow_lt_pow_left₀ 2 hb (by nlinarith)
    have h1 : a ^ p < r ^ p := pow_lt_pow_left₀ hlt ha hp.ne'
    have h2 : r' ^ q < b ^ q := pow_lt_pow_left₀ hb' hr'.le hq.ne'
    linarith
  · refine ⟨heq, ?_⟩
    subst heq
    exact (sq_eq_sq₀ hb hr'.le).1 (by linarith)
  · exfalso
    have hb' : b < r' := lt_of_pow_lt_pow_left₀ 2 hr'.le (by nlinarith)
    have h1 : r ^ p < a ^ p := pow_lt_pow_left₀ hgt hr.le hp.ne'
    have h2 : b ^ q < r' ^ q := pow_lt_pow_left₀ hb' hb hq.ne'
    linarith

/-- The point `(r u, r' v)` of the 3-sphere, for unit complex numbers `u`, `v` and real numbers
`r`, `r'` with `r² + r'² = 1`. -/
noncomputable def roundMap (r r' : ℝ) (h : r ^ 2 + r' ^ 2 = 1) (u v : Circle) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  sphereMk (r * (u : ℂ).re) (r * (u : ℂ).im) (r' * (v : ℂ).re) (r' * (v : ℂ).im) (by
    have hu := circle_re_sq_add_im_sq u
    have hv := circle_re_sq_add_im_sq v
    calc _ = r ^ 2 * ((u : ℂ).re ^ 2 + (u : ℂ).im ^ 2) +
          r' ^ 2 * ((v : ℂ).re ^ 2 + (v : ℂ).im ^ 2) := by ring
      _ = 1 := by rw [hu, hv, mul_one, mul_one, h])

/-- The complex coordinates of the point `(r u, r' v)`. -/
theorem roundMap_coords (r r' : ℝ) (h : r ^ 2 + r' ^ 2 = 1) (u v : Circle) :
    (⟨(roundMap r r' h u v).1 0, (roundMap r r' h u v).1 1⟩ : ℂ) = (r : ℂ) * (u : ℂ) ∧
      (⟨(roundMap r r' h u v).1 2, (roundMap r r' h u v).1 3⟩ : ℂ) = (r' : ℂ) * (v : ℂ) := by
  constructor <;> apply Complex.ext <;> simp [roundMap]

/-- The point `(r u, r' v)` lies on the torus `|z₁|² = r²`. -/
theorem roundMap_sq_fst (r r' : ℝ) (h : r ^ 2 + r' ^ 2 = 1) (u v : Circle) :
    (roundMap r r' h u v).1 0 ^ 2 + (roundMap r r' h u v).1 1 ^ 2 = r ^ 2 := by
  have hu := circle_re_sq_add_im_sq u
  simp only [roundMap, sphereMk_apply_zero, sphereMk_apply_one]
  calc _ = r ^ 2 * ((u : ℂ).re ^ 2 + (u : ℂ).im ^ 2) := by ring
    _ = r ^ 2 := by rw [hu, mul_one]

/-- The map `(u, v) ↦ (r u, r' v)` is injective when `r` and `r'` do not vanish. -/
theorem roundMap_injective {r r' : ℝ} (h : r ^ 2 + r' ^ 2 = 1) (hr : r ≠ 0) (hr' : r' ≠ 0)
    {u v u' v' : Circle} (he : roundMap r r' h u v = roundMap r r' h u' v') :
    u = u' ∧ v = v' := by
  have e0 : r * (u : ℂ).re = r * (u' : ℂ).re := congrArg (fun x => x.1 0) he
  have e1 : r * (u : ℂ).im = r * (u' : ℂ).im := congrArg (fun x => x.1 1) he
  have e2 : r' * (v : ℂ).re = r' * (v' : ℂ).re := congrArg (fun x => x.1 2) he
  have e3 : r' * (v : ℂ).im = r' * (v' : ℂ).im := congrArg (fun x => x.1 3) he
  exact ⟨Circle.ext (Complex.ext (mul_left_cancel₀ hr e0) (mul_left_cancel₀ hr e1)),
    Circle.ext (Complex.ext (mul_left_cancel₀ hr' e2) (mul_left_cancel₀ hr' e3))⟩

/-- The map `(u, v) ↦ (r u, r' v)` is continuous. -/
theorem continuous_roundMap (r r' : ℝ) (h : r ^ 2 + r' ^ 2 = 1) :
    Continuous fun p : Circle × Circle => roundMap r r' h p.1 p.2 := by
  have hu : Continuous fun p : Circle × Circle => (p.1 : ℂ) :=
    continuous_subtype_val.comp continuous_fst
  have hv : Continuous fun p : Circle × Circle => (p.2 : ℂ) :=
    continuous_subtype_val.comp continuous_snd
  exact continuous_sphereMk (continuous_const.mul (Complex.continuous_re.comp hu))
    (continuous_const.mul (Complex.continuous_im.comp hu))
    (continuous_const.mul (Complex.continuous_re.comp hv))
    (continuous_const.mul (Complex.continuous_im.comp hv)) _

/-- A point of the 3-sphere with `|z₁| = r` and `|z₂| = r'`, for positive `r` and `r'`, is
`(r u, r' v)` for some unit complex numbers `u` and `v`. -/
theorem exists_roundMap_eq {r r' : ℝ} (h : r ^ 2 + r' ^ 2 = 1) (hr : 0 < r) (hr' : 0 < r')
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hx : x.1 0 ^ 2 + x.1 1 ^ 2 = r ^ 2) :
    ∃ u v : Circle, roundMap r r' h u v = x := by
  have h1 := sum_sq_apply_sphere x
  have hx' : x.1 2 ^ 2 + x.1 3 ^ 2 = r' ^ 2 := by linarith
  refine ⟨circleMk (x.1 0 / r) (x.1 1 / r) ?_, circleMk (x.1 2 / r') (x.1 3 / r') ?_, ?_⟩
  · rw [div_pow, div_pow, ← add_div, hx, div_self (pow_ne_zero 2 hr.ne')]
  · rw [div_pow, div_pow, ← add_div, hx', div_self (pow_ne_zero 2 hr'.ne')]
  · apply sphere_ext_apply <;> simp only [roundMap, sphereMk_apply_zero, sphereMk_apply_one,
      sphereMk_apply_two, sphereMk_apply_three, circleMk_re, circleMk_im]
    · exact mul_div_cancel₀ _ hr.ne'
    · exact mul_div_cancel₀ _ hr.ne'
    · exact mul_div_cancel₀ _ hr'.ne'
    · exact mul_div_cancel₀ _ hr'.ne'

/-- For coprime positive integers `p` and `q` and positive real numbers `r`, `r'` with
`r² + r'² = 1` and `r ^ p = r' ^ q`, the curve `z ↦ (r z ^ q, r' z ^ p)` is a topological
embedding of the circle into the 3-sphere, and its image is the set `z₁ ^ p = z₂ ^ q`. -/
theorem isEmbedding_roundMap_pow_and_range_eq {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : Nat.Coprime p q) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (h : r ^ 2 + r' ^ 2 = 1)
    (hrr : r ^ p = r' ^ q) :
    IsEmbedding (fun z : Circle => roundMap r r' h (z ^ q) (z ^ p)) ∧
      Set.range (fun z : Circle => roundMap r r' h (z ^ q) (z ^ p)) =
        {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (⟨x.1 0, x.1 1⟩ : ℂ) ^ p = (⟨x.1 2, x.1 3⟩ : ℂ) ^ q} := by
  have hcop : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 hpq
  have hrrC : (r : ℂ) ^ p = (r' : ℂ) ^ q := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, hrr]
  have hrC : (r : ℂ) ^ p ≠ 0 := pow_ne_zero p (Complex.ofReal_ne_zero.2 hr.ne')
  constructor
  · have hc : Continuous fun z : Circle => roundMap r r' h (z ^ q) (z ^ p) := by
      have h1 : Continuous fun z : Circle => (z ^ q, z ^ p) :=
        (continuous_pow q).prodMk (continuous_pow p)
      have h2 := Continuous.comp (continuous_roundMap r r' h) h1
      exact h2
    refine (hc.isClosedEmbedding fun z w he => ?_).isEmbedding
    obtain ⟨e1, e2⟩ := roundMap_injective h hr.ne' hr'.ne' he
    apply cliffordCurve_injective hcop
    show cliffordMap (z ^ (q : ℤ)) (z ^ (p : ℤ)) = cliffordMap (w ^ (q : ℤ)) (w ^ (p : ℤ))
    rw [zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast, e1, e2]
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨c1, c2⟩ := roundMap_coords r r' h (z ^ q) (z ^ p)
      show (⟨(roundMap r r' h (z ^ q) (z ^ p)).1 0,
          (roundMap r r' h (z ^ q) (z ^ p)).1 1⟩ : ℂ) ^ p =
        (⟨(roundMap r r' h (z ^ q) (z ^ p)).1 2, (roundMap r r' h (z ^ q) (z ^ p)).1 3⟩ : ℂ) ^ q
      rw [c1, c2, mul_pow, mul_pow, hrrC, Circle.coe_pow, Circle.coe_pow, ← pow_mul, ← pow_mul,
        mul_comm q p]
    · intro hx
      have hx' : (⟨x.1 0, x.1 1⟩ : ℂ) ^ p = (⟨x.1 2, x.1 3⟩ : ℂ) ^ q := hx
      have h1 := sum_sq_apply_sphere x
      have hn : ∀ a b : ℝ, ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
        rw [Complex.sq_norm, Complex.normSq_mk]
        ring
      have hnorm : ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ ^ p = ‖(⟨x.1 2, x.1 3⟩ : ℂ)‖ ^ q := by
        rw [← norm_pow, ← norm_pow, hx']
      obtain ⟨ea, -⟩ := eq_and_eq_of_sq_add_sq_eq_one_of_pow_eq_pow hp hq (norm_nonneg _)
        (norm_nonneg _) (by rw [hn, hn]; linarith) hnorm hr hr' h hrr
      have hsq : x.1 0 ^ 2 + x.1 1 ^ 2 = r ^ 2 := by rw [← hn, ea]
      obtain ⟨u, v, rfl⟩ := exists_roundMap_eq h hr hr' x hsq
      obtain ⟨c1, c2⟩ := roundMap_coords r r' h u v
      rw [c1, c2, mul_pow, mul_pow, hrrC] at hx'
      have huv : (u : ℂ) ^ p = (v : ℂ) ^ q := mul_left_cancel₀ (hrrC ▸ hrC) hx'
      have huv' : u ^ (p : ℤ) = v ^ (q : ℤ) := by
        rw [zpow_natCast, zpow_natCast]
        apply Circle.ext
        rw [Circle.coe_pow, Circle.coe_pow, huv]
      obtain ⟨z, hz⟩ := (cliffordMap_mem_range_cliffordCurve_iff hcop u v).2 huv'
      obtain ⟨e1, e2⟩ := cliffordMap_injective hz
      rw [zpow_natCast] at e1 e2
      refine ⟨z, ?_⟩
      show roundMap r r' h (z ^ q) (z ^ p) = roundMap r r' h u v
      rw [e1, e2]

end Knot
