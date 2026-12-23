/-
Discs in the 3-sphere bounded by the curves of the Borromean rings: each curve bounds a disc
that misses the next curve and a disc that misses the one after.
-/
import Canon.Lemmas.Knot.BorromeanRings

/-!
# Discs bounded by the Borromean rings

The curve `j` of the Borromean rings lies in the great sphere `x_j = 0` of the unit sphere of
`ℝ⁴`, where it is the graph of the height `-cos (2θ) / 3` over the circle of directions.  Over
the point `z = x + i y` of the unit disc take the vector of `ℝ⁴` whose coordinate of index `j`
is `0`, whose next two coordinates are `r x` and `r y`, and whose last coordinate is
`h + c (1 - |z|²)`, with `h = -(x² - y²) / 3` and `r = √(1 - h²)`.  On the unit circle this is
the point of the curve; it never vanishes when `c ≠ 0`, and divided by its length it gives a
disc in the great sphere bounded by the curve: the cap over the pole `(0, 0, 0, 1)` for
`c > 0`, the cap over the opposite pole for `c < 0`.

The curve `j + 1` meets the great sphere `x_j = 0` at two points of height `-1 / 3`, where the
disc pushed up has a height that is not negative; the curve `j + 2` meets it at two points of
height `1 / 3`, where the disc pushed down has a height that is not positive.  So the disc
pushed up misses the curve `j + 1`, and the disc pushed down misses the curve `j + 2`.

* `Knot.borromeanCapVec`, `Knot.borromeanCap`: the vector and the disc.
* `Knot.borromeanCap_exp`: the disc is bounded by the curve.
* `Knot.borromeanCap_notMem_range_add_one`, `Knot.borromeanCap_notMem_range_add_two`: the
  curves that the two discs miss.
-/

open Metric

noncomputable section

namespace Knot

/-! ### The vector over a point of the disc -/

/-- The height `-(x² - y²) / 3` over the point `z = x + i y` of the unit disc, which on the unit
circle is the height of the curves of the Borromean rings. -/
def borromeanCapHeight (z : ℂ) : ℝ := -(z.re ^ 2 - z.im ^ 2) / 3

/-- The radius `√(1 - h²)` over the point `z` of the unit disc, `h` being the height there. -/
def borromeanCapRadius (z : ℂ) : ℝ := Real.sqrt (1 - borromeanCapHeight z ^ 2)

/-- A vector of `ℝ⁴` over the point `z` of the unit disc: on the unit circle it is the point of
the curve `j` of the Borromean rings, and inside the disc its last coordinate is pushed by
`c (1 - |z|²)`. -/
def borromeanCapVec : Fin 3 → ℝ → ℂ → EuclideanSpace ℝ (Fin 4)
  | 0 => fun c z => !₂[0, borromeanCapRadius z * z.re, borromeanCapRadius z * z.im,
      borromeanCapHeight z + c * (1 - Complex.normSq z)]
  | 1 => fun c z => !₂[borromeanCapRadius z * z.im, 0, borromeanCapRadius z * z.re,
      borromeanCapHeight z + c * (1 - Complex.normSq z)]
  | 2 => fun c z => !₂[borromeanCapRadius z * z.re, borromeanCapRadius z * z.im, 0,
      borromeanCapHeight z + c * (1 - Complex.normSq z)]

/-- On the unit disc the square of the height is at most `1 / 9`. -/
theorem borromeanCapHeight_sq_le {z : ℂ} (hz : Complex.normSq z ≤ 1) :
    borromeanCapHeight z ^ 2 ≤ 1 / 9 := by
  rw [Complex.normSq_apply] at hz
  unfold borromeanCapHeight
  have h1 : 0 ≤ z.re ^ 2 := sq_nonneg _
  have h2 : 0 ≤ z.im ^ 2 := sq_nonneg _
  nlinarith

/-- On the unit disc the radius is positive. -/
theorem borromeanCapRadius_pos {z : ℂ} (hz : Complex.normSq z ≤ 1) :
    0 < borromeanCapRadius z := by
  unfold borromeanCapRadius
  have := borromeanCapHeight_sq_le hz
  exact Real.sqrt_pos.2 (by linarith)

/-- The points of the closed unit disc have squared norm at most `1`. -/
theorem normSq_le_one_of_mem_closedBall (z : closedBall (0 : ℂ) 1) :
    Complex.normSq (z : ℂ) ≤ 1 := by
  have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg (z : ℂ)]

/-- Over the unit disc the vector does not vanish when `c ≠ 0`: where the two middle
coordinates vanish the point is the centre, and there the last coordinate is `c`. -/
theorem borromeanCapVec_ne_zero (j : Fin 3) {c : ℝ} (hc : c ≠ 0) (z : closedBall (0 : ℂ) 1) :
    borromeanCapVec j c z ≠ 0 := by
  intro h
  have hR := borromeanCapRadius_pos (normSq_le_one_of_mem_closedBall z)
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
  have e3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
  have key : (z : ℂ).re = 0 → (z : ℂ).im = 0 →
      borromeanCapHeight z + c * (1 - Complex.normSq z) = 0 → False := by
    intro hre him h3
    rw [Complex.normSq_apply] at h3
    unfold borromeanCapHeight at h3
    rw [hre, him] at h3
    norm_num at h3
    exact hc h3
  fin_cases j
  · simp [borromeanCapVec] at e1 e2 e3
    exact key (e1.resolve_left hR.ne') (e2.resolve_left hR.ne') e3
  · simp [borromeanCapVec] at e0 e2 e3
    exact key (e2.resolve_left hR.ne') (e0.resolve_left hR.ne') e3
  · simp [borromeanCapVec] at e0 e1 e3
    exact key (e0.resolve_left hR.ne') (e1.resolve_left hR.ne') e3

/-- The height is a continuous function of the point of the disc. -/
theorem continuous_borromeanCapHeight : Continuous borromeanCapHeight := by
  unfold borromeanCapHeight
  fun_prop

/-- The radius is a continuous function of the point of the disc. -/
theorem continuous_borromeanCapRadius : Continuous borromeanCapRadius := by
  unfold borromeanCapRadius
  exact Real.continuous_sqrt.comp (by have := continuous_borromeanCapHeight; fun_prop)

/-- The vector is a continuous function of the point of the disc. -/
theorem continuous_borromeanCapVec (j : Fin 3) (c : ℝ) : Continuous (borromeanCapVec j c) := by
  have h1 := continuous_borromeanCapHeight
  have h2 := continuous_borromeanCapRadius
  have h3 : Continuous fun z : ℂ => Complex.normSq z := Complex.continuous_normSq
  fin_cases j
  all_goals
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop

/-- On the unit circle the vector is the point of the curve `j` of the Borromean rings. -/
theorem borromeanCapVec_exp (j : Fin 3) (c t : ℝ) :
    borromeanCapVec j c (Complex.exp (t * Complex.I)) = borromeanCurve j t := by
  have hre : (Complex.exp (t * Complex.I)).re = Real.cos t := Complex.exp_ofReal_mul_I_re t
  have him : (Complex.exp (t * Complex.I)).im = Real.sin t := Complex.exp_ofReal_mul_I_im t
  have hN : Complex.normSq (Complex.exp (t * Complex.I)) = 1 := by
    rw [Complex.normSq_apply, hre, him]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hH : borromeanCapHeight (Complex.exp (t * Complex.I)) = borromeanHeight t := by
    unfold borromeanCapHeight borromeanHeight
    rw [hre, him, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hR : borromeanCapRadius (Complex.exp (t * Complex.I)) = borromeanRadius t := by
    unfold borromeanCapRadius borromeanRadius
    rw [hH]
  fin_cases j <;> simp [borromeanCapVec, borromeanCurve, hre, him, hN, hH, hR]

/-! ### The discs -/

/-- A disc in the 3-sphere bounded by the curve `j` of the Borromean rings: the vector
`borromeanCapVec j c z` divided by its length. -/
def borromeanCap (j : Fin 3) {c : ℝ} (hc : c ≠ 0) (z : closedBall (0 : ℂ) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨‖borromeanCapVec j c z‖⁻¹ • borromeanCapVec j c z, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (borromeanCapVec_ne_zero j hc z))]⟩

/-- The disc is a continuous map of the closed unit disc to the 3-sphere. -/
theorem continuous_borromeanCap (j : Fin 3) {c : ℝ} (hc : c ≠ 0) :
    Continuous (borromeanCap j hc) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous fun z : closedBall (0 : ℂ) 1 => borromeanCapVec j c z :=
    (continuous_borromeanCapVec j c).comp continuous_subtype_val
  exact (h1.norm.inv₀ fun z => norm_ne_zero_iff.2 (borromeanCapVec_ne_zero j hc z)).smul h1

/-- The disc is bounded by the curve `j` of the Borromean rings: on the unit circle it is the
point of the curve. -/
theorem borromeanCap_exp (j : Fin 3) {c : ℝ} (hc : c ≠ 0) (t : ℝ)
    (ht : Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1) :
    borromeanCap j hc ⟨Complex.exp (t * Complex.I), ht⟩ = borromeanRings j t := by
  apply Subtype.ext
  show ‖borromeanCapVec j c (Complex.exp (t * Complex.I))‖⁻¹ •
    borromeanCapVec j c (Complex.exp (t * Complex.I)) = borromeanCurve j t
  rw [borromeanCapVec_exp]
  have h1 : ‖borromeanCurve j t‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (borromeanCurve_mem_sphere j t)
  rw [h1, inv_one, one_smul]

/-- If a point of a disc lies on a curve of the Borromean rings, the vector over the point of
the disc is a positive multiple of the point of the curve. -/
theorem exists_borromeanCapVec_eq_mul {i j : Fin 3} {c : ℝ} (hc : c ≠ 0)
    {z : closedBall (0 : ℂ) 1} {φ : ℝ} (h : borromeanRings i φ = borromeanCap j hc z) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ k : Fin 4, borromeanCapVec j c z k = lam * borromeanCurve i φ k := by
  have hne : ‖borromeanCapVec j c z‖ ≠ 0 :=
    norm_ne_zero_iff.2 (borromeanCapVec_ne_zero j hc z)
  refine ⟨‖borromeanCapVec j c z‖, lt_of_le_of_ne (norm_nonneg _) hne.symm, fun k => ?_⟩
  have e : borromeanCurve i φ = ‖borromeanCapVec j c z‖⁻¹ • borromeanCapVec j c z :=
    congrArg Subtype.val h
  rw [e]
  simp [mul_inv_cancel_left₀ hne]

/-! ### The curves that the discs miss -/

/-- A disc pushed up does not meet a curve at a point where the sine of the parameter of the
curve and the real part of the point of the disc vanish: the curve has height `-1 / 3` there,
and the disc a height that is not negative. -/
theorem false_of_borromeanCap_pos {z : closedBall (0 : ℂ) 1} {c lam φ : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (h0 : 0 = lam * (borromeanRadius φ * Real.sin φ))
    (h1 : borromeanCapRadius z * (z : ℂ).re = 0)
    (h3 : borromeanCapHeight z + c * (1 - Complex.normSq z) = lam * borromeanHeight φ) :
    False := by
  have hs : Real.sin φ = 0 := by
    rcases mul_eq_zero.1 h0.symm with h | h
    · exact absurd h hlam.ne'
    · exact (mul_eq_zero.1 h).resolve_left (borromeanRadius_pos φ).ne'
  have hx : (z : ℂ).re = 0 := (mul_eq_zero.1 h1).resolve_left
    (borromeanCapRadius_pos (normSq_le_one_of_mem_closedBall z)).ne'
  have hN := normSq_le_one_of_mem_closedBall z
  rw [borromeanHeight_of_sin_eq_zero hs] at h3
  rw [Complex.normSq_apply, hx] at hN
  rw [Complex.normSq_apply] at h3
  unfold borromeanCapHeight at h3
  rw [hx] at h3
  nlinarith [sq_nonneg (z : ℂ).im]

/-- A disc pushed down does not meet a curve at a point where the cosine of the parameter of
the curve and the imaginary part of the point of the disc vanish: the curve has height `1 / 3`
there, and the disc a height that is not positive. -/
theorem false_of_borromeanCap_neg {z : closedBall (0 : ℂ) 1} {c lam φ : ℝ} (hc : c < 0)
    (hlam : 0 < lam) (h0 : 0 = lam * (borromeanRadius φ * Real.cos φ))
    (h1 : borromeanCapRadius z * (z : ℂ).im = 0)
    (h3 : borromeanCapHeight z + c * (1 - Complex.normSq z) = lam * borromeanHeight φ) :
    False := by
  have hs : Real.cos φ = 0 := by
    rcases mul_eq_zero.1 h0.symm with h | h
    · exact absurd h hlam.ne'
    · exact (mul_eq_zero.1 h).resolve_left (borromeanRadius_pos φ).ne'
  have hy : (z : ℂ).im = 0 := (mul_eq_zero.1 h1).resolve_left
    (borromeanCapRadius_pos (normSq_le_one_of_mem_closedBall z)).ne'
  have hN := normSq_le_one_of_mem_closedBall z
  rw [borromeanHeight_of_cos_eq_zero hs] at h3
  rw [Complex.normSq_apply, hy] at hN
  rw [Complex.normSq_apply] at h3
  unfold borromeanCapHeight at h3
  rw [hy] at h3
  nlinarith [sq_nonneg (z : ℂ).re]

/-- The disc bounded by the curve `j` and pushed up misses the curve `j + 1`. -/
theorem borromeanCap_notMem_range_add_one (j : Fin 3) {c : ℝ} (hc : 0 < c)
    (z : closedBall (0 : ℂ) 1) :
    borromeanCap j hc.ne' z ∉ Set.range (borromeanRings (j + 1)) := by
  rintro ⟨φ, hφ⟩
  obtain ⟨lam, hlam, e⟩ := exists_borromeanCapVec_eq_mul _ hφ
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  fin_cases j
  · simp [borromeanCapVec, borromeanCurve, -mul_eq_zero, -zero_eq_mul] at e0 e1 e3
    exact false_of_borromeanCap_pos hc hlam e0 e1 e3
  · simp [borromeanCapVec, borromeanCurve, -mul_eq_zero, -zero_eq_mul] at e1 e2 e3
    exact false_of_borromeanCap_pos hc hlam e1 e2 e3
  · simp [borromeanCapVec, borromeanCurve, -mul_eq_zero, -zero_eq_mul] at e2 e0 e3
    exact false_of_borromeanCap_pos hc hlam e2 e0 e3

/-- The disc bounded by the curve `j` and pushed down misses the curve `j + 2`. -/
theorem borromeanCap_notMem_range_add_two (j : Fin 3) {c : ℝ} (hc : c < 0)
    (z : closedBall (0 : ℂ) 1) :
    borromeanCap j hc.ne z ∉ Set.range (borromeanRings (j + 2)) := by
  rintro ⟨φ, hφ⟩
  obtain ⟨lam, hlam, e⟩ := exists_borromeanCapVec_eq_mul _ hφ
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  fin_cases j
  · simp [borromeanCapVec, borromeanCurve, -mul_eq_zero, -zero_eq_mul] at e0 e2 e3
    exact false_of_borromeanCap_neg hc hlam e0 e2 e3
  · simp [borromeanCapVec, borromeanCurve, -mul_eq_zero, -zero_eq_mul] at e1 e0 e3
    exact false_of_borromeanCap_neg hc hlam e1 e0 e3
  · simp [borromeanCapVec, borromeanCurve, -mul_eq_zero, -zero_eq_mul] at e2 e1 e3
    exact false_of_borromeanCap_neg hc hlam e2 e1 e3

end Knot
