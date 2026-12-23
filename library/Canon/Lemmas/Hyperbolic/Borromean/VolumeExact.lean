/-
The exact volume of the chamber of the right-angled reflection group and of the orbit space of
its subgroup of index eight.
-/
import Canon.Lemmas.Hyperbolic.Borromean.Orbit
import Canon.Lemmas.Hyperbolic.PicardVolumeExact
import Canon.Lemmas.Hyperbolic.Rigidity.ConjVolume
import Canon.Lemmas.MeasureTheory.DisjointTranslates
import Canon.Lemmas.Topology.ProperlyDiscontinuous

/-!
# The exact volume of the chamber and of the Borromean orbit space

The chamber of `Canon/Lemmas/Hyperbolic/Borromean/Group.lean` has hyperbolic volume `2 Λ(π/4)`,
where `Λ` is the Lobachevsky function, and every complete hyperbolic structure whose group is
`Hyperbolic.Borromean.group` has volume `16 Λ(π/4) = 7.327…`.

The diagonal `Re z + Im z = 1` cuts the unit square into two triangles.  Over the triangle with
vertices `0`, `1`, `i` the floor of the chamber is the unit hemisphere centred at `0`, and over
the other triangle it is the unit hemisphere centred at `1 + i`; the half turn
`z ↦ 1 + i - z` exchanges the two parts.  The part over the first triangle has volume the
integral of `1 / (2 (1 - |w|²))` over the triangle.  In polar coordinates the triangle is
`0 < θ < π/2`, `r < 1 / (cos θ + sin θ)`, and the radial integral is
`-(1/4) log (1 - 1 / (cos θ + sin θ)²) = -(1/4) (log |2 sin 2θ| - 2 log |2 sin (θ + π/4)|)`,
whose integral over `[0, π/2]` is `Λ(π/4)`.

Eight copies of the chamber, one for each sign vector, meet every orbit of the group, and the
eight copies of the open chamber are pairwise disjoint and disjoint from their translates under
the nontrivial elements of the group; the open chamber has the volume of the chamber.
-/

open MeasureTheory Set intervalIntegral
open scoped ENNReal Real Interval

noncomputable section

namespace Hyperbolic

namespace Borromean

open UpperHalfSpace TetrahedronAux

/-! ### The angular density -/

/-- The angular density of the volume of the part of the chamber over the triangle with vertices
`0`, `1`, `i`: for `0 < θ < π/2` it is the integral of `r / (2 (1 - r²))` along the ray of
direction `θ` inside the triangle. -/
def triangleDensity (θ : ℝ) : ℝ :=
  -(1 / 4) * (Real.log |2 * Real.sin (2 * θ)| - 2 * Real.log |2 * Real.sin (θ + π / 4)|)

/-- The angular density is integrable on every interval. -/
theorem intervalIntegrable_triangleDensity (a b : ℝ) :
    IntervalIntegrable triangleDensity volume a b := by
  have h1 : IntervalIntegrable (fun θ : ℝ => Real.log |2 * Real.sin (2 * θ)|) volume a b := by
    have h := (intervalIntegrable_log_abs_two_mul_sin (2 * a) (2 * b)).comp_mul_left (c := 2)
    simpa using h
  have h2 : IntervalIntegrable (fun θ : ℝ => Real.log |2 * Real.sin (θ + π / 4)|) volume a b := by
    have h := (intervalIntegrable_log_abs_two_mul_sin (a + π / 4) (b + π / 4)).comp_add_right
      (π / 4)
    simpa using h
  exact (h1.sub (h2.const_mul 2)).const_mul _

/-- The angular density integrates to `Λ(π/4)` over a quarter turn. -/
theorem integral_triangleDensity :
    ∫ θ in (0 : ℝ)..π / 2, triangleDensity θ = lobachevsky (π / 4) := by
  have h1 : IntervalIntegrable (fun θ : ℝ => Real.log |2 * Real.sin (2 * θ)|) volume 0
      (π / 2) := by
    have h := (intervalIntegrable_log_abs_two_mul_sin (2 * 0) (2 * (π / 2))).comp_mul_left
      (c := 2)
    simpa using h
  have h2 : IntervalIntegrable (fun θ : ℝ => Real.log |2 * Real.sin (θ + π / 4)|) volume 0
      (π / 2) := by
    have h := (intervalIntegrable_log_abs_two_mul_sin (0 + π / 4)
      (π / 2 + π / 4)).comp_add_right (π / 4)
    simpa using h
  have e1 : ∫ θ in (0 : ℝ)..π / 2, Real.log |2 * Real.sin (2 * θ)| = 0 := by
    have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := π / 2)
      (fun u : ℝ => Real.log |2 * Real.sin u|) (c := 2) (by norm_num)
    rw [h, integral_log_abs_two_mul_sin_eq_sub]
    have e : (2 : ℝ) * (π / 2) = π := by ring
    rw [mul_zero, e, lobachevsky_zero, lobachevsky_pi]
    simp
  have e2 : ∫ θ in (0 : ℝ)..π / 2, Real.log |2 * Real.sin (θ + π / 4)| =
      2 * lobachevsky (π / 4) := by
    have h := integral_comp_add_right (a := 0) (b := π / 2)
      (fun u : ℝ => Real.log |2 * Real.sin u|) (π / 4)
    rw [h, integral_log_abs_two_mul_sin_eq_sub, zero_add]
    have e : π / 2 + π / 4 = 3 * π / 4 := by ring
    rw [e, lobachevsky_three_mul_pi_div_four]
    ring
  have e3 : (fun θ : ℝ => triangleDensity θ) = fun θ : ℝ =>
      -(1 / 4) * (Real.log |2 * Real.sin (2 * θ)| - 2 * Real.log |2 * Real.sin (θ + π / 4)|) :=
    rfl
  rw [e3, intervalIntegral.integral_const_mul, integral_sub h1 (h2.const_mul 2),
    intervalIntegral.integral_const_mul, e1, e2]
  ring

/-- For `0 < θ < π/2` the number `1 / (cos θ + sin θ)` lies in `(0, 1)`, and the angular density
is `-(1/4) log (1 - 1 / (cos θ + sin θ)²)`. -/
theorem triangleDensity_eq {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2) :
    0 < 1 / (Real.cos θ + Real.sin θ) ∧ 1 / (Real.cos θ + Real.sin θ) < 1 ∧
      triangleDensity θ = -(1 / 4) * Real.log (1 - (1 / (Real.cos θ + Real.sin θ)) ^ 2) := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hsum : 1 < Real.cos θ + Real.sin θ := by
    have := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hsq : (Real.cos θ + Real.sin θ) ^ 2 = 1 + Real.sin (2 * θ) := by
    rw [Real.sin_two_mul]
    linear_combination Real.sin_sq_add_cos_sq θ
  have hs2 : 0 < Real.sin (2 * θ) := by
    rw [Real.sin_two_mul]
    positivity
  have hs4 : Real.sin (θ + π / 4) = (Real.cos θ + Real.sin θ) * (√2 / 2) := by
    rw [Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
    ring
  have hs4pos : 0 < Real.sin (θ + π / 4) := by
    rw [hs4]
    positivity
  refine ⟨by positivity, by rw [div_lt_one (by linarith)]; exact hsum, ?_⟩
  have e1 : 1 - (1 / (Real.cos θ + Real.sin θ)) ^ 2 =
      2 * Real.sin (2 * θ) / (2 * Real.sin (θ + π / 4)) ^ 2 := by
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 : (2 * Real.sin (θ + π / 4)) ^ 2 = 2 * (1 + Real.sin (2 * θ)) := by
      rw [hs4, ← hsq]
      linear_combination (Real.cos θ + Real.sin θ) ^ 2 * h2
    rw [h3, div_pow, one_pow, hsq]
    field_simp
    ring
  rw [e1, Real.log_div (by positivity) (by positivity), Real.log_pow, triangleDensity,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.sin (2 * θ)),
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.sin (θ + π / 4))]
  push_cast
  ring

/-- The angular density is nonnegative for `0 < θ < π/2`. -/
theorem triangleDensity_nonneg {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2) : 0 ≤ triangleDensity θ := by
  obtain ⟨hR0, hR1, e⟩ := triangleDensity_eq h0 h1
  have h2 : (1 / (Real.cos θ + Real.sin θ)) ^ 2 < 1 := by nlinarith
  have h3 : 0 < (1 / (Real.cos θ + Real.sin θ)) ^ 2 := by positivity
  have := Real.log_nonpos (x := 1 - (1 / (Real.cos θ + Real.sin θ)) ^ 2) (by linarith)
    (by linarith)
  rw [e]
  nlinarith

/-! ### The integral over the triangle -/

/-- The triangle of the complex plane with vertices `0`, `1`, `i`, without its side from `1` to
`i`. -/
def triangle : Set ℂ :=
  {w | 0 ≤ w.re ∧ 0 ≤ w.im ∧ w.re + w.im < 1}

/-- The triangle is a measurable set. -/
theorem measurableSet_triangle : MeasurableSet triangle := by
  have h1 : MeasurableSet {w : ℂ | 0 ≤ w.re} :=
    (isClosed_le continuous_const Complex.continuous_re).measurableSet
  have h2 : MeasurableSet {w : ℂ | 0 ≤ w.im} :=
    (isClosed_le continuous_const Complex.continuous_im).measurableSet
  have h3 : MeasurableSet {w : ℂ | w.re + w.im < 1} :=
    (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const).measurableSet
  exact h1.inter (h2.inter h3)

/-- A point of the triangle has absolute value less than `1`. -/
theorem normSq_lt_one_of_mem_triangle {w : ℂ} (hw : w ∈ triangle) : Complex.normSq w < 1 := by
  obtain ⟨h1, h2, h3⟩ := hw
  rw [Complex.normSq_apply]
  nlinarith

/-- The real and imaginary parts of a point in polar coordinates. -/
theorem polar_re_im (r θ : ℝ) :
    ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)).re = r * Real.cos θ ∧
      ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)).im = r * Real.sin θ := by
  constructor <;>
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul,
    sub_zero, add_zero, zero_add]

/-- A point with polar coordinates `(r, θ)`, `r > 0` and `0 < θ < π/2`, lies in the triangle
exactly when `r < 1 / (cos θ + sin θ)`. -/
theorem polar_mem_triangle_iff {r : ℝ} (hr : 0 < r) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2) :
    (r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I) ∈ triangle ↔
      r < 1 / (Real.cos θ + Real.sin θ) := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  obtain ⟨hre, him⟩ := polar_re_im r θ
  rw [lt_div_iff₀ (by positivity)]
  show (0 ≤ _ ∧ 0 ≤ _ ∧ _ < 1) ↔ _
  rw [hre, him]
  constructor
  · rintro ⟨-, -, h⟩
    linarith
  · intro h
    exact ⟨by positivity, by positivity, by linarith⟩

/-- A point with polar coordinates `(r, θ)`, `r > 0`, is not in the triangle when `sin θ < 0`
or `cos θ < 0`. -/
theorem polar_notMem_triangle {r : ℝ} (hr : 0 < r) {θ : ℝ}
    (hθ : Real.sin θ < 0 ∨ Real.cos θ < 0) :
    (r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I) ∉ triangle := by
  obtain ⟨hre, him⟩ := polar_re_im r θ
  rintro ⟨h1, h2, -⟩
  rw [hre] at h1
  rw [him] at h2
  rcases hθ with h | h <;> nlinarith

/-- The radial integral of the density over the part of the ray of direction `θ` inside the
triangle, for `0 < θ < π/2`. -/
theorem lintegral_ray_triangle {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * triangle.indicator
        (fun z : ℂ => ENNReal.ofReal (1 / (2 * (1 - Complex.normSq z))))
        ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) =
      ENNReal.ofReal (triangleDensity θ) := by
  obtain ⟨hR0, hR1, e⟩ := triangleDensity_eq h0 h1
  set R : ℝ := 1 / (Real.cos θ + Real.sin θ) with hR
  have hcongr : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal r * triangle.indicator
        (fun z : ℂ => ENNReal.ofReal (1 / (2 * (1 - Complex.normSq z))))
        ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) =
      (Ioo 0 R).indicator (fun r : ℝ => ENNReal.ofReal (r / (2 * (1 - r ^ 2)))) r := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    by_cases hrR : r < R
    · rw [indicator_of_mem ((polar_mem_triangle_iff hr0 h0 h1).2 hrR),
        indicator_of_mem (show r ∈ Ioo 0 R from ⟨hr0, hrR⟩), normSq_polar,
        ← ENNReal.ofReal_mul hr0.le]
      congr 1
      ring
    · rw [indicator_of_notMem (fun h => hrR ((polar_mem_triangle_iff hr0 h0 h1).1 h)),
        indicator_of_notMem (fun h : r ∈ Ioo 0 R => hrR h.2), mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, setLIntegral_indicator measurableSet_Ioo,
    inter_eq_left.2 Ioo_subset_Ioi_self, restrict_Ioo_eq_restrict_Ioc,
    lintegral_Ioc_div_one_sub_sq hR0.le hR1, e]

/-- The radial integral of the density over the part of the ray of direction `θ` inside the
triangle vanishes when `sin θ < 0` or `cos θ < 0`: the ray does not meet the triangle. -/
theorem lintegral_ray_triangle_of_neg {θ : ℝ} (hθ : Real.sin θ < 0 ∨ Real.cos θ < 0) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * triangle.indicator
        (fun z : ℂ => ENNReal.ofReal (1 / (2 * (1 - Complex.normSq z))))
        ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) = 0 := by
  have hcongr : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal r * triangle.indicator
        (fun z : ℂ => ENNReal.ofReal (1 / (2 * (1 - Complex.normSq z))))
        ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) = 0 := fun r hr => by
    rw [indicator_of_notMem (polar_notMem_triangle hr hθ), mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_zero]

/-- The integral of `1 / (2 (1 - |w|²))` over the triangle is `Λ(π/4)`. -/
theorem lintegral_triangle :
    ∫⁻ w in triangle, ENNReal.ofReal (1 / (2 * (1 - Complex.normSq w))) =
      ENNReal.ofReal (lobachevsky (π / 4)) := by
  have hpi := Real.pi_pos
  have hsq := measurableSet_triangle
  set G : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (1 / (2 * (1 - Complex.normSq z))) with hG
  have hGm : Measurable G :=
    ENNReal.measurable_ofReal.comp (measurable_const.div
      (measurable_const.mul (measurable_const.sub Complex.continuous_normSq.measurable)))
  have hFm : Measurable (triangle.indicator G) := hGm.indicator hsq
  have hsymm : Measurable fun p : ℝ × ℝ => (Complex.polarCoord.symm p : ℂ) := by
    have : (fun p : ℝ × ℝ => (Complex.polarCoord.symm p : ℂ)) =
        fun p => (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) := by
      funext p
      exact Complex.polarCoord_symm_apply p
    rw [this]
    fun_prop
  have hKm : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 • triangle.indicator G (Complex.polarCoord.symm p) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).smul (hFm.comp hsymm)
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [← lintegral_indicator hsq, ← Complex.lintegral_comp_polarCoord_symm,
    htarget, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_symm _ hKm.aemeasurable]
  have hne : ∀ᵐ θ : ℝ, θ ≠ 0 ∧ θ ≠ π / 2 := by
    have h := (Set.countable_insert.2 (Set.countable_singleton (π / 2))).ae_notMem
      (volume : Measure ℝ) (s := {0, π / 2})
    filter_upwards [h] with θ hθ
    exact ⟨fun h0 => hθ (by rw [h0]; exact mem_insert _ _),
      fun h1 => hθ (by rw [h1]; exact mem_insert_of_mem _ rfl)⟩
  have hae : ∀ᵐ θ ∂(volume.restrict (Ioo (-π) π)),
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r • triangle.indicator G
        (Complex.polarCoord.symm (r, θ))) =
      (Ioo (0 : ℝ) (π / 2)).indicator (fun θ => ENNReal.ofReal (triangleDensity θ)) θ := by
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Ioo] with θ hθ hmem
    have e : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r • triangle.indicator G
        (Complex.polarCoord.symm (r, θ))) =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * triangle.indicator G
          ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) := by
      refine lintegral_congr fun r => ?_
      rw [Complex.polarCoord_symm_apply, smul_eq_mul]
    rw [e]
    by_cases h0 : 0 < θ
    · by_cases h1 : θ < π / 2
      · rw [indicator_of_mem (show θ ∈ Ioo 0 (π / 2) from ⟨h0, h1⟩)]
        exact lintegral_ray_triangle h0 h1
      · rw [indicator_of_notMem (fun h : θ ∈ Ioo 0 (π / 2) => h1 h.2)]
        have h2 : π / 2 < θ := lt_of_le_of_ne (not_lt.1 h1) (Ne.symm hθ.2)
        exact lintegral_ray_triangle_of_neg
          (Or.inr (Real.cos_neg_of_pi_div_two_lt_of_lt h2 (by linarith [hmem.2])))
    · rw [indicator_of_notMem (fun h : θ ∈ Ioo 0 (π / 2) => h0 h.1)]
      have h2 : θ < 0 := lt_of_le_of_ne (not_lt.1 h0) hθ.1
      exact lintegral_ray_triangle_of_neg (Or.inl (Real.sin_neg_of_neg_of_neg_pi_lt h2 hmem.1))
  have hint : IntegrableOn triangleDensity (Ioo 0 (π / 2)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).1
      (intervalIntegrable_triangleDensity 0 (π / 2))
  have hset : Ioo (0 : ℝ) (π / 2) ∩ Ioo (-π) π = Ioo 0 (π / 2) := by
    ext θ
    simp only [mem_inter_iff, mem_Ioo]
    exact ⟨fun h => h.1, fun h => ⟨h, by linarith [h.1], by linarith [h.2]⟩⟩
  rw [lintegral_congr_ae hae, setLIntegral_indicator measurableSet_Ioo,
    hset, ← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioo).2
      (Filter.Eventually.of_forall fun θ hθ => triangleDensity_nonneg hθ.1 hθ.2)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity),
    integral_triangleDensity]

/-! ### The volume of the chamber and of the open chamber -/

/-- The part of the chamber over the triangle with vertices `0`, `1`, `i`: the points over the
triangle and outside the open unit half-ball centred at `0`. -/
def lowerPart : Set UpperHalfSpace :=
  {p | p.z ∈ triangle ∧ √(1 - Complex.normSq p.z) ≤ p.t}

/-- The part of the chamber over the triangle with vertices `1 + i`, `i`, `1`: the points over
the image of the triangle under the half turn `z ↦ 1 + i - z` and outside the open unit
half-ball centred at `1 + i`. -/
def upperPart : Set UpperHalfSpace :=
  {p | p.z ∈ {w : ℂ | 1 + Complex.I - w ∈ triangle} ∧
    √(1 - Complex.normSq (p.z - (1 + Complex.I))) ≤ p.t}

/-- The part of the chamber over the triangle with vertices `0`, `1`, `i` has volume
`Λ(π/4)`. -/
theorem volume_lowerPart : volume lowerPart = ENNReal.ofReal (lobachevsky (π / 4)) := by
  have hm : Measurable fun w : ℂ => √(1 - Complex.normSq w) :=
    (measurable_const.sub Complex.continuous_normSq.measurable).sqrt
  rw [lowerPart, volume_setOf_mem_and_le measurableSet_triangle hm
    fun w hw => Real.sqrt_pos.2 (by linarith [normSq_lt_one_of_mem_triangle hw]),
    ← lintegral_triangle]
  refine setLIntegral_congr_fun measurableSet_triangle fun w hw => ?_
  rw [Real.sq_sqrt (by linarith [normSq_lt_one_of_mem_triangle hw])]

/-- The part of the chamber over the triangle with vertices `1 + i`, `i`, `1` has volume
`Λ(π/4)`. -/
theorem volume_upperPart : volume upperPart = ENNReal.ofReal (lobachevsky (π / 4)) := by
  have hsub : Measurable fun w : ℂ => 1 + Complex.I - w := measurable_const.sub measurable_id
  have hA : MeasurableSet {w : ℂ | 1 + Complex.I - w ∈ triangle} := hsub measurableSet_triangle
  have hm : Measurable fun w : ℂ => √(1 - Complex.normSq (w - (1 + Complex.I))) :=
    (measurable_const.sub
      (Complex.continuous_normSq.measurable.comp (measurable_id.sub measurable_const))).sqrt
  have hlt : ∀ w ∈ {w : ℂ | 1 + Complex.I - w ∈ triangle},
      Complex.normSq (w - (1 + Complex.I)) < 1 := fun w hw => by
    have := normSq_lt_one_of_mem_triangle hw
    rwa [← Complex.normSq_neg, neg_sub]
  rw [upperPart, volume_setOf_mem_and_le hA hm fun w hw => Real.sqrt_pos.2 (by linarith [hlt w hw]),
    ← lintegral_triangle, ← lintegral_indicator hA, ← lintegral_indicator measurableSet_triangle]
  refine Eq.trans (lintegral_congr fun w => ?_) (lintegral_sub_left_eq_self
    (triangle.indicator fun w : ℂ => ENNReal.ofReal (1 / (2 * (1 - Complex.normSq w))))
    (1 + Complex.I))
  by_cases hw : 1 + Complex.I - w ∈ triangle
  · rw [indicator_of_mem (show w ∈ {w : ℂ | 1 + Complex.I - w ∈ triangle} from hw),
      indicator_of_mem hw, Real.sq_sqrt (by linarith [hlt w hw]), ← Complex.normSq_neg, neg_sub]
  · rw [indicator_of_notMem (show w ∉ {w : ℂ | 1 + Complex.I - w ∈ triangle} from hw),
      indicator_of_notMem hw]

/-- The diagonal `Re w + Im w = 1` of the complex plane has area zero. -/
theorem volume_setOf_re_add_im_eq_one : volume {w : ℂ | w.re + w.im = 1} = 0 := by
  have hm : MeasurableSet {q : ℝ × ℝ | q.1 + q.2 = 1} :=
    measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const
  have h : {w : ℂ | w.re + w.im = 1} =
      Complex.measurableEquivRealProd ⁻¹' {q : ℝ × ℝ | q.1 + q.2 = 1} := by
    ext w
    simp
  rw [h, Complex.volume_preserving_equiv_real_prod.measure_preimage hm.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.measure_prod_null hm]
  refine Filter.Eventually.of_forall fun x => ?_
  have e : Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 + q.2 = 1} = {1 - x} := by
    ext y
    simp only [mem_preimage, mem_singleton_iff]
    constructor <;> intro h <;> [(have h' : x + y = 1 := h; linarith); (show x + y = 1; linarith)]
  show volume (Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 + q.2 = 1}) = 0
  rw [e]
  exact Real.volume_singleton

/-- **The volume of the chamber.**  The chamber of the right-angled reflection group has
hyperbolic volume `2 Λ(π/4)`. -/
theorem volume_chamber : volume chamber = ENNReal.ofReal (2 * lobachevsky (π / 4)) := by
  have hL : 0 ≤ lobachevsky (π / 4) := by linarith [lobachevsky_pi_div_four_bounds.1]
  have hm0 : Measurable fun w : ℂ => √(1 - Complex.normSq w) :=
    (measurable_const.sub Complex.continuous_normSq.measurable).sqrt
  have hm1 : Measurable fun w : ℂ => √(1 - Complex.normSq (w - (1 + Complex.I))) :=
    (measurable_const.sub
      (Complex.continuous_normSq.measurable.comp (measurable_id.sub measurable_const))).sqrt
  have hsubm : Measurable fun w : ℂ => 1 + Complex.I - w := measurable_const.sub measurable_id
  have hlm : MeasurableSet lowerPart := measurableSet_setOf_mem_and_le measurableSet_triangle hm0
  have hum : MeasurableSet upperPart :=
    measurableSet_setOf_mem_and_le (hsubm measurableSet_triangle) hm1
  have hdisj : Disjoint lowerPart upperPart := by
    rw [Set.disjoint_left]
    rintro p ⟨⟨-, -, h1⟩, -⟩ ⟨⟨-, -, h2⟩, -⟩
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, Complex.I_re, Complex.I_im] at h2
    linarith
  have hsub1 : lowerPart ∪ upperPart ⊆ chamber := by
    rintro p (⟨⟨h1, h2, h3⟩, h4⟩ | ⟨⟨h1, h2, h3⟩, h4⟩)
    · have hn : Complex.normSq p.z < 1 := normSq_lt_one_of_mem_triangle ⟨h1, h2, h3⟩
      rw [Real.sqrt_le_left p.t_pos.le] at h4
      refine ⟨h1, by linarith, h2, by linarith, by linarith, ?_⟩
      rw [Complex.normSq_apply] at h4 ⊢
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re,
        Complex.one_im, Complex.I_re, Complex.I_im]
      nlinarith
    · have hn : Complex.normSq (p.z - (1 + Complex.I)) < 1 := by
        have := normSq_lt_one_of_mem_triangle ⟨h1, h2, h3⟩
        rwa [← Complex.normSq_neg, neg_sub]
      rw [Real.sqrt_le_left p.t_pos.le] at h4
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re,
        Complex.one_im, Complex.I_re, Complex.I_im] at h1 h2 h3
      refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, by linarith⟩
      rw [Complex.normSq_apply] at h4 ⊢
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re,
        Complex.one_im, Complex.I_re, Complex.I_im] at h4
      nlinarith
  have hsub2 : chamber ⊆ lowerPart ∪ upperPart ∪
      {p : UpperHalfSpace | p.z ∈ {w : ℂ | w.re + w.im = 1}} := by
    rintro p ⟨hx0, hx1, hy0, hy1, h0, h1⟩
    rcases lt_trichotomy (p.z.re + p.z.im) 1 with h | h | h
    · refine Or.inl (Or.inl ⟨⟨hx0, hy0, h⟩, ?_⟩)
      rw [Real.sqrt_le_left p.t_pos.le]
      linarith
    · exact Or.inr h
    · refine Or.inl (Or.inr ⟨?_, ?_⟩)
      · show 0 ≤ (1 + Complex.I - p.z).re ∧ 0 ≤ (1 + Complex.I - p.z).im ∧
          (1 + Complex.I - p.z).re + (1 + Complex.I - p.z).im < 1
        simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
        exact ⟨by linarith, by linarith, by linarith⟩
      · rw [Real.sqrt_le_left p.t_pos.le]
        linarith
  have e : volume (lowerPart ∪ upperPart) = ENNReal.ofReal (2 * lobachevsky (π / 4)) := by
    rw [measure_union hdisj hum, volume_lowerPart, volume_upperPart, ← ENNReal.ofReal_add hL hL]
    congr 1
    ring
  refine le_antisymm ?_ (e ▸ measure_mono hsub1)
  refine (measure_mono hsub2).trans ((measure_union_le _ _).trans ?_)
  rw [volume_setOf_z_mem_eq_zero volume_setOf_re_add_im_eq_one, add_zero, e]

/-- The open chamber: the points over the open unit square that lie outside the closed unit
half-balls centred at `0` and at `1 + i`. -/
def openChamber : Set UpperHalfSpace :=
  {p | 0 < p.z.re ∧ p.z.re < 1 ∧ 0 < p.z.im ∧ p.z.im < 1 ∧ 1 < Complex.normSq p.z + p.t ^ 2 ∧
    1 < Complex.normSq (p.z - (1 + Complex.I)) + p.t ^ 2}

/-- The open chamber is contained in the chamber. -/
theorem openChamber_subset_chamber : openChamber ⊆ chamber := by
  rintro p ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨h1.le, h2.le, h3.le, h4.le, h5.le, h6.le⟩

/-- The open chamber is an open set. -/
theorem isOpen_openChamber : IsOpen openChamber := by
  have hz : Continuous fun p : UpperHalfSpace => p.z := continuous_fst.comp continuous_coords
  have ht : Continuous fun p : UpperHalfSpace => p.t := continuous_snd.comp continuous_coords
  have hre : Continuous fun p : UpperHalfSpace => p.z.re := Complex.continuous_re.comp hz
  have him : Continuous fun p : UpperHalfSpace => p.z.im := Complex.continuous_im.comp hz
  have h0 : Continuous fun p : UpperHalfSpace => Complex.normSq p.z + p.t ^ 2 :=
    (Complex.continuous_normSq.comp hz).add (ht.pow 2)
  have h1 : Continuous fun p : UpperHalfSpace =>
      Complex.normSq (p.z - (1 + Complex.I)) + p.t ^ 2 :=
    (Complex.continuous_normSq.comp (hz.sub continuous_const)).add (ht.pow 2)
  exact (isOpen_lt continuous_const hre).inter ((isOpen_lt hre continuous_const).inter
    ((isOpen_lt continuous_const him).inter ((isOpen_lt him continuous_const).inter
      ((isOpen_lt continuous_const h0).inter (isOpen_lt continuous_const h1)))))

/-- A point of the open chamber lies on none of the six planes. -/
theorem notMem_wall_of_mem_openChamber {p : UpperHalfSpace} (hp : p ∈ openChamber) (i : Fin 3) :
    p ∉ wall i := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  rintro ⟨f, -, hf⟩
  fin_cases f
  · exact h1.ne' hf
  · exact h2.ne hf
  · exact h3.ne' hf
  · exact h4.ne hf
  · exact h5.ne' hf
  · exact h6.ne' hf

/-- The open chamber has the hyperbolic volume of the chamber, `2 Λ(π/4)`: the two sets differ
by parts of four vertical planes and of two hemispheres. -/
theorem volume_openChamber : volume openChamber = ENNReal.ofReal (2 * lobachevsky (π / 4)) := by
  rw [← volume_chamber]
  set N : Set ℂ := {w | w.re = 0} ∪ {w | w.re = 1} ∪ {w | w.im = 0} ∪ {w | w.im = 1} with hN
  have hN0 : volume N = 0 := by
    refine measure_union_null (measure_union_null (measure_union_null ?_ ?_) ?_) ?_
    · exact Picard.volume_setOf_re_eq _
    · exact Picard.volume_setOf_re_eq _
    · exact Picard.volume_setOf_im_eq _
    · exact Picard.volume_setOf_im_eq _
  have hm0 : Measurable fun w : ℂ => √(1 - Complex.normSq w) :=
    (measurable_const.sub Complex.continuous_normSq.measurable).sqrt
  have hm1 : Measurable fun w : ℂ => √(1 - Complex.normSq (w - (1 + Complex.I))) :=
    (measurable_const.sub
      (Complex.continuous_normSq.measurable.comp (measurable_id.sub measurable_const))).sqrt
  have hsub2 : chamber ⊆ openChamber ∪ {p : UpperHalfSpace | p.z ∈ N} ∪
      {p : UpperHalfSpace | p.t = √(1 - Complex.normSq p.z)} ∪
      {p : UpperHalfSpace | p.t = √(1 - Complex.normSq (p.z - (1 + Complex.I)))} := by
    rintro p ⟨hx0, hx1, hy0, hy1, h0, h1⟩
    by_cases hz : p.z ∈ N
    · exact Or.inl (Or.inl (Or.inr hz))
    · have hz' : p.z.re ≠ 0 ∧ p.z.re ≠ 1 ∧ p.z.im ≠ 0 ∧ p.z.im ≠ 1 := by
        refine ⟨fun h => hz ?_, fun h => hz ?_, fun h => hz ?_, fun h => hz ?_⟩
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      obtain ⟨n1, n2, n3, n4⟩ := hz'
      rcases h0.lt_or_eq with h5 | h5
      · rcases h1.lt_or_eq with h6 | h6
        · exact Or.inl (Or.inl (Or.inl ⟨lt_of_le_of_ne hx0 (Ne.symm n1), lt_of_le_of_ne hx1 n2,
            lt_of_le_of_ne hy0 (Ne.symm n3), lt_of_le_of_ne hy1 n4, h5, h6⟩))
        · refine Or.inr ?_
          show p.t = √(1 - Complex.normSq (p.z - (1 + Complex.I)))
          have e : 1 - Complex.normSq (p.z - (1 + Complex.I)) = p.t ^ 2 := by linarith
          rw [e, Real.sqrt_sq p.t_pos.le]
      · refine Or.inl (Or.inr ?_)
        show p.t = √(1 - Complex.normSq p.z)
        have e : 1 - Complex.normSq p.z = p.t ^ 2 := by linarith
        rw [e, Real.sqrt_sq p.t_pos.le]
  refine le_antisymm (measure_mono openChamber_subset_chamber) ?_
  refine (measure_mono hsub2).trans ((measure_union_le _ _).trans ?_)
  rw [Picard.volume_setOf_t_eq hm1, add_zero]
  refine (measure_union_le _ _).trans ?_
  rw [Picard.volume_setOf_t_eq hm0, add_zero]
  refine (measure_union_le _ _).trans ?_
  rw [volume_setOf_z_mem_eq_zero hN0, add_zero]

/-! ### The volume of the orbit space -/

/-- Every vector of three signs is the sign vector of an element of the labelled group: a
product of reflections in planes of the colours at which the vector is `-1`. -/
theorem exists_mem_labelled_sign_eq (ε : Fin 3 → ℤˣ) : ∃ x ∈ labelled, x.2 = ε := by
  have key : ∀ i : Fin 3, ∃ z ∈ labelled, z.2 = if ε i = 1 then 1 else sign i := by
    intro i
    by_cases hi : ε i = 1
    · exact ⟨1, labelled.one_mem, by rw [if_pos hi]; rfl⟩
    · have hf : ∃ f, colour f = i := by
        fin_cases i
        · exact ⟨4, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨0, rfl⟩
      obtain ⟨f, hf⟩ := hf
      exact ⟨(refl f, sign (colour f)), Subgroup.subset_closure ⟨f, rfl⟩, by rw [if_neg hi, hf]⟩
  obtain ⟨z0, hz0, hs0⟩ := key 0
  obtain ⟨z1, hz1, hs1⟩ := key 1
  obtain ⟨z2, hz2, hs2⟩ := key 2
  refine ⟨z0 * z1 * z2, labelled.mul_mem (labelled.mul_mem hz0 hz1) hz2, ?_⟩
  change z0.2 * z1.2 * z2.2 = ε
  rw [hs0, hs1, hs2]
  funext i
  rcases Int.units_eq_one_or (ε 0) with h0 | h0 <;>
    rcases Int.units_eq_one_or (ε 1) with h1 | h1 <;>
    rcases Int.units_eq_one_or (ε 2) with h2 | h2 <;>
    fin_cases i <;> simp [sign, h0, h1, h2]

/-- If an element `x` of the labelled group carries a point of the open chamber to a point of
the open chamber, then its sign vector is trivial and its isometry is the identity. -/
theorem eq_one_of_mem_labelled_of_mem_openChamber
    {x : (UpperHalfSpace ≃ᵢ UpperHalfSpace) × (Fin 3 → ℤˣ)} (hx : x ∈ labelled)
    {p : UpperHalfSpace} (hp : p ∈ openChamber) (hxp : x.1 p ∈ openChamber) :
    x.2 = 1 ∧ x.1 = 1 := by
  obtain ⟨-, h2, h3⟩ := apply_eq_self_of_mem_labelled hx (openChamber_subset_chamber hp)
    (openChamber_subset_chamber hxp)
  have h4 : x.2 = 1 := by
    funext i
    rcases Int.units_eq_one_or (x.2 i) with h | h
    · exact h
    · exact absurd (h2 i h) (notMem_wall_of_mem_openChamber hp i)
  exact ⟨h4, h3 h4⟩

/-- **The covolume of the Borromean group.**  The supremum of the hyperbolic volumes of the
measurable sets that are disjoint from their translates under the nontrivial elements of the
group `Hyperbolic.Borromean.group` is `16 Λ(π/4)`: eight copies of the chamber, of volume
`2 Λ(π/4)` each, meet every orbit, and the eight copies of the open chamber form such a set. -/
theorem iSup_volume_group :
    (⨆ B ∈ {B : Set UpperHalfSpace | MeasurableSet B ∧
        ∀ g ∈ group, g ≠ 1 → Disjoint (g '' B) B}, volume B) =
      ENNReal.ofReal (16 * lobachevsky (π / 4)) := by
  choose rep hrep hsign using exists_mem_labelled_sign_eq
  have hcard : Fintype.card (Fin 3 → ℤˣ) = 8 := by
    rw [Fintype.card_fun, Fintype.card_units_int, Fintype.card_fin]
    norm_num
  have h8 : (8 : ℝ≥0∞) * ENNReal.ofReal (2 * lobachevsky (π / 4)) =
      ENNReal.ofReal (16 * lobachevsky (π / 4)) := by
    rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hmem : ∀ {x y : (UpperHalfSpace ≃ᵢ UpperHalfSpace) × (Fin 3 → ℤˣ)}, x ∈ labelled →
      y ∈ labelled → x.2 * y.2 = 1 → x.1 * y.1 ∈ group := fun {x y} hx hy h => by
    have hxy := labelled.mul_mem hx hy
    have e : x * y = (x.1 * y.1, 1) := Prod.ext rfl h
    rw [e] at hxy
    exact hxy
  refine le_antisymm (iSup₂_le fun B hB => ?_) ?_
  · have hfin : ∀ (c : UpperHalfSpace) (r : ℝ), {g : group |
        ((fun p => g • p) '' Metric.closedBall c r ∩ Metric.closedBall c r).Nonempty}.Finite :=
      fun c r => ((finite_group_closedBall_inter c r).preimage
        Subtype.val_injective.injOn).subset fun g hg => ⟨g.2, hg⟩
    have : Countable group :=
      have : Nonempty UpperHalfSpace := ⟨UpperHalfSpace.mk 0 1 one_pos⟩
      countable_of_finite_closedBall hfin
    have : MeasurableConstSMul group UpperHalfSpace := ⟨fun g => g.1.continuous.measurable⟩
    have : SMulInvariantMeasure group UpperHalfSpace (volume : Measure UpperHalfSpace) :=
      ⟨fun g _ hs => (measurePreserving_isometryEquiv g.1).measure_preimage hs.nullMeasurableSet⟩
    have hFm : MeasurableSet (⋃ ε, (rep ε).1 ⁻¹' chamber) :=
      MeasurableSet.iUnion fun ε => (rep ε).1.continuous.measurable measurableSet_chamber
    have hcov : ∀ p : UpperHalfSpace, ∃ g : group, g • p ∈ ⋃ ε, (rep ε).1 ⁻¹' chamber := by
      intro p
      obtain ⟨x, hx, hxp⟩ := exists_mem_labelled_apply_mem_chamber p
      refine ⟨⟨(rep x.2).1⁻¹ * x.1, hmem (labelled.inv_mem (hrep _)) hx ?_⟩, ?_⟩
      · change (rep x.2).2⁻¹ * x.2 = 1
        rw [hsign, inv_mul_cancel]
      · refine Set.mem_iUnion.2 ⟨x.2, ?_⟩
        change (rep x.2).1 ((rep x.2).1⁻¹ (x.1 p)) ∈ chamber
        rw [IsometryEquiv.apply_inv_self]
        exact hxp
    calc volume B ≤ volume (⋃ ε, (rep ε).1 ⁻¹' chamber) :=
          measure_le_of_forall_disjoint_of_covers (G := group) hB.1
            (fun g hg => hB.2 g g.2 fun h => hg (Subtype.ext h)) hFm hcov
      _ ≤ ∑ ε, volume ((rep ε).1 ⁻¹' chamber) := measure_iUnion_fintype_le _ _
      _ = ENNReal.ofReal (16 * lobachevsky (π / 4)) := by
          have e : ∀ ε, volume ((rep ε).1 ⁻¹' chamber) =
              ENNReal.ofReal (2 * lobachevsky (π / 4)) := fun ε => by
            rw [(measurePreserving_isometryEquiv (rep ε).1).measure_preimage
              measurableSet_chamber.nullMeasurableSet, volume_chamber]
          rw [Finset.sum_congr rfl fun ε _ => e ε, Finset.sum_const, Finset.card_univ, hcard,
            nsmul_eq_mul]
          exact_mod_cast h8
  · have hom : MeasurableSet openChamber := isOpen_openChamber.measurableSet
    have key : ∀ (ε ε' : Fin 3 → ℤˣ) (g : UpperHalfSpace ≃ᵢ UpperHalfSpace), g ∈ group →
        ∀ q : UpperHalfSpace, (rep ε).1 q ∈ openChamber → (rep ε').1 (g q) ∈ openChamber →
        ε = ε' ∧ g = 1 := by
      intro ε ε' g hg q hq hgq
      have hx : rep ε' * (g, 1) * (rep ε)⁻¹ ∈ labelled :=
        labelled.mul_mem (labelled.mul_mem (hrep ε') hg) (labelled.inv_mem (hrep ε))
      have hxp : (rep ε' * (g, 1) * (rep ε)⁻¹).1 ((rep ε).1 q) = (rep ε').1 (g q) := by
        change (rep ε').1 (g ((rep ε).1⁻¹ ((rep ε).1 q))) = _
        rw [IsometryEquiv.inv_apply_self]
      obtain ⟨h1, h2⟩ := eq_one_of_mem_labelled_of_mem_openChamber hx hq (by rw [hxp]; exact hgq)
      have h3 : ε' * ε⁻¹ = 1 := by
        have : (rep ε').2 * 1 * (rep ε).2⁻¹ = 1 := h1
        rwa [hsign, hsign, mul_one] at this
      have h4 : ε = ε' := (mul_inv_eq_one.1 h3).symm
      refine ⟨h4, ?_⟩
      have h5 : (rep ε').1 * g * (rep ε).1⁻¹ = 1 := h2
      rw [← h4] at h5
      have h6 : g = (rep ε).1⁻¹ * ((rep ε).1 * g * (rep ε).1⁻¹) * (rep ε).1 := by group
      rw [h6, h5]
      group
    have hBm : MeasurableSet (⋃ ε, (rep ε).1 ⁻¹' openChamber) :=
      MeasurableSet.iUnion fun ε => (rep ε).1.continuous.measurable hom
    have hdisj : ∀ g ∈ group, g ≠ 1 →
        Disjoint (g '' ⋃ ε, (rep ε).1 ⁻¹' openChamber) (⋃ ε, (rep ε).1 ⁻¹' openChamber) := by
      intro g hg hg1
      rw [Set.disjoint_left]
      rintro _ ⟨q, hq, rfl⟩ hgq
      obtain ⟨ε, hε⟩ := Set.mem_iUnion.1 hq
      obtain ⟨ε', hε'⟩ := Set.mem_iUnion.1 hgq
      exact hg1 (key ε ε' g hg q hε hε').2
    have hpair : Pairwise (Function.onFun Disjoint fun ε => (rep ε).1 ⁻¹' openChamber) := by
      intro ε ε' hne
      rw [Function.onFun, Set.disjoint_left]
      intro q hq hq'
      exact hne (key ε ε' 1 group.one_mem q hq hq').1
    have hvol : volume (⋃ ε, (rep ε).1 ⁻¹' openChamber) =
        ENNReal.ofReal (16 * lobachevsky (π / 4)) := by
      have e : ∀ ε, volume ((rep ε).1 ⁻¹' openChamber) =
          ENNReal.ofReal (2 * lobachevsky (π / 4)) := fun ε => by
        rw [(measurePreserving_isometryEquiv (rep ε).1).measure_preimage hom.nullMeasurableSet,
          volume_openChamber]
      rw [measure_iUnion hpair fun ε => (rep ε).1.continuous.measurable hom, tsum_fintype,
        Finset.sum_congr rfl fun ε _ => e ε, Finset.sum_const, Finset.card_univ, hcard,
        nsmul_eq_mul]
      exact_mod_cast h8
    exact le_iSup₂_of_le _ ⟨hBm, hdisj⟩ hvol.ge

/-- **The volume of the Borromean orbit space.**  Every complete hyperbolic structure whose
group is `Hyperbolic.Borromean.group` has volume `16 Λ(π/4)`. -/
theorem volume_eq_of_Γ_eq_group {X : Type*} [TopologicalSpace X]
    (S : CompleteStructure X) (h : S.Γ = group) :
    S.volume = ENNReal.ofReal (16 * lobachevsky (π / 4)) := by
  rw [CompleteStructure.volume, h]
  exact iSup_volume_group

/-- Every complete hyperbolic structure whose group is conjugate to
`Hyperbolic.Borromean.group` in the group of isometries of hyperbolic space has volume
`16 Λ(π/4)`. -/
theorem volume_eq_of_Γ_eq_map_conj_group {X : Type*} [TopologicalSpace X]
    (S : CompleteStructure X) (h : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (hΓ : S.Γ = group.map (MulAut.conj h).toMonoidHom) :
    S.volume = ENNReal.ofReal (16 * lobachevsky (π / 4)) := by
  rw [CompleteStructure.volume, hΓ, iSup_volume_map_conj]
  exact iSup_volume_group

/-- `7.326 < 16 Λ(π/4) < 7.332`. -/
theorem sixteen_mul_lobachevsky_pi_div_four_bounds :
    7.326 < 16 * lobachevsky (π / 4) ∧ 16 * lobachevsky (π / 4) < 7.332 := by
  obtain ⟨h1, h2⟩ := lobachevsky_pi_div_four_bounds
  constructor
  · linarith
  · linarith

end Borromean

end Hyperbolic
