/-
The volume of the regular ideal tetrahedron.
-/
import Canon.Hyperbolic.UpperHalfSpace
import Canon.Lemmas.Hyperbolic.HalfSpaceAux
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Hyperbolic.Lobachevsky
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The volume of the regular ideal tetrahedron

The region of the upper half-space over the triangle with vertices the three cube roots of unity
and outside the unit ball has hyperbolic volume `3 Λ(π/3)`, where `Λ` is the Lobachevsky function.

The region over a measurable set `A` of the boundary plane and above the graph of a positive
function `f` has volume `∫_A dx dy / (2 f²)`, so the volume is the integral of
`1 / (2 (1 - |z|²))` over the triangle.  In polar coordinates the triangle is `r ≤ 1 / (2 m(θ))`,
where `m(θ)` is the largest of the cosines of the angles from the direction `θ` to the outer
normals of the three sides, and the radial integral is `-(1/4) log (1 - 1 / (4 m(θ)²))`.  This
function of `θ` has period `2π/3`, and on a period it is `-(1/4) log (1 - 1 / (4 cos² φ))` for
`φ = θ - π/3` in `[-π/3, π/3]`, whose integral is computed in
`Canon.Lemmas.Hyperbolic.Lobachevsky`.

The region over the triangle and inside the unit ball has infinite volume, as has every region
over a set of positive area and below a given height.

The tetrahedron is regular: it is mapped onto itself by the rotation of order three about the
vertical axis and by a Möbius transformation that exchanges the vertex `∞` with the vertex `1`,
and its vertices in the boundary plane are the three cube roots of unity.  Its volume is the
largest value of `Λ(α) + Λ(β) + Λ(γ)` over the triples of positive angles of sum `π`.
-/

open MeasureTheory Set intervalIntegral
open scoped ENNReal Real Interval

namespace Hyperbolic

/-! ### Regions above a graph -/

namespace UpperHalfSpace

/-- The set of the points of the upper half-space over a measurable set `A` of the boundary plane
and at height at least `f z` over `z` is measurable. -/
theorem measurableSet_setOf_mem_and_le {A : Set ℂ} (hA : MeasurableSet A) {f : ℂ → ℝ}
    (hf : Measurable f) : MeasurableSet {p : UpperHalfSpace | p.z ∈ A ∧ f p.z ≤ p.t} := by
  have hB : MeasurableSet {q : ℂ × ℝ | q.1 ∈ A ∧ f q.1 ≤ q.2} :=
    (measurable_fst hA).inter (measurableSet_le (hf.comp measurable_fst) measurable_snd)
  exact continuous_coords.measurable hB

/-- The hyperbolic volume of the region over a measurable set `A` of the boundary plane and above
the graph of a positive function `f` is the integral of `1 / (2 f²)` over `A`. -/
theorem volume_setOf_mem_and_le {A : Set ℂ} (hA : MeasurableSet A) {f : ℂ → ℝ}
    (hf : Measurable f) (hpos : ∀ z ∈ A, 0 < f z) :
    volume {p : UpperHalfSpace | p.z ∈ A ∧ f p.z ≤ p.t} =
      ∫⁻ z in A, ENNReal.ofReal (1 / (2 * f z ^ 2)) := by
  set B : Set (ℂ × ℝ) := {q | q.1 ∈ A ∧ f q.1 ≤ q.2} with hBdef
  have hB : MeasurableSet B :=
    (measurable_fst hA).inter (measurableSet_le (hf.comp measurable_fst) measurable_snd)
  have himg : coords '' {p : UpperHalfSpace | p.z ∈ A ∧ f p.z ≤ p.t} = B := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro hq
      exact ⟨⟨q, (hpos _ hq.1).trans_le hq.2⟩, hq, rfl⟩
  rw [volume_eq_lintegral (measurableSet_setOf_mem_and_le hA hf), himg,
    ← lintegral_indicator hB, Measure.volume_eq_prod, lintegral_prod]
  · rw [← lintegral_indicator hA]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ A
    · have h1 := HalfSpaceAux.lintegral_Ici_one_div_pow 1 (hpos z hz)
      have h2 : (1 : ℝ) / ((((1 : ℕ) : ℝ) + 1) * f z ^ (1 + 1)) = 1 / (2 * f z ^ 2) := by
        norm_num
      rw [h2] at h1
      rw [indicator_of_mem hz, ← h1, ← lintegral_indicator measurableSet_Ici]
      refine lintegral_congr fun t => ?_
      by_cases ht : f z ≤ t
      · rw [indicator_of_mem (show (z, t) ∈ B from ⟨hz, ht⟩), indicator_of_mem (mem_Ici.2 ht)]
      · rw [indicator_of_notMem (show (z, t) ∉ B from fun h => ht h.2),
          indicator_of_notMem (fun h => ht (mem_Ici.1 h))]
    · rw [indicator_of_notMem hz]
      have : ∀ t : ℝ, B.indicator (fun q : ℂ × ℝ => ENNReal.ofReal (1 / q.2 ^ 3)) (z, t) = 0 :=
        fun t => indicator_of_notMem (fun h => hz h.1) _
      simp_rw [this, lintegral_zero]
  · exact (Measurable.indicator (by fun_prop) hB).aemeasurable

/-- The part of the upper half-space over a null set of the boundary plane has hyperbolic volume
zero. -/
theorem volume_setOf_z_mem_eq_zero {N : Set ℂ} (hN : volume N = 0) :
    volume {p : UpperHalfSpace | p.z ∈ N} = 0 := by
  rw [volume_eq_withDensity]
  refine withDensity_absolutelyContinuous _ _ (measure_mono_null (t := N ×ˢ univ) ?_ ?_)
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨hp, mem_univ _⟩
  · rw [Measure.volume_eq_prod, Measure.prod_prod, hN, zero_mul]

/-- The integral of `1 / t³` over `(0, b]` diverges. -/
theorem lintegral_Ioc_one_div_cube {b : ℝ} (hb : 0 < b) :
    ∫⁻ t in Ioc 0 b, ENNReal.ofReal (1 / t ^ 3) = ⊤ := by
  have key : (∫⁻ t in Ioc 0 b, ENNReal.ofReal (1 / t ^ 3)) + ENNReal.ofReal (1 / (2 * b ^ 2)) =
      ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    set a : ℝ := min (b / 2) (1 / ((r : ℝ) + 1)) with ha
    have hr : (0 : ℝ) ≤ r := r.2
    have ha0 : 0 < a := lt_min (by positivity) (by positivity)
    have hab : a ≤ b := (min_le_left _ _).trans (by linarith)
    have ha1 : a ≤ 1 / ((r : ℝ) + 1) := min_le_right _ _
    have h1 := HalfSpaceAux.lintegral_Ici_one_div_pow 1 ha0
    have h2 := HalfSpaceAux.lintegral_Ici_one_div_pow 1 hb
    have e1 : (1 : ℝ) / ((((1 : ℕ) : ℝ) + 1) * a ^ (1 + 1)) = 1 / (2 * a ^ 2) := by norm_num
    have e2 : (1 : ℝ) / ((((1 : ℕ) : ℝ) + 1) * b ^ (1 + 1)) = 1 / (2 * b ^ 2) := by norm_num
    rw [e1] at h1
    rw [e2] at h2
    have hsub : Ici a ⊆ Ioc 0 b ∪ Ici b := fun t ht => by
      rcases le_or_gt t b with h | h
      · exact Or.inl ⟨ha0.trans_le ht, h⟩
      · exact Or.inr h.le
    have hle : ENNReal.ofReal (1 / (2 * a ^ 2)) ≤
        (∫⁻ t in Ioc 0 b, ENNReal.ofReal (1 / t ^ 3)) + ENNReal.ofReal (1 / (2 * b ^ 2)) := by
      rw [← h1, ← h2]
      exact (lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)
    refine le_trans ?_ hle
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : a ^ 2 ≤ (1 / ((r : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ ha0.le ha1 2
    have h4 : ((r : ℝ) + 1) ^ 2 / 2 ≤ 1 / (2 * a ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have : a ^ 2 * ((r : ℝ) + 1) ^ 2 ≤ 1 := by
        have h5 : (1 / ((r : ℝ) + 1)) ^ 2 * ((r : ℝ) + 1) ^ 2 = 1 := by
          field_simp
        nlinarith [sq_nonneg ((r : ℝ) + 1)]
      nlinarith
    nlinarith [sq_nonneg ((r : ℝ) - 1)]
  rcases ENNReal.add_eq_top.1 key with h | h
  · exact h
  · exact absurd h ENNReal.ofReal_ne_top

/-- The part of the upper half-space over a set of positive area of the boundary plane and below
a given height has infinite hyperbolic volume. -/
theorem volume_setOf_mem_and_t_le {A : Set ℂ} (hA : MeasurableSet A) (hA0 : volume A ≠ 0) {b : ℝ}
    (hb : 0 < b) : volume {p : UpperHalfSpace | p.z ∈ A ∧ p.t ≤ b} = ⊤ := by
  have h := HalfSpaceAux.comap_withDensity_prod (f := fun t : ℝ => ENNReal.ofReal (1 / t ^ 3))
    (by fun_prop) hA (measurableSet_Ioc (a := (0 : ℝ)) (b := b)) Ioc_subset_Ioi_self
  rw [lintegral_Ioc_one_div_cube hb, ENNReal.mul_top hA0] at h
  rw [← h]
  refine congrArg _ ?_
  ext p
  exact ⟨fun hp => ⟨hp.1, p.t_pos, hp.2⟩, fun hp => ⟨hp.1, hp.2.2⟩⟩

end UpperHalfSpace

namespace TetrahedronAux

/-! ### The triangle -/

/-- The closed equilateral triangle of the plane with vertices the three cube roots of unity, as
the intersection of three half-planes. -/
def triangle : Set ℂ :=
  {z | -1 / 2 ≤ z.re ∧ z.re + √3 * z.im ≤ 1 ∧ z.re - √3 * z.im ≤ 1}

theorem sqrt_three_sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem convex_triangle : Convex ℝ triangle := by
  intro z hz w hw a b ha hb hab
  obtain ⟨h1, h2, h3⟩ := hz
  obtain ⟨k1, k2, k3⟩ := hw
  have hb' : b = 1 - a := by linarith
  subst hb'
  simp only [triangle, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

theorem isClosed_triangle : IsClosed triangle := by
  have h : triangle = {z : ℂ | -1 / 2 ≤ z.re} ∩ ({z : ℂ | z.re + √3 * z.im ≤ 1} ∩
      {z : ℂ | z.re - √3 * z.im ≤ 1}) := rfl
  rw [h]
  refine (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le ?_ continuous_const).inter (isClosed_le ?_ continuous_const))
  · exact Complex.continuous_re.add (continuous_const.mul Complex.continuous_im)
  · exact Complex.continuous_re.sub (continuous_const.mul Complex.continuous_im)

theorem measurableSet_triangle : MeasurableSet triangle :=
  isClosed_triangle.measurableSet

/-- A cube root of unity lies in the triangle. -/
theorem mem_triangle_of_pow_three {z : ℂ} (hz : z ^ 3 = 1) : z ∈ triangle := by
  have h3 := sqrt_three_sq
  have hre : z.re ^ 3 - 3 * z.re * z.im ^ 2 = 1 := by
    have := congrArg Complex.re hz
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.one_re] at this
    linarith
  have him : 3 * z.re ^ 2 * z.im - z.im ^ 3 = 0 := by
    have := congrArg Complex.im hz
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.one_im] at this
    linarith
  have hy : z.im = 0 ∨ z.im ^ 2 = 3 * z.re ^ 2 := by
    have : z.im * (3 * z.re ^ 2 - z.im ^ 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rcases hy with hy | hy
  · have hx : z.re = 1 := by
      rw [hy] at hre
      have h1 : z.re ^ 3 = 1 := by linarith
      have : (z.re - 1) * (z.re ^ 2 + z.re + 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · nlinarith [sq_nonneg (z.re + 1 / 2)]
    refine ⟨by rw [hx]; norm_num, by rw [hx, hy]; norm_num, by rw [hx, hy]; norm_num⟩
  · have hx : z.re = -1 / 2 := by
      have h1 : z.re ^ 3 - 3 * z.re * (3 * z.re ^ 2) = 1 := by rw [← hy]; exact hre
      have h2 : (2 * z.re + 1) * (4 * z.re ^ 2 - 2 * z.re + 1) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h | h
      · linarith
      · nlinarith [sq_nonneg (2 * z.re - 1 / 2)]
    have hy2 : z.im ^ 2 = 3 / 4 := by rw [hy, hx]; norm_num
    have hs : (√3 * z.im) ^ 2 = 9 / 4 := by rw [mul_pow, h3, hy2]; norm_num
    have hs' : |√3 * z.im| = 3 / 2 := by
      rw [← Real.sqrt_sq_eq_abs, hs]
      rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have := abs_le.1 hs'.le
    refine ⟨hx.ge, by rw [hx]; linarith [this.2], by rw [hx]; linarith [this.1]⟩

/-- The convex hull of the cube roots of unity is the triangle cut out by the three half-planes. -/
theorem convexHull_cubeRoots : convexHull ℝ {z : ℂ | z ^ 3 = 1} = triangle := by
  have h3 := sqrt_three_sq
  refine Subset.antisymm (convexHull_min (fun z hz => mem_triangle_of_pow_three hz)
    convex_triangle) fun z hz => ?_
  obtain ⟨h1, h2, h3'⟩ := hz
  set ω : ℂ := ⟨-1 / 2, √3 / 2⟩ with hω
  set ω' : ℂ := ⟨-1 / 2, -(√3 / 2)⟩ with hω'
  have hω3 : ω ^ 3 = 1 := by
    apply Complex.ext
    · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.one_re, hω]
      nlinarith
    · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.one_im, hω]
      linear_combination (-(√3) / 8) * h3
  have hω'3 : ω' ^ 3 = 1 := by
    apply Complex.ext
    · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.one_re, hω']
      nlinarith
    · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.one_im, hω']
      linear_combination (√3 / 8) * h3
  have hz : z = ((1 + 2 * z.re) / 3) • (1 : ℂ) + ((1 - z.re + √3 * z.im) / 3) • ω +
      ((1 - z.re - √3 * z.im) / 3) • ω' := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.one_im, hω, hω']
      ring
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.one_im, hω, hω']
      have : √3 * (√3 * z.im) = 3 * z.im := by rw [← mul_assoc, ← sq, h3]
      linarith
  rw [hz]
  have hc := convex_convexHull ℝ {z : ℂ | z ^ 3 = 1}
  have m1 : (1 : ℂ) ∈ convexHull ℝ {z : ℂ | z ^ 3 = 1} := subset_convexHull ℝ _ (by simp)
  have mω : ω ∈ convexHull ℝ {z : ℂ | z ^ 3 = 1} := subset_convexHull ℝ _ hω3
  have mω' : ω' ∈ convexHull ℝ {z : ℂ | z ^ 3 = 1} := subset_convexHull ℝ _ hω'3
  have := hc.sum_mem (t := Finset.univ) (w := ![(1 + 2 * z.re) / 3, (1 - z.re + √3 * z.im) / 3,
    (1 - z.re - √3 * z.im) / 3]) (z := ![1, ω, ω']) ?_ ?_ ?_
  · simpa [Fin.sum_univ_three, add_assoc] using this
  · intro i _
    fin_cases i
    · simp; linarith
    · simp; linarith
    · simp; linarith
  · simp [Fin.sum_univ_three]; ring
  · intro i _
    fin_cases i
    · exact m1
    · exact mω
    · exact mω'

/-- The triangle lies in the closed unit disc. -/
theorem normSq_le_one_of_mem_triangle {z : ℂ} (hz : z ∈ triangle) : Complex.normSq z ≤ 1 := by
  have h3 := sqrt_three_sq
  obtain ⟨h1, h2, h3'⟩ := hz
  rw [Complex.normSq_apply]
  have ha : 0 ≤ 1 + 2 * z.re := by linarith
  have hb : 0 ≤ 1 - z.re - √3 * z.im := by linarith
  have hc : 0 ≤ 1 - z.re + √3 * z.im := by linarith
  have e : (√3 * z.im) ^ 2 = 3 * z.im ^ 2 := by rw [mul_pow, h3]
  nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc]

/-! ### The radial integral -/

/-- The function `-(1/4) log (1 - r²)` is a primitive of `r / (2 (1 - r²))` inside the unit
interval. -/
theorem hasDerivAt_log_one_sub_sq {r : ℝ} (hr : r ^ 2 < 1) :
    HasDerivAt (fun r : ℝ => -(1 / 4) * Real.log (1 - r ^ 2)) (r / (2 * (1 - r ^ 2))) r := by
  have h1 : HasDerivAt (fun r : ℝ => 1 - r ^ 2) (-(2 * r)) r := by
    have := (hasDerivAt_pow 2 r).const_sub 1
    simpa using this
  have hne : 1 - r ^ 2 ≠ 0 := by linarith
  have h2 := (h1.log hne).const_mul (-(1 / 4) : ℝ)
  have e : r / (2 * (1 - r ^ 2)) = -(1 / 4) * (-(2 * r) / (1 - r ^ 2)) := by
    field_simp
    ring
  rw [e]
  exact h2

/-- The integral of `r / (2 (1 - r²))` over `(0, R]` is `-(1/4) log (1 - R²)`, for `0 ≤ R < 1`. -/
theorem lintegral_Ioc_div_one_sub_sq {R : ℝ} (h0 : 0 ≤ R) (h1 : R < 1) :
    ∫⁻ r in Ioc 0 R, ENNReal.ofReal (r / (2 * (1 - r ^ 2))) =
      ENNReal.ofReal (-(1 / 4) * Real.log (1 - R ^ 2)) := by
  have hsq : ∀ x ∈ uIcc 0 R, x ^ 2 < 1 := fun x hx => by
    rw [uIcc_of_le h0] at hx
    nlinarith [hx.1, hx.2]
  have hderiv : ∀ x ∈ uIcc 0 R, HasDerivAt (fun r : ℝ => -(1 / 4) * Real.log (1 - r ^ 2))
      (x / (2 * (1 - x ^ 2))) x := fun x hx => hasDerivAt_log_one_sub_sq (hsq x hx)
  have hcont : ContinuousOn (fun x : ℝ => x / (2 * (1 - x ^ 2))) (uIcc 0 R) := by
    refine continuousOn_id.div (by fun_prop) fun x hx => ?_
    have := hsq x hx
    have : 0 < 1 - x ^ 2 := by linarith
    positivity
  have hint : IntervalIntegrable (fun x : ℝ => x / (2 * (1 - x ^ 2))) volume 0 R :=
    hcont.intervalIntegrable
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_of_le h0] at hval
  have hpos : ∀ x ∈ Ioc 0 R, (0 : ℝ) ≤ x / (2 * (1 - x ^ 2)) := fun x hx => by
    have := hsq x (by rw [uIcc_of_le h0]; exact Ioc_subset_Icc_self hx)
    have h' : 0 < 1 - x ^ 2 := by linarith
    have := hx.1
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le h0).1 hint)
    ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall hpos)), hval]
  congr 1
  simp

/-! ### The angular density -/

/-- Three real numbers with sum `0` and sum of squares `3/2`, all at most `1/2`, are `1/2`, `1/2`
and `-1` in some order. -/
theorem eq_neg_one_of_le_half {a b c : ℝ} (hs : a + b + c = 0) (hq : a ^ 2 + b ^ 2 + c ^ 2 = 3 / 2)
    (ha : a ≤ 1 / 2) (hb : b ≤ 1 / 2) (hc : c ≤ 1 / 2) : a = -1 ∨ b = -1 ∨ c = -1 := by
  have hu : 0 ≤ 1 / 2 - a := by linarith
  have hv : 0 ≤ 1 / 2 - b := by linarith
  have hw : 0 ≤ 1 / 2 - c := by linarith
  have h0 : (1 / 2 - a) * (1 / 2 - b) + (1 / 2 - b) * (1 / 2 - c) +
      (1 / 2 - c) * (1 / 2 - a) = 0 := by
    have : c = -a - b := by linarith
    subst this
    nlinarith
  have h1 : (1 / 2 - a) * (1 / 2 - b) = 0 := by
    nlinarith [mul_nonneg hu hv, mul_nonneg hv hw, mul_nonneg hw hu]
  have h2 : (1 / 2 - b) * (1 / 2 - c) = 0 := by
    nlinarith [mul_nonneg hu hv, mul_nonneg hv hw, mul_nonneg hw hu]
  have h3 : (1 / 2 - c) * (1 / 2 - a) = 0 := by
    nlinarith [mul_nonneg hu hv, mul_nonneg hv hw, mul_nonneg hw hu]
  rcases mul_eq_zero.1 h1 with h | h
  · rcases mul_eq_zero.1 h2 with h' | h'
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inr (Or.inl (by linarith))
  · rcases mul_eq_zero.1 h3 with h' | h'
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (by linarith))

/-- The largest of the cosines of the angles from the direction `θ` to the three directions `π`
and `± π/3`, the outer normals of the sides of the triangle with vertices the cube roots of
unity. -/
noncomputable def maxCos (θ : ℝ) : ℝ :=
  max (Real.cos (θ - π)) (max (Real.cos (θ - π / 3)) (Real.cos (θ + π / 3)))

theorem cos_sub_pi_div_three (θ : ℝ) :
    Real.cos (θ - π / 3) = Real.cos θ / 2 + √3 / 2 * Real.sin θ := by
  rw [Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  ring

theorem cos_add_pi_div_three (θ : ℝ) :
    Real.cos (θ + π / 3) = Real.cos θ / 2 - √3 / 2 * Real.sin θ := by
  rw [Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
  ring

theorem cos_sum (θ : ℝ) :
    Real.cos (θ - π) + Real.cos (θ - π / 3) + Real.cos (θ + π / 3) = 0 := by
  rw [cos_sub_pi_div_three, cos_add_pi_div_three, Real.cos_sub_pi]
  ring

theorem cos_sq_sum (θ : ℝ) :
    Real.cos (θ - π) ^ 2 + Real.cos (θ - π / 3) ^ 2 + Real.cos (θ + π / 3) ^ 2 = 3 / 2 := by
  rw [cos_sub_pi_div_three, cos_add_pi_div_three, Real.cos_sub_pi]
  linear_combination (3 / 2 : ℝ) * Real.sin_sq_add_cos_sq θ +
    (1 / 2 * Real.sin θ ^ 2) * sqrt_three_sq

theorem half_le_maxCos (θ : ℝ) : 1 / 2 ≤ maxCos θ := by
  by_contra h
  rw [not_le, maxCos, max_lt_iff, max_lt_iff] at h
  obtain ⟨ha, hb, hc⟩ := h
  have hs := cos_sum θ
  have hq := cos_sq_sum θ
  have hu : 0 < 1 / 2 - Real.cos (θ - π) := by linarith
  have hv : 0 < 1 / 2 - Real.cos (θ - π / 3) := by linarith
  have hw : 0 < 1 / 2 - Real.cos (θ + π / 3) := by linarith
  nlinarith [mul_pos hu hv, mul_pos hv hw, mul_pos hw hu]

theorem maxCos_le_one (θ : ℝ) : maxCos θ ≤ 1 :=
  max_le (Real.cos_le_one _) (max_le (Real.cos_le_one _) (Real.cos_le_one _))

theorem maxCos_pos (θ : ℝ) : 0 < maxCos θ :=
  lt_of_lt_of_le (by norm_num) (half_le_maxCos θ)

theorem periodic_maxCos : Function.Periodic maxCos (2 * π / 3) := by
  intro θ
  have e1 : θ + 2 * π / 3 - π = θ - π / 3 := by ring
  have e2 : θ + 2 * π / 3 - π / 3 = θ + π / 3 := by ring
  have e3 : θ + 2 * π / 3 + π / 3 = θ - π + 2 * π := by ring
  rw [maxCos, maxCos, e1, e2, e3, Real.cos_add_two_pi, max_comm (Real.cos (θ - π)), max_assoc]

theorem maxCos_eq_of_mem {θ : ℝ} (h : θ ∈ Icc 0 (2 * π / 3)) :
    maxCos θ = Real.cos (θ - π / 3) := by
  have hpi := Real.pi_pos
  have h3 := sqrt_three_sq
  have hs3 : 0 < √3 := by positivity
  have h1 : Real.cos (θ + π / 3) ≤ Real.cos (θ - π / 3) := by
    rw [cos_sub_pi_div_three, cos_add_pi_div_three]
    have : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2])
    nlinarith
  have h2 : Real.cos (θ - π) ≤ Real.cos (θ - π / 3) := by
    have hc : 0 ≤ Real.cos (θ - π / 6) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [Real.cos_sub, Real.cos_pi_div_six, Real.sin_pi_div_six] at hc
    have e : √3 * (Real.cos θ * (√3 / 2) + Real.sin θ * (1 / 2)) =
        3 / 2 * Real.cos θ + √3 / 2 * Real.sin θ := by
      linear_combination (Real.cos θ / 2) * h3
    have := mul_nonneg hs3.le hc
    rw [cos_sub_pi_div_three, Real.cos_sub_pi]
    linarith
  rw [maxCos, max_eq_left h1, max_eq_right h2]

/-- Only countably many directions have `maxCos θ = 1/2`: the directions of the three vertices. -/
theorem ae_half_lt_maxCos : ∀ᵐ θ : ℝ, 1 / 2 < maxCos θ := by
  have hZ : (Set.range fun n : ℤ => (n : ℝ) * π).Countable := Set.countable_range _
  have hc : ∀ c : ℝ, ((fun θ : ℝ => θ + c) ⁻¹' (Set.range fun n : ℤ => (n : ℝ) * π)).Countable :=
    fun c => hZ.preimage_of_injOn (add_left_injective c).injOn
  filter_upwards [(hc (-π)).ae_notMem volume, (hc (-(π / 3))).ae_notMem volume,
    (hc (π / 3)).ae_notMem volume] with θ h1 h2 h3
  refine lt_of_le_of_ne (half_le_maxCos θ) fun h => ?_
  have hle : maxCos θ ≤ 1 / 2 := h.symm.le
  rw [maxCos, max_le_iff, max_le_iff] at hle
  have key : ∀ x : ℝ, Real.cos x = -1 → x ∈ Set.range fun n : ℤ => (n : ℝ) * π := fun x hx => by
    have : Real.sin x = 0 := by
      have := Real.sin_sq_add_cos_sq x
      rw [hx] at this
      nlinarith
    exact Real.sin_eq_zero_iff.1 this
  rcases eq_neg_one_of_le_half (cos_sum θ) (cos_sq_sum θ) hle.1 hle.2.1 hle.2.2 with h | h | h
  · exact h1 (key _ (by simpa [sub_eq_add_neg] using h))
  · exact h2 (key _ (by simpa [sub_eq_add_neg] using h))
  · exact h3 (key _ h)

/-- The angular density of the volume of the regular ideal tetrahedron: the integral of
`r / (2 (1 - r²))` along the ray of direction `θ` inside the triangle. -/
noncomputable def angularDensity (θ : ℝ) : ℝ :=
  -(1 / 4) * Real.log (1 - 1 / (4 * maxCos θ ^ 2))

theorem angularDensity_nonneg (θ : ℝ) : 0 ≤ angularDensity θ := by
  have hm := half_le_maxCos θ
  have h1 : 1 / (4 * maxCos θ ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have h2 : 0 < 1 / (4 * maxCos θ ^ 2) := by positivity
  have := Real.log_nonpos (x := 1 - 1 / (4 * maxCos θ ^ 2)) (by linarith) (by linarith)
  rw [angularDensity]
  nlinarith

theorem periodic_angularDensity : Function.Periodic angularDensity (2 * π / 3) := by
  intro θ
  rw [angularDensity, angularDensity, periodic_maxCos θ]

theorem angularDensity_eq_of_mem {θ : ℝ} (h : θ ∈ Icc 0 (2 * π / 3)) :
    angularDensity θ = -(1 / 4) * Real.log (1 - 1 / (4 * Real.cos (θ - π / 3) ^ 2)) := by
  rw [angularDensity, maxCos_eq_of_mem h]

theorem intervalIntegrable_aux2 :
    IntervalIntegrable (fun φ : ℝ => -(1 / 4) * Real.log (1 - 1 / (4 * Real.cos φ ^ 2))) volume
      (-(π / 3)) (π / 3) := by
  have h1 := intervalIntegrable_log_one_sub_inv_four_mul_cos_sq.const_mul (-(1 / 4) : ℝ)
  have h2 : IntervalIntegrable (fun φ : ℝ => -(1 / 4) * Real.log (1 - 1 / (4 * Real.cos φ ^ 2)))
      volume (-(π / 3)) 0 := by
    have := (IntervalIntegrable.iff_comp_neg (a := 0) (b := π / 3)
      (f := fun φ : ℝ => -(1 / 4) * Real.log (1 - 1 / (4 * Real.cos φ ^ 2)))).1 h1
    simp only [Real.cos_neg, neg_zero] at this
    exact this.symm
  exact h2.trans h1

theorem integral_aux2 :
    ∫ φ in (-(π / 3))..π / 3, -(1 / 4) * Real.log (1 - 1 / (4 * Real.cos φ ^ 2)) =
      lobachevsky (π / 3) := by
  have h1 := intervalIntegrable_log_one_sub_inv_four_mul_cos_sq.const_mul (-(1 / 4) : ℝ)
  have h2 : IntervalIntegrable (fun φ : ℝ => -(1 / 4) * Real.log (1 - 1 / (4 * Real.cos φ ^ 2)))
      volume (-(π / 3)) 0 := by
    have := (IntervalIntegrable.iff_comp_neg (a := 0) (b := π / 3)
      (f := fun φ : ℝ => -(1 / 4) * Real.log (1 - 1 / (4 * Real.cos φ ^ 2)))).1 h1
    simp only [Real.cos_neg, neg_zero] at this
    exact this.symm
  have v1 : ∫ φ in (0 : ℝ)..π / 3, -(1 / 4) * Real.log (1 - 1 / (4 * Real.cos φ ^ 2)) =
      lobachevsky (π / 3) / 2 := by
    rw [intervalIntegral.integral_const_mul, integral_log_one_sub_inv_four_mul_cos_sq]
    ring
  have v2 : ∫ φ in (-(π / 3))..0, -(1 / 4) * Real.log (1 - 1 / (4 * Real.cos φ ^ 2)) =
      lobachevsky (π / 3) / 2 := by
    have := integral_comp_neg (a := 0) (b := π / 3)
      (fun φ : ℝ => -(1 / 4) * Real.log (1 - 1 / (4 * Real.cos φ ^ 2)))
    simp only [Real.cos_neg, neg_zero] at this
    rw [← this, v1]
  rw [← integral_add_adjacent_intervals h2 h1, v1, v2]
  ring

theorem intervalIntegrable_angularDensity (a b : ℝ) :
    IntervalIntegrable angularDensity volume a b := by
  have hpi := Real.pi_pos
  refine periodic_angularDensity.intervalIntegrable₀ (by positivity) ?_ a b
  have h := intervalIntegrable_aux2.comp_sub_right (π / 3)
  have e1 : -(π / 3) + π / 3 = 0 := by ring
  have e2 : π / 3 + π / 3 = 2 * π / 3 := by ring
  rw [e1, e2] at h
  refine h.congr fun θ hθ => ?_
  rw [uIoc_of_le (by positivity)] at hθ
  exact (angularDensity_eq_of_mem (Ioc_subset_Icc_self hθ)).symm

/-- The angular density integrates to `3 Λ(π/3)` over a full turn. -/
theorem integral_angularDensity :
    ∫ θ in (-π)..π, angularDensity θ = 3 * lobachevsky (π / 3) := by
  have hpi := Real.pi_pos
  have h1 : ∫ θ in (0 : ℝ)..0 + 2 * π / 3, angularDensity θ = lobachevsky (π / 3) := by
    rw [zero_add, ← integral_aux2]
    have h := integral_comp_sub_right (a := 0) (b := 2 * π / 3)
      (fun φ : ℝ => -(1 / 4) * Real.log (1 - 1 / (4 * Real.cos φ ^ 2))) (π / 3)
    have e1 : (0 : ℝ) - π / 3 = -(π / 3) := by ring
    have e2 : 2 * π / 3 - π / 3 = π / 3 := by ring
    rw [e1, e2] at h
    rw [← h]
    refine integral_congr fun θ hθ => ?_
    rw [uIcc_of_le (by positivity)] at hθ
    exact angularDensity_eq_of_mem hθ
  have h2 := periodic_angularDensity.intervalIntegral_add_zsmul_eq 3 (-π)
    intervalIntegrable_angularDensity
  have e : -π + (3 : ℤ) • (2 * π / 3) = π := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [e, periodic_angularDensity.intervalIntegral_add_eq (-π) 0, h1] at h2
  rw [h2, zsmul_eq_mul]
  push_cast
  ring

/-! ### The volume -/

open UpperHalfSpace

/-- The volume of the region over the triangle and outside the unit ball is the integral of
`1 / (2 (1 - |z|²))` over the triangle. -/
theorem volume_eq_lintegral_triangle :
    volume {p : UpperHalfSpace | p.z ∈ convexHull ℝ {z : ℂ | z ^ 3 = 1} ∧
        1 ≤ Complex.normSq p.z + p.t ^ 2} =
      ∫⁻ z in triangle, ENNReal.ofReal (1 / (2 * (1 - Complex.normSq z))) := by
  rw [convexHull_cubeRoots]
  set A : Set ℂ := triangle ∩ {z | Complex.normSq z < 1} with hAdef
  set f : ℂ → ℝ := fun z => √(1 - Complex.normSq z) with hfdef
  have hA : MeasurableSet A :=
    measurableSet_triangle.inter (measurableSet_lt Complex.continuous_normSq.measurable
      measurable_const)
  have hf : Measurable f := (measurable_const.sub Complex.continuous_normSq.measurable).sqrt
  have hpos : ∀ z ∈ A, 0 < f z := fun z hz => by
    have h : Complex.normSq z < 1 := hz.2
    exact Real.sqrt_pos.2 (by linarith)
  have hnull : volume (Metric.sphere (0 : ℂ) 1) = 0 := Measure.addHaar_sphere volume (0 : ℂ) 1
  have hsub1 : {p : UpperHalfSpace | p.z ∈ A ∧ f p.z ≤ p.t} ⊆
      {p : UpperHalfSpace | p.z ∈ triangle ∧ 1 ≤ Complex.normSq p.z + p.t ^ 2} := by
    rintro p ⟨hz, ht⟩
    refine ⟨hz.1, ?_⟩
    have := (Real.sqrt_le_left p.t_pos.le).1 ht
    linarith
  have hsub2 : {p : UpperHalfSpace | p.z ∈ triangle ∧ 1 ≤ Complex.normSq p.z + p.t ^ 2} ⊆
      {p : UpperHalfSpace | p.z ∈ A ∧ f p.z ≤ p.t} ∪
        {p : UpperHalfSpace | p.z ∈ Metric.sphere (0 : ℂ) 1} := by
    rintro p ⟨hz, ht⟩
    rcases (normSq_le_one_of_mem_triangle hz).lt_or_eq with h | h
    · refine Or.inl ⟨⟨hz, h⟩, ?_⟩
      exact (Real.sqrt_le_left p.t_pos.le).2 (by linarith)
    · refine Or.inr ?_
      rw [mem_ofPred_eq, mem_sphere_zero_iff_norm, Complex.norm_def, h, Real.sqrt_one]
  have hvol : volume {p : UpperHalfSpace | p.z ∈ triangle ∧ 1 ≤ Complex.normSq p.z + p.t ^ 2} =
      volume {p : UpperHalfSpace | p.z ∈ A ∧ f p.z ≤ p.t} := by
    refine le_antisymm ?_ (measure_mono hsub1)
    refine (measure_mono hsub2).trans ((measure_union_le _ _).trans ?_)
    rw [volume_setOf_z_mem_eq_zero hnull, add_zero]
  have hAtri : A =ᵐ[volume] triangle := by
    rw [ae_eq_set]
    refine ⟨by rw [sdiff_eq_empty.2 inter_subset_left, measure_empty],
      measure_mono_null ?_ hnull⟩
    rintro z ⟨hz, hnz⟩
    have h1 : ¬ Complex.normSq z < 1 := fun h => hnz ⟨hz, h⟩
    have h2 : Complex.normSq z = 1 :=
      le_antisymm (normSq_le_one_of_mem_triangle hz) (not_lt.1 h1)
    rw [mem_sphere_zero_iff_norm, Complex.norm_def, h2, Real.sqrt_one]
  rw [hvol, volume_setOf_mem_and_le hA hf hpos, ← setLIntegral_congr hAtri]
  refine setLIntegral_congr_fun hA fun z hz => ?_
  rw [hfdef]
  simp only
  have h : Complex.normSq z < 1 := hz.2
  rw [Real.sq_sqrt (by linarith)]

/-- A point with polar coordinates `(r, θ)`, `r > 0`, lies in the triangle exactly when
`r ≤ 1 / (2 m(θ))`. -/
theorem polar_mem_triangle_iff {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    (r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I) ∈ triangle ↔ r ≤ 1 / (2 * maxCos θ) := by
  have h3 := sqrt_three_sq
  have hm := maxCos_pos θ
  have hre : ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)).re = r * Real.cos θ := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul,
      sub_zero, add_zero, zero_add]
  have him : ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)).im = r * Real.sin θ := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul,
      sub_zero, add_zero, zero_add]
  have hmax : r * maxCos θ ≤ 1 / 2 ↔ r * Real.cos (θ - π) ≤ 1 / 2 ∧
      r * Real.cos (θ - π / 3) ≤ 1 / 2 ∧ r * Real.cos (θ + π / 3) ≤ 1 / 2 := by
    rw [maxCos, mul_max_of_nonneg _ _ hr.le, mul_max_of_nonneg _ _ hr.le, max_le_iff, max_le_iff]
  rw [le_div_iff₀ (by positivity), show r * (2 * maxCos θ) ≤ 1 ↔ r * maxCos θ ≤ 1 / 2 by
    constructor <;> intro h <;> linarith, hmax, cos_sub_pi_div_three, cos_add_pi_div_three,
    Real.cos_sub_pi]
  show (-1 / 2 ≤ _ ∧ _ + √3 * _ ≤ 1 ∧ _ - √3 * _ ≤ 1) ↔ _
  rw [hre, him]
  constructor
  · rintro ⟨h1, h2, h3'⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3'⟩
    exact ⟨by linarith, by linarith, by linarith⟩

theorem normSq_polar (r θ : ℝ) :
    Complex.normSq ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) = r ^ 2 := by
  rw [Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero,
    zero_add]
  linear_combination (r ^ 2) * Real.sin_sq_add_cos_sq θ

/-- The radial integral of the density over the part of the ray of direction `θ` inside the
triangle, away from the directions of the vertices. -/
theorem lintegral_ray {θ : ℝ} (hθ : 1 / 2 < maxCos θ) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * triangle.indicator
        (fun z : ℂ => ENNReal.ofReal (1 / (2 * (1 - Complex.normSq z))))
        ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) =
      ENNReal.ofReal (angularDensity θ) := by
  have hm := maxCos_pos θ
  set R : ℝ := 1 / (2 * maxCos θ) with hR
  have hR0 : 0 ≤ R := by positivity
  have hR1 : R < 1 := by
    rw [hR, div_lt_one (by positivity)]
    linarith
  have hRsq : R ^ 2 = 1 / (4 * maxCos θ ^ 2) := by
    rw [hR, div_pow]
    ring
  have hcongr : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal r * triangle.indicator
        (fun z : ℂ => ENNReal.ofReal (1 / (2 * (1 - Complex.normSq z))))
        ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) =
      (Ioc 0 R).indicator (fun r : ℝ => ENNReal.ofReal (r / (2 * (1 - r ^ 2)))) r := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    by_cases hrR : r ≤ R
    · rw [indicator_of_mem ((polar_mem_triangle_iff hr0 θ).2 hrR),
        indicator_of_mem (show r ∈ Ioc 0 R from ⟨hr0, hrR⟩), normSq_polar,
        ← ENNReal.ofReal_mul hr0.le]
      congr 1
      ring
    · rw [indicator_of_notMem (fun h => hrR ((polar_mem_triangle_iff hr0 θ).1 h)),
        indicator_of_notMem (fun h : r ∈ Ioc 0 R => hrR h.2), mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, setLIntegral_indicator measurableSet_Ioc,
    inter_eq_left.2 Ioc_subset_Ioi_self, lintegral_Ioc_div_one_sub_sq hR0 hR1, hRsq, angularDensity]

/-- The integral of `1 / (2 (1 - |z|²))` over the triangle is `3 Λ(π/3)`. -/
theorem lintegral_triangle :
    ∫⁻ z in triangle, ENNReal.ofReal (1 / (2 * (1 - Complex.normSq z))) =
      ENNReal.ofReal (3 * lobachevsky (π / 3)) := by
  have hpi := Real.pi_pos
  set G : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (1 / (2 * (1 - Complex.normSq z))) with hG
  have hGm : Measurable G :=
    ENNReal.measurable_ofReal.comp (measurable_const.div
      (measurable_const.mul (measurable_const.sub Complex.continuous_normSq.measurable)))
  have hFm : Measurable (triangle.indicator G) := hGm.indicator measurableSet_triangle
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
  rw [← lintegral_indicator measurableSet_triangle, ← Complex.lintegral_comp_polarCoord_symm,
    htarget, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_symm _ hKm.aemeasurable]
  have hae : ∀ᵐ θ ∂(volume.restrict (Ioo (-π) π)),
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r • triangle.indicator G
        (Complex.polarCoord.symm (r, θ))) = ENNReal.ofReal (angularDensity θ) := by
    filter_upwards [ae_restrict_of_ae ae_half_lt_maxCos] with θ hθ
    rw [← lintegral_ray hθ]
    refine lintegral_congr fun r => ?_
    rw [Complex.polarCoord_symm_apply, smul_eq_mul]
  have hint : IntegrableOn angularDensity (Ioo (-π) π) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).1
      (intervalIntegrable_angularDensity (-π) π)
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall angularDensity_nonneg), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith), integral_angularDensity]

/-- The region of the upper half-space over the triangle with vertices the cube roots of unity
and outside the unit ball has hyperbolic volume `3 Λ(π/3)`. -/
theorem volume_tetrahedron :
    volume {p : UpperHalfSpace | p.z ∈ convexHull ℝ {z : ℂ | z ^ 3 = 1} ∧
        1 ≤ Complex.normSq p.z + p.t ^ 2} = ENNReal.ofReal (3 * lobachevsky (π / 3)) := by
  rw [volume_eq_lintegral_triangle, lintegral_triangle]

/-! ### The region inside the unit ball -/

/-- The closed disc of radius `1/2` lies in the triangle. -/
theorem closedBall_subset_triangle : Metric.closedBall (0 : ℂ) (1 / 2) ⊆ triangle := by
  intro z hz
  have h3 := sqrt_three_sq
  rw [mem_closedBall_zero_iff, Complex.norm_def, Real.sqrt_le_left (by norm_num),
    Complex.normSq_apply] at hz
  have e : (√3 * z.im) ^ 2 = 3 * z.im ^ 2 := by rw [mul_pow, h3]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (z.re + 1 / 2), sq_nonneg z.im]
  · nlinarith [sq_nonneg (√3 * z.re - z.im), sq_nonneg (z.re + √3 * z.im - 1)]
  · nlinarith [sq_nonneg (√3 * z.re + z.im), sq_nonneg (z.re - √3 * z.im - 1)]

/-- The region over the triangle with vertices the cube roots of unity and inside the unit ball
has infinite hyperbolic volume. -/
theorem volume_inside_eq_top :
    volume {p : UpperHalfSpace | p.z ∈ convexHull ℝ {z : ℂ | z ^ 3 = 1} ∧
        Complex.normSq p.z + p.t ^ 2 ≤ 1} = ⊤ := by
  rw [convexHull_cubeRoots]
  refine top_unique ?_
  rw [← volume_setOf_mem_and_t_le (A := Metric.closedBall (0 : ℂ) (1 / 2))
    Metric.isClosed_closedBall.measurableSet
    (Metric.measure_closedBall_pos volume _ (by norm_num)).ne' (b := 1 / 2) (by norm_num)]
  refine measure_mono fun p hp => ⟨closedBall_subset_triangle hp.1, ?_⟩
  have h1 := hp.1
  rw [mem_closedBall_zero_iff, Complex.norm_def, Real.sqrt_le_left (by norm_num)] at h1
  have h2 : p.t ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ p.t_pos.le hp.2 2
  norm_num at h1 h2
  linarith

/-! ### The symmetries of the tetrahedron -/

section Symmetry

open Matrix UpperHalfSpace

/-- Membership in the tetrahedron with vertices `∞` and the cube roots of unity, in
coordinates. -/
theorem mem_tetrahedron_iff (p : UpperHalfSpace) :
    p ∈ {p : UpperHalfSpace | p.z ∈ convexHull ℝ {z : ℂ | z ^ 3 = 1} ∧
        1 ≤ Complex.normSq p.z + p.t ^ 2} ↔
      (-1 / 2 ≤ p.z.re ∧ p.z.re + √3 * p.z.im ≤ 1 ∧ p.z.re - √3 * p.z.im ≤ 1) ∧
        1 ≤ p.z.re ^ 2 + p.z.im ^ 2 + p.t ^ 2 := by
  rw [Set.mem_ofPred_eq, convexHull_cubeRoots, Complex.normSq_apply]
  simp only [triangle, Set.mem_ofPred_eq, sq]

/-- The matrix `(1 / (i√3)) [[1, 2], [1, -1]]` of `SL(2, ℂ)`, whose Möbius transformation
`z ↦ (z + 2) / (z - 1)` exchanges `∞` with `1` and the two other cube roots of unity. -/
noncomputable def vertexSwap : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![⟨0, -(1 / √3)⟩, ⟨0, -(2 / √3)⟩; ⟨0, -(1 / √3)⟩, ⟨0, 1 / √3⟩], by
    have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h0 : (√3 : ℝ) ≠ 0 := by positivity
    rw [Matrix.det_fin_two_of]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.one_re]
      field_simp
      nlinarith
    · simp only [Complex.sub_im, Complex.mul_im, Complex.one_im]
      ring⟩

theorem vertexSwap_00 : vertexSwap 0 0 = ⟨0, -(1 / √3)⟩ := rfl
theorem vertexSwap_01 : vertexSwap 0 1 = ⟨0, -(2 / √3)⟩ := rfl
theorem vertexSwap_10 : vertexSwap 1 0 = ⟨0, -(1 / √3)⟩ := rfl
theorem vertexSwap_11 : vertexSwap 1 1 = ⟨0, 1 / √3⟩ := rfl

theorem denom_vertexSwap (p : UpperHalfSpace) :
    denom vertexSwap p = ((p.z.re - 1) ^ 2 + p.z.im ^ 2 + p.t ^ 2) / 3 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : (√3 : ℝ) ≠ 0 := by positivity
  rw [denom, vertexSwap_10, vertexSwap_11]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  field_simp
  nlinarith

theorem vertexSwap_smul_t (p : UpperHalfSpace) :
    (vertexSwap • p).t = 3 * p.t / ((p.z.re - 1) ^ 2 + p.z.im ^ 2 + p.t ^ 2) := by
  rw [smul_t, denom_vertexSwap]
  have hpos : 0 < (p.z.re - 1) ^ 2 + p.z.im ^ 2 + p.t ^ 2 := by
    have := p.t_pos
    positivity
  field_simp

theorem vertexSwap_smul_re (p : UpperHalfSpace) :
    (vertexSwap • p).z.re = (p.z.re ^ 2 + p.z.im ^ 2 + p.t ^ 2 + p.z.re - 2) /
      ((p.z.re - 1) ^ 2 + p.z.im ^ 2 + p.t ^ 2) := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : (√3 : ℝ) ≠ 0 := by positivity
  have hpos : 0 < (p.z.re - 1) ^ 2 + p.z.im ^ 2 + p.t ^ 2 := by
    have := p.t_pos
    positivity
  rw [smul_z, Complex.div_ofReal_re, denom_vertexSwap, vertexSwap_00, vertexSwap_01,
    vertexSwap_10, vertexSwap_11]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
  field_simp
  nlinarith

theorem vertexSwap_smul_im (p : UpperHalfSpace) :
    (vertexSwap • p).z.im = -(3 * p.z.im) / ((p.z.re - 1) ^ 2 + p.z.im ^ 2 + p.t ^ 2) := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : (√3 : ℝ) ≠ 0 := by positivity
  have hpos : 0 < (p.z.re - 1) ^ 2 + p.z.im ^ 2 + p.t ^ 2 := by
    have := p.t_pos
    positivity
  rw [smul_z, Complex.div_ofReal_im, denom_vertexSwap, vertexSwap_00, vertexSwap_01,
    vertexSwap_10, vertexSwap_11]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
  field_simp
  linear_combination p.z.im * h3

/-- The Möbius transformation of `vertexSwap` maps the regular ideal tetrahedron into itself. -/
theorem vertexSwap_smul_mem {p : UpperHalfSpace}
    (hp : p ∈ {p : UpperHalfSpace | p.z ∈ convexHull ℝ {z : ℂ | z ^ 3 = 1} ∧
        1 ≤ Complex.normSq p.z + p.t ^ 2}) :
    vertexSwap • p ∈ {p : UpperHalfSpace | p.z ∈ convexHull ℝ {z : ℂ | z ^ 3 = 1} ∧
      1 ≤ Complex.normSq p.z + p.t ^ 2} := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [mem_tetrahedron_iff] at hp ⊢
  obtain ⟨⟨h1, h2, h3'⟩, h4⟩ := hp
  have hpos : 0 < (p.z.re - 1) ^ 2 + p.z.im ^ 2 + p.t ^ 2 := by
    have := p.t_pos
    positivity
  rw [vertexSwap_smul_re, vertexSwap_smul_im, vertexSwap_smul_t]
  set E := (p.z.re - 1) ^ 2 + p.z.im ^ 2 + p.t ^ 2 with hE
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [le_div_iff₀ hpos]
    nlinarith
  · rw [← sub_nonneg]
    have e : 1 - ((p.z.re ^ 2 + p.z.im ^ 2 + p.t ^ 2 + p.z.re - 2) / E +
        √3 * (-(3 * p.z.im) / E)) = 3 * (1 - p.z.re + √3 * p.z.im) / E := by
      field_simp
      rw [hE]
      ring
    rw [e]
    exact div_nonneg (by linarith) hpos.le
  · rw [← sub_nonneg]
    have e : 1 - ((p.z.re ^ 2 + p.z.im ^ 2 + p.t ^ 2 + p.z.re - 2) / E -
        √3 * (-(3 * p.z.im) / E)) = 3 * (1 - p.z.re - √3 * p.z.im) / E := by
      field_simp
      rw [hE]
      ring
    rw [e]
    exact div_nonneg (by linarith) hpos.le
  · rw [← sub_nonneg]
    have e : ((p.z.re ^ 2 + p.z.im ^ 2 + p.t ^ 2 + p.z.re - 2) / E) ^ 2 +
        (-(3 * p.z.im) / E) ^ 2 + (3 * p.t / E) ^ 2 - 1 = 3 * (2 * p.z.re + 1) / E := by
      field_simp
      rw [hE]
      ring
    rw [e]
    exact div_nonneg (by linarith) hpos.le

/-- The Möbius transformation of `vertexSwap` is an involution. -/
theorem vertexSwap_smul_smul (p : UpperHalfSpace) : vertexSwap • vertexSwap • p = p := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : (√3 : ℝ) ≠ 0 := by positivity
  have hsq : vertexSwap * vertexSwap = -1 := by
    apply Subtype.ext
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [vertexSwap, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;>
      field_simp <;> nlinarith
  rw [← mul_smul, hsq, sl_neg_smul, one_smul]

/-- The Möbius transformation of `vertexSwap` maps the regular ideal tetrahedron onto itself. -/
theorem image_moebius_vertexSwap :
    moebius vertexSwap '' {p : UpperHalfSpace | p.z ∈ convexHull ℝ {z : ℂ | z ^ 3 = 1} ∧
        1 ≤ Complex.normSq p.z + p.t ^ 2} =
      {p : UpperHalfSpace | p.z ∈ convexHull ℝ {z : ℂ | z ^ 3 = 1} ∧
        1 ≤ Complex.normSq p.z + p.t ^ 2} := by
  refine Set.Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact vertexSwap_smul_mem hp
  · exact ⟨vertexSwap • p, vertexSwap_smul_mem hp, vertexSwap_smul_smul p⟩

/-! ### The rotation of order three -/

/-- The matrix `diag (e^{iπ/3}, e^{-iπ/3})` of `SL(2, ℂ)`, whose Möbius transformation is the
rotation `z ↦ e^{2πi/3} z` about the vertical axis. -/
noncomputable def vertexRotation : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![⟨1 / 2, √3 / 2⟩, 0; 0, ⟨1 / 2, -(√3 / 2)⟩], by
    have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [Matrix.det_fin_two_of]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.one_re, mul_zero, sub_zero]
      nlinarith
    · simp only [Complex.mul_im, Complex.one_im, mul_zero, sub_zero]
      ring⟩

theorem vertexRotation_00 : vertexRotation 0 0 = ⟨1 / 2, √3 / 2⟩ := rfl
theorem vertexRotation_01 : vertexRotation 0 1 = 0 := rfl
theorem vertexRotation_10 : vertexRotation 1 0 = 0 := rfl
theorem vertexRotation_11 : vertexRotation 1 1 = ⟨1 / 2, -(√3 / 2)⟩ := rfl

theorem denom_vertexRotation (p : UpperHalfSpace) : denom vertexRotation p = 1 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [denom, vertexRotation_10, vertexRotation_11]
  simp only [zero_mul, zero_add, map_zero, Complex.normSq_apply]
  nlinarith

theorem vertexRotation_smul_t (p : UpperHalfSpace) : (vertexRotation • p).t = p.t := by
  rw [smul_t, denom_vertexRotation, div_one]

theorem vertexRotation_smul_z (p : UpperHalfSpace) :
    (vertexRotation • p).z = ⟨-1 / 2, √3 / 2⟩ * p.z := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [smul_z, denom_vertexRotation, vertexRotation_00, vertexRotation_01, vertexRotation_10,
    vertexRotation_11]
  apply Complex.ext
  · simp only [Complex.ofReal_one, div_one, zero_mul, zero_add, add_zero, map_zero, mul_zero,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    linear_combination (-p.z.re / 4) * h3
  · simp only [Complex.ofReal_one, div_one, zero_mul, zero_add, add_zero, map_zero, mul_zero,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    linear_combination (-p.z.im / 4) * h3

/-- The rotation maps the regular ideal tetrahedron into itself. -/
theorem vertexRotation_smul_mem {p : UpperHalfSpace}
    (hp : p ∈ {p : UpperHalfSpace | p.z ∈ convexHull ℝ {z : ℂ | z ^ 3 = 1} ∧
        1 ≤ Complex.normSq p.z + p.t ^ 2}) :
    vertexRotation • p ∈ {p : UpperHalfSpace | p.z ∈ convexHull ℝ {z : ℂ | z ^ 3 = 1} ∧
      1 ≤ Complex.normSq p.z + p.t ^ 2} := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [mem_tetrahedron_iff] at hp ⊢
  obtain ⟨⟨h1, h2, h3'⟩, h4⟩ := hp
  rw [vertexRotation_smul_z, vertexRotation_smul_t]
  simp only [Complex.mul_re, Complex.mul_im]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- The rotation has order three. -/
theorem vertexRotation_smul_smul_smul (p : UpperHalfSpace) :
    vertexRotation • vertexRotation • vertexRotation • p = p := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine UpperHalfSpace.ext ?_ ?_
  · rw [vertexRotation_smul_z, vertexRotation_smul_z, vertexRotation_smul_z]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im]
      linear_combination (3 * p.z.re / 8 + √3 * p.z.im / 8) * h3
    · simp only [Complex.mul_re, Complex.mul_im]
      linear_combination (3 * p.z.im / 8 - √3 * p.z.re / 8) * h3
  · rw [vertexRotation_smul_t, vertexRotation_smul_t, vertexRotation_smul_t]

/-- The rotation maps the regular ideal tetrahedron onto itself. -/
theorem image_moebius_vertexRotation :
    moebius vertexRotation '' {p : UpperHalfSpace | p.z ∈ convexHull ℝ {z : ℂ | z ^ 3 = 1} ∧
        1 ≤ Complex.normSq p.z + p.t ^ 2} =
      {p : UpperHalfSpace | p.z ∈ convexHull ℝ {z : ℂ | z ^ 3 = 1} ∧
        1 ≤ Complex.normSq p.z + p.t ^ 2} := by
  refine Set.Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact vertexRotation_smul_mem hp
  · exact ⟨vertexRotation • vertexRotation • p,
      vertexRotation_smul_mem (vertexRotation_smul_mem hp), vertexRotation_smul_smul_smul p⟩

/-! ### The ideal vertices -/

/-- A point of the triangle on the unit circle is a cube root of unity. -/
theorem pow_three_of_mem_triangle_of_normSq {z : ℂ} (hz : z ∈ triangle)
    (h : Complex.normSq z = 1) : z ^ 3 = 1 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨h1, h2, h3'⟩ := hz
  rw [Complex.normSq_apply] at h
  have ha : 0 ≤ 1 + 2 * z.re := by linarith
  have hb : 0 ≤ 1 - z.re - √3 * z.im := by linarith
  have hc : 0 ≤ 1 - z.re + √3 * z.im := by linarith
  have e : (√3 * z.im) ^ 2 = 3 * z.im ^ 2 := by rw [mul_pow, h3]
  have hsum : (1 + 2 * z.re) * (1 - z.re - √3 * z.im) + (1 + 2 * z.re) * (1 - z.re + √3 * z.im) +
      (1 - z.re - √3 * z.im) * (1 - z.re + √3 * z.im) = 0 := by nlinarith
  have hab : (1 + 2 * z.re) * (1 - z.re - √3 * z.im) = 0 := by
    nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc]
  have hac : (1 + 2 * z.re) * (1 - z.re + √3 * z.im) = 0 := by
    nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc]
  have hbc : (1 - z.re - √3 * z.im) * (1 - z.re + √3 * z.im) = 0 := by
    nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc]
  have key : z.re ^ 3 - 3 * z.re * z.im ^ 2 = 1 ∧ 3 * z.re ^ 2 * z.im - z.im ^ 3 = 0 := by
    rcases mul_eq_zero.1 hab with h0 | h0
    · rcases mul_eq_zero.1 hbc with h0' | h0'
      · have hx : z.re = -1 / 2 := by linarith
        have hy : √3 * z.im = 3 / 2 := by linarith
        have hy2 : z.im ^ 2 = 3 / 4 := by nlinarith
        constructor
        · rw [hx, hy2]; norm_num
        · have : z.im * (3 * z.re ^ 2 - z.im ^ 2) = 0 := by rw [hx, hy2]; norm_num
          linarith
      · have hx : z.re = -1 / 2 := by linarith
        have hy : √3 * z.im = -(3 / 2) := by linarith
        have hy2 : z.im ^ 2 = 3 / 4 := by nlinarith
        constructor
        · rw [hx, hy2]; norm_num
        · have : z.im * (3 * z.re ^ 2 - z.im ^ 2) = 0 := by rw [hx, hy2]; norm_num
          linarith
    · rcases mul_eq_zero.1 hac with h0' | h0'
      · have hx : z.re = -1 / 2 := by linarith
        have hy : √3 * z.im = 3 / 2 := by linarith
        have hy2 : z.im ^ 2 = 3 / 4 := by nlinarith
        constructor
        · rw [hx, hy2]; norm_num
        · have : z.im * (3 * z.re ^ 2 - z.im ^ 2) = 0 := by rw [hx, hy2]; norm_num
          linarith
      · have hx : z.re = 1 := by linarith
        have hy : √3 * z.im = 0 := by linarith
        have hy0 : z.im = 0 := by
          rcases mul_eq_zero.1 hy with h' | h'
          · exact absurd h' (by positivity)
          · exact h'
        constructor
        · rw [hx, hy0]; norm_num
        · rw [hx, hy0]; norm_num
  apply Complex.ext
  · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.one_re]
    linarith [key.1]
  · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.one_im]
    linarith [key.2]

/-- The ideal vertices of the regular ideal tetrahedron in the boundary plane: the points of
the boundary plane that are approached by points of the tetrahedron of arbitrarily small height
are exactly the three cube roots of unity. -/
theorem exists_mem_near_iff (z : ℂ) :
    (∀ ε > 0, ∃ p ∈ {p : UpperHalfSpace | p.z ∈ convexHull ℝ {z : ℂ | z ^ 3 = 1} ∧
        1 ≤ Complex.normSq p.z + p.t ^ 2},
      ‖p.z - z‖ < ε ∧ p.t < ε) ↔ z ^ 3 = 1 := by
  constructor
  · intro h
    have hz : z ∈ triangle := by
      rw [← isClosed_triangle.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨p, hp, hpz, -⟩ := h ε hε
      rw [Set.mem_ofPred_eq, convexHull_cubeRoots] at hp
      exact ⟨p.z, hp.1, by rwa [dist_comm, dist_eq_norm]⟩
    refine pow_three_of_mem_triangle_of_normSq hz (le_antisymm (normSq_le_one_of_mem_triangle hz)
      ?_)
    by_contra hlt
    rw [not_le, Complex.normSq_eq_norm_sq] at hlt
    have hn0 : 0 ≤ ‖z‖ := norm_nonneg z
    have hn1 : ‖z‖ < 1 := by nlinarith
    obtain ⟨p, hp, hpz, hpt⟩ := h ((1 - ‖z‖) / 3) (by linarith)
    rw [Set.mem_ofPred_eq, Complex.normSq_eq_norm_sq] at hp
    have h1 : ‖p.z‖ ≤ ‖z‖ + (1 - ‖z‖) / 3 := by
      have := norm_sub_norm_le p.z z
      linarith
    have h2 : 0 ≤ ‖p.z‖ := norm_nonneg _
    have h3 := p.t_pos
    nlinarith [hp.2]
  · intro hz ε hε
    have hn : Complex.normSq z = 1 := by
      have h1 : ‖z‖ ^ 3 = 1 := by rw [← norm_pow, hz, norm_one]
      have h2 : ‖z‖ = 1 := by
        have h0 : 0 ≤ ‖z‖ := norm_nonneg z
        nlinarith [sq_nonneg (‖z‖ - 1), sq_nonneg (‖z‖ + 1)]
      rw [Complex.normSq_eq_norm_sq, h2, one_pow]
    refine ⟨UpperHalfSpace.mk z (ε / 2) (by linarith), ?_, ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, convexHull_cubeRoots]
      refine ⟨mem_triangle_of_pow_three hz, ?_⟩
      change 1 ≤ Complex.normSq z + (ε / 2) ^ 2
      rw [hn]
      nlinarith [sq_nonneg (ε / 2)]
    · change ‖z - z‖ < ε
      simpa using hε
    · change ε / 2 < ε
      linarith

end Symmetry

end TetrahedronAux

/-! ### The largest volume -/

section Maximum

open Real

/-- On `[0, 5π/6]` the Lobachevsky function is largest at `π/6`: its derivative `-log |2 sin θ|`
is nonnegative up to `π/6` and nonpositive from there to `5π/6`. -/
theorem lobachevsky_le_lobachevsky_pi_div_six {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 5 * π / 6) :
    lobachevsky θ ≤ lobachevsky (π / 6) := by
  have h := integral_log_abs_two_mul_sin_eq_sub (π / 6) θ
  rcases le_total (π / 6) θ with hθ | hθ
  · have hnn : 0 ≤ ∫ t in (π / 6)..θ, log |2 * sin t| := by
      refine intervalIntegral.integral_nonneg hθ fun u hu => ?_
      have hs : 1 / 2 ≤ sin u := by
        rcases le_total u (π / 2) with hu2 | hu2
        · have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π / 6) (y := u)
            (by linarith [pi_pos]) hu2 hu.1
          rwa [Real.sin_pi_div_six] at this
        · have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π / 6) (y := π - u)
            (by linarith [pi_pos]) (by linarith) (by linarith [hu.2])
          rwa [Real.sin_pi_div_six, Real.sin_pi_sub] at this
      refine Real.log_nonneg ?_
      rw [abs_of_nonneg (by linarith)]
      linarith
    linarith
  · have hnp : 0 ≤ ∫ t in θ..(π / 6), -log |2 * sin t| := by
      refine intervalIntegral.integral_nonneg hθ fun u hu => ?_
      have hs0 : 0 ≤ sin u := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hu.1])
        (by linarith [hu.2, pi_pos])
      have hs : sin u ≤ 1 / 2 := by
        have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := u) (y := π / 6)
          (by linarith [hu.1, pi_pos]) (by linarith [pi_pos]) hu.2
        rwa [Real.sin_pi_div_six] at this
      refine neg_nonneg.2 (Real.log_nonpos (abs_nonneg _) ?_)
      rw [abs_of_nonneg (by linarith)]
      linarith
    rw [intervalIntegral.integral_neg] at hnp
    rw [integral_symm] at h
    linarith

/-- For two positive angles of sum less than `π`, the sum of the values of the Lobachevsky
function is at most twice the value at their mean. -/
theorem lobachevsky_add_le_two_mul {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (h : α + β < π) :
    lobachevsky α + lobachevsky β ≤ 2 * lobachevsky ((α + β) / 2) := by
  wlog hab : α ≤ β generalizing α β
  · have h' := this hβ hα (by linarith) (le_of_not_ge hab)
    rw [add_comm β α] at h'
    linarith
  have hd : 0 ≤ (β - α) / 2 := by linarith
  have h1 := integral_log_abs_two_mul_sin_eq_sub α ((α + β) / 2)
  have h2 := integral_log_abs_two_mul_sin_eq_sub ((α + β) / 2) β
  have e1 : ∫ u in ((α + β) / 2)..β, log |2 * sin u| =
      ∫ s in (0 : ℝ)..(β - α) / 2, log |2 * sin ((α + β) / 2 + s)| := by
    have h' := integral_comp_add_left (a := 0) (b := (β - α) / 2)
      (fun u : ℝ => log |2 * sin u|) ((α + β) / 2)
    rw [h']
    congr 1 <;> ring
  have e2 : ∫ u in α..((α + β) / 2), log |2 * sin u| =
      ∫ s in (0 : ℝ)..(β - α) / 2, log |2 * sin ((α + β) / 2 - s)| := by
    have h' := integral_comp_sub_left (a := 0) (b := (β - α) / 2)
      (fun u : ℝ => log |2 * sin u|) ((α + β) / 2)
    rw [h']
    congr 1 <;> ring
  have i1 : IntervalIntegrable (fun s : ℝ => log |2 * sin ((α + β) / 2 - s)|) volume 0
      ((β - α) / 2) := by
    have h' := (intervalIntegrable_log_abs_two_mul_sin ((α + β) / 2) α).comp_sub_left
      ((α + β) / 2)
    have e : (α + β) / 2 - α = (β - α) / 2 := by ring
    simpa [e] using h'
  have i2 : IntervalIntegrable (fun s : ℝ => log |2 * sin ((α + β) / 2 + s)|) volume 0
      ((β - α) / 2) := by
    have h' := (intervalIntegrable_log_abs_two_mul_sin ((α + β) / 2) β).comp_add_left
      ((α + β) / 2)
    have e : β - (α + β) / 2 = (β - α) / 2 := by ring
    simpa [e] using h'
  have key : ∫ s in (0 : ℝ)..(β - α) / 2, log |2 * sin ((α + β) / 2 - s)| ≤
      ∫ s in (0 : ℝ)..(β - α) / 2, log |2 * sin ((α + β) / 2 + s)| := by
    refine intervalIntegral.integral_mono_on hd i1 i2 fun s hs => ?_
    have hsm : 0 < sin ((α + β) / 2 - s) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.2]) (by linarith [hs.1])
    have hcos : 0 ≤ cos ((α + β) / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hsin : 0 ≤ sin s :=
      Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2])
    have hle : sin ((α + β) / 2 - s) ≤ sin ((α + β) / 2 + s) := by
      rw [Real.sin_sub, Real.sin_add]
      nlinarith [mul_nonneg hcos hsin]
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  linarith

/-- The sum `Λ(α) + Λ(β) + Λ(γ)` over the triples of positive angles of sum `π` is largest at
`α = β = γ = π/3`, where it is `3 Λ(π/3)`. -/
theorem lobachevsky_add_add_le {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (h : α + β + γ = π) :
    lobachevsky α + lobachevsky β + lobachevsky γ ≤ 3 * lobachevsky (π / 3) := by
  have h1 := lobachevsky_add_le_two_mul hα hβ (by linarith)
  have e : (α + β) / 2 = -(γ / 2 + π / 2) + π := by linarith
  rw [e, lobachevsky_add_pi, lobachevsky_neg] at h1
  have h2 := lobachevsky_two_mul (γ / 2)
  rw [show 2 * (γ / 2) = γ by ring] at h2
  have h3 := lobachevsky_le_lobachevsky_pi_div_six (θ := γ / 2) (by linarith)
    (by linarith [pi_pos])
  have h4 := lobachevsky_pi_div_six
  linarith

end Maximum

end Hyperbolic
