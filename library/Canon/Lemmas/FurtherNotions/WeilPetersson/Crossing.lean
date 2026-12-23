/-
The primitive of a term of the series over the translates of a geodesic.
-/
import Canon.Lemmas.FurtherNotions.WeilPetersson.AxisSide
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The primitive at a geodesic

Let `A` and `B` generate the translations along two geodesics of the upper half-plane.  The function
`killing B z / killing A z ^ 2` has a primitive with imaginary part `crossing A B`.  On each side of
the axis of `A` this tends to a constant, as fast as `axisWeight A` tends to `0`; the two constants
differ by `2 π` times the trace of `A B`.

## Main statements

* `FurtherNotions.WeilPetersson.hasDerivAt_crossing`: the primitive.
* `FurtherNotions.WeilPetersson.abs_crossing_sub_le`: the limit on the left.
* `FurtherNotions.WeilPetersson.abs_crossing_add_le`: the limit on the right.
-/

open Complex Matrix Set Filter Topology
open scoped MatrixGroups UpperHalfPlane

noncomputable section

namespace FurtherNotions.WeilPetersson

variable {A B : Matrix (Fin 2) (Fin 2) ℝ}

/-- The signed distance along a path. -/
theorem hasDerivAt_axisSinh (hA : A 0 0 + A 1 1 = 0) {γ : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hγ : HasDerivAt γ v t) (ht : 0 < (γ t).im) :
    HasDerivAt (fun t => axisSinh A (γ t))
      (((killing A (γ t)).re * v.im - (killing A (γ t)).im * v.re) / (γ t).im ^ 2) t := by
  have hA' : A 1 1 = -A 0 0 := by linear_combination hA
  have hre : HasDerivAt (fun t => (γ t).re) v.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hγ
  have him : HasDerivAt (fun t => (γ t).im) v.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hγ
  have h := ((((hre.pow 2).add (him.pow 2)).const_mul (A 1 0)).add
    (hre.const_mul (A 1 1 - A 0 0))).sub_const (A 0 1) |>.div him ht.ne'
  refine (h.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv ?_
  · simp [axisSinh]
  · rw [killing_re, killing_im, hA']
    simp
    field_simp
    ring

/-- The imaginary part of a primitive of `killing B z / killing A z ^ 2`. -/
def crossing (A B : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) : ℝ :=
  2 * (A * B).trace * (Real.arctan (axisSinh A z) + axisSinh A z / (1 + axisSinh A z ^ 2)) -
    axisSinh B z / (1 + axisSinh A z ^ 2)

/-- The primitive along a path. -/
theorem hasDerivAt_crossing (hA : A 0 0 + A 1 1 = 0) (hA2 : 4 * A.det = -1)
    (hB : B 0 0 + B 1 1 = 0) {γ : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hγ : HasDerivAt γ v t) (ht : 0 < (γ t).im) :
    HasDerivAt (fun t => crossing A B (γ t))
      (killing B (γ t) / killing A (γ t) ^ 2 * v).im t := by
  have hs := hasDerivAt_axisSinh hA hγ ht
  have hs' := hasDerivAt_axisSinh hB hγ ht
  have hpos : 0 < 1 + axisSinh A (γ t) ^ 2 := by positivity
  have hd : HasDerivAt (fun t => 1 + axisSinh A (γ t) ^ 2) (2 * axisSinh A (γ t) *
      (((killing A (γ t)).re * v.im - (killing A (γ t)).im * v.re) / (γ t).im ^ 2)) t :=
    ((hs.pow 2).const_add 1).congr_deriv (by norm_num)
  have h := ((hs.arctan.add (hs.div hd hpos.ne')).const_mul (2 * (A * B).trace)).sub
    (hs'.div hd hpos.ne')
  refine h.congr_deriv ?_
  have htr := two_mul_trace_mul hA hB ht
  have hn := normSq_killing hA hA2 ht
  rw [normSq_apply] at hn
  have hne : killing A (γ t) ≠ 0 := killing_ne_zero hA hA2 ht
  have hq : (killing B (γ t) / killing A (γ t) ^ 2 * v).im =
      (killing B (γ t) * (starRingEnd ℂ (killing A (γ t))) ^ 2 * v).im /
        ((γ t).im ^ 2 * (1 + axisSinh A (γ t) ^ 2)) ^ 2 := by
    rw [← hn, ← normSq_apply, ← Complex.div_ofReal_im]
    congr 1
    rw [ofReal_pow, ← mul_conj]
    have := (map_ne_zero (starRingEnd ℂ)).2 hne
    field_simp
  rw [hq, htr]
  set s := axisSinh A (γ t)
  set s' := axisSinh B (γ t)
  set y := (γ t).im
  have hy : y ≠ 0 := ht.ne'
  simp only [pow_two, mul_im, mul_re, conj_re, conj_im]
  have hpos' : 1 + s * s ≠ 0 := by rw [← pow_two]; exact hpos.ne'
  field_simp
  linear_combination ((killing B (γ t)).re * v.im - (killing B (γ t)).im * v.re) * hn

/-- How fast the angle at the end of a geodesic tends to its limit. -/
theorem arctan_add_div_bound {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ Real.pi / 2 - (Real.arctan s + s / (1 + s ^ 2)) ∧
      Real.pi / 2 - (Real.arctan s + s / (1 + s ^ 2)) ≤ 2 / ((1 + s) * (1 + s ^ 2)) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => Real.pi / 2 - (Real.arctan x + x / (1 + x ^ 2)))
      (-2 / (1 + x ^ 2) ^ 2) x := fun x => by
    have hpos : 1 + x ^ 2 ≠ 0 := by positivity
    have h := ((Real.hasDerivAt_arctan x).add ((hasDerivAt_id x).div
      (((hasDerivAt_id x).pow 2).const_add 1) hpos)).const_sub (Real.pi / 2)
    refine h.congr_deriv ?_
    simp
    field_simp
    ring
  have hr : ∀ x : ℝ, 0 ≤ x → HasDerivAt (fun x : ℝ => 2 / ((1 + x) * (1 + x ^ 2)))
      (-2 * (1 + 2 * x + 3 * x ^ 2) / ((1 + x) * (1 + x ^ 2)) ^ 2) x := fun x hx => by
    have hpos : (1 + x) * (1 + x ^ 2) ≠ 0 := by positivity
    have h := (hasDerivAt_const x (2 : ℝ)).div (((hasDerivAt_id x).const_add 1).mul
      (((hasDerivAt_id x).pow 2).const_add 1)) hpos
    refine h.congr_deriv ?_
    simp
    field_simp
    ring
  have hi : Tendsto (fun x : ℝ => 2 * x⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (2 : ℝ)
  have h0 : Tendsto (fun x : ℝ => Real.pi / 2 - (Real.arctan x + x / (1 + x ^ 2))) atTop
      (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => x / (1 + x ^ 2)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
        ((eventually_gt_atTop 0).mono fun x hx => by positivity)
        ((eventually_gt_atTop 0).mono fun x hx => ?_)
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hx]
      nlinarith
    simpa using (((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).add h2).const_sub
      (Real.pi / 2))
  have h1 : Tendsto (fun x : ℝ => 2 / ((1 + x) * (1 + x ^ 2))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
      ((eventually_gt_atTop 0).mono fun x hx => by positivity)
      ((eventually_gt_atTop 0).mono fun x hx => ?_)
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hx]
    nlinarith [pow_pos hx 2, pow_pos hx 3]
  have a0 : AntitoneOn (fun x : ℝ => Real.pi / 2 - (Real.arctan x + x / (1 + x ^ 2))) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt) fun x _ => ?_
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have a1 : AntitoneOn (fun x : ℝ => 2 / ((1 + x) * (1 + x ^ 2)) -
      (Real.pi / 2 - (Real.arctan x + x / (1 + x ^ 2)))) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun x hx => ((hr x hx).sub (hd x)).continuousAt.continuousWithinAt)
      (fun x hx => ((hr x (interior_subset hx)).sub (hd x)).hasDerivWithinAt) fun x hx => ?_
    have hx : 0 ≤ x := interior_subset hx
    rw [sub_nonpos, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg x, pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5, pow_nonneg hx 6]
  have key : ∀ {f : ℝ → ℝ}, AntitoneOn f (Ici 0) → Tendsto f atTop (𝓝 0) → 0 ≤ f s :=
    fun ha ht => le_of_tendsto ht ((eventually_ge_atTop s).mono fun x hx => ha hs (hs.trans hx) hx)
  exact ⟨key a0 h0, sub_nonneg.1 (key a1 (by simpa using h1.sub h0))⟩

/-- The trace of the product of two generators, bounded by the distances from their axes. -/
theorem abs_two_mul_trace_mul_le (hA : A 0 0 + A 1 1 = 0) (hA2 : 4 * A.det = -1)
    (hB : B 0 0 + B 1 1 = 0) (hB2 : 4 * B.det = -1) {z : ℂ} (hz : 0 < z.im) :
    |2 * (A * B).trace| ≤ 2 * ((1 + |axisSinh A z|) * √(1 + axisSinh B z ^ 2)) := by
  have hn := normSq_killing hA hA2 hz
  have hn' := normSq_killing hB hB2 hz
  rw [normSq_apply] at hn hn'
  set s := axisSinh A z
  set s' := axisSinh B z
  set X := (killing A z).re
  set Y := (killing A z).im
  set X' := (killing B z).re
  set Y' := (killing B z).im
  set K := √(1 + s' ^ 2)
  have hK : K ^ 2 = 1 + s' ^ 2 := Real.sq_sqrt (by positivity)
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have h1 : |(X * X' + Y * Y') / z.im ^ 2| ≤ (1 + |s|) * K := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [div_pow, div_le_iff₀ (by positivity), mul_pow, hK]
    have e : (X * X' + Y * Y') ^ 2 ≤ (X * X + Y * Y) * (X' * X' + Y' * Y') := by
      nlinarith [sq_nonneg (X * Y' - Y * X')]
    rw [hn, hn'] at e
    have e2 : 1 + s ^ 2 ≤ (1 + |s|) ^ 2 := by nlinarith [abs_nonneg s, sq_abs s]
    calc _ ≤ _ := e
      _ = (1 + s ^ 2) * (1 + s' ^ 2) * (z.im ^ 2) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have h2 : |s * s'| ≤ (1 + |s|) * K := by
    rw [abs_mul]
    have : |s'| ≤ K := Real.abs_le_sqrt (by linarith)
    gcongr
    linarith
  rw [two_mul_trace_mul hA hB hz]
  exact (abs_sub _ _).trans (by linarith)

/-- Beyond the axis the primitive is close to its limit. -/
theorem abs_crossing_sub_le (hA : A 0 0 + A 1 1 = 0) (hA2 : 4 * A.det = -1)
    (hB : B 0 0 + B 1 1 = 0) (hB2 : 4 * B.det = -1) {z : ℂ} (hz : 0 < z.im)
    (hs : 0 ≤ axisSinh A z) : |crossing A B z - Real.pi * (A * B).trace| ≤
      5 * √(1 + axisSinh B z ^ 2) * (1 + axisSinh A z ^ 2)⁻¹ := by
  have ht := abs_two_mul_trace_mul_le hA hA2 hB hB2 hz
  obtain ⟨e0, e1⟩ := arctan_add_div_bound hs
  rw [abs_of_nonneg hs] at ht
  rw [crossing]
  set s := axisSinh A z
  set s' := axisSinh B z
  set K := √(1 + s' ^ 2)
  have hs' : |s'| ≤ K := Real.abs_le_sqrt (by linarith)
  set e := Real.pi / 2 - (Real.arctan s + s / (1 + s ^ 2))
  have : 2 * (A * B).trace * (Real.arctan s + s / (1 + s ^ 2)) - s' / (1 + s ^ 2) -
      Real.pi * (A * B).trace = -(2 * (A * B).trace * e) - s' / (1 + s ^ 2) := by
    simp only [e]; ring
  rw [this]
  calc _ ≤ |-(2 * (A * B).trace * e)| + |s' / (1 + s ^ 2)| := abs_sub _ _
    _ = |2 * (A * B).trace| * e + |s'| / (1 + s ^ 2) := by
      rw [abs_neg, abs_mul, abs_of_nonneg e0, abs_div, abs_of_pos (by positivity : 0 < 1 + s ^ 2)]
    _ ≤ 2 * ((1 + s) * K) * (2 / ((1 + s) * (1 + s ^ 2))) + K / (1 + s ^ 2) := by gcongr
    _ = _ := by field_simp; ring

/-- On the right of the axis the limit has the other sign. -/
theorem abs_crossing_add_le (hA : A 0 0 + A 1 1 = 0) (hA2 : 4 * A.det = -1)
    (hB : B 0 0 + B 1 1 = 0) (hB2 : 4 * B.det = -1) {z : ℂ} (hz : 0 < z.im)
    (hs : axisSinh A z ≤ 0) : |crossing A B z + Real.pi * (A * B).trace| ≤
      5 * √(1 + axisSinh B z ^ 2) * (1 + axisSinh A z ^ 2)⁻¹ := by
  have e : axisSinh (-A) z = -axisSinh A z := by
    simp only [axisSinh, Matrix.neg_apply]
    ring
  have e' : crossing (-A) B z = crossing A B z := by
    rw [crossing, crossing, e, Real.arctan_neg, neg_sq, Matrix.neg_mul, Matrix.trace_neg]
    ring
  have h := abs_crossing_sub_le (A := -A) (B := B) (by simpa using by linarith)
    (by rw [Matrix.det_neg]; simpa using hA2) hB hB2 hz (by rw [e]; linarith)
  rwa [e, e', neg_sq, Matrix.neg_mul, Matrix.trace_neg, mul_neg, sub_neg_eq_add] at h

end FurtherNotions.WeilPetersson
