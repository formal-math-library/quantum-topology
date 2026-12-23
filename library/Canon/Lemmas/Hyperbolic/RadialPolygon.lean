/-
The hyperbolic integral over a convex polygon inside a disc, by polar coordinates.
-/
import Canon.Lemmas.Hyperbolic.Lobachevsky.Concavity
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The integral of `1 / (2 (r² - |z|²))` over a polygon

The hyperbolic volume of the region above a hemisphere of radius `r` and over a polygon `S`
contained in its disc is the integral of `1 / (2 (r² - |z|²))` over `S`.  In polar coordinates
about the centre the radial integral is `-¼ log (1 - ρ²/r²)` at the point where the ray leaves
`S`, less the same expression where it enters.  So the integral is a signed sum over the sides,
and the part of a side at signed distance `c` from the centre is expressed by values of the
Lobachevsky function.

* `Hyperbolic.rightTriangleTerm`: the value for the right triangle with the angle `φ` at the
  centre and the adjacent side `r cos d`.
* `Hyperbolic.edgeTerm`: the same in the coordinate along the side.
* `Hyperbolic.lintegral_polygon`: the integral over a polygon as a signed sum over its sides.
-/

noncomputable section

open Real MeasureTheory Set intervalIntegral
open scoped ENNReal ComplexConjugate

namespace Hyperbolic

/-- The integral of `1 / (2 (r² - |z|²))` over the triangle with the centre, the foot of the
perpendicular at distance `r cos d` and the angle `φ` at the centre. -/
def rightTriangleTerm (d φ : ℝ) : ℝ :=
  (lobachevsky (d + φ) - lobachevsky (d - φ) + 2 * lobachevsky (π / 2 - φ)) / 4

/-- The signed integral over the triangle spanned by the centre and the piece of the line at
signed distance `c` between its foot and the point with coordinate `t`. -/
def edgeTerm (r c t : ℝ) : ℝ :=
  rightTriangleTerm (arccos (c / r)) (arctan (t / c))

/-- The term of the degenerate triangle is zero. -/
theorem rightTriangleTerm_zero (d : ℝ) : rightTriangleTerm d 0 = 0 := by
  simp [rightTriangleTerm, lobachevsky_pi_div_two]

/-- The term is odd in the angle. -/
theorem rightTriangleTerm_neg (d φ : ℝ) : rightTriangleTerm d (-φ) = -rightTriangleTerm d φ := by
  have h : lobachevsky (π / 2 - -φ) = -lobachevsky (π / 2 - φ) := by
    rw [← lobachevsky_pi_sub]
    congr 1
    ring
  rw [rightTriangleTerm, rightTriangleTerm, h, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

/-- A line through the centre contributes nothing. -/
theorem edgeTerm_zero_left (r t : ℝ) : edgeTerm r 0 t = 0 := by
  simp [edgeTerm, rightTriangleTerm_zero]

namespace RadialPolygon

/-- The radial primitive of `ρ / (2 (r² - ρ²))`. -/
def radialValue (r ρ : ℝ) : ℝ := -(1 / 4) * log (1 - ρ ^ 2 / r ^ 2)

/-- The radial integral on the line at signed distance `c`, in the direction `φ` from its
normal. -/
def lineDensity (r c φ : ℝ) : ℝ := radialValue r (c / cos φ)

/-- The signed contribution in the direction `φ` of the piece `[lo, hi]` of the line at signed
distance `c`. -/
def crossing (r c lo hi φ : ℝ) : ℝ :=
  if 0 < c / cos φ ∧ c * tan φ ∈ Icc lo hi then c / |c| * lineDensity r c φ else 0

/-! ### Null sets of directions -/

/-- A cosine takes a given value only countably often. -/
theorem countable_setOf_cos_sub_eq (β d : ℝ) : {θ : ℝ | cos (θ - β) = d}.Countable := by
  rcases eq_empty_or_nonempty {θ : ℝ | cos (θ - β) = d} with h | ⟨θ₀, h₀⟩
  · rw [h]
    exact countable_empty
  refine ((countable_range fun k : ℤ => 2 * (k : ℝ) * π + (θ₀ - β) + β).union
    (countable_range fun k : ℤ => 2 * (k : ℝ) * π - (θ₀ - β) + β)).mono ?_
  intro θ hθ
  obtain ⟨k, hk | hk⟩ := cos_eq_cos_iff.1 ((mem_ofPred_eq ▸ h₀).trans (mem_ofPred_eq ▸ hθ).symm)
  · exact Or.inl ⟨k, by linarith⟩
  · exact Or.inr ⟨k, by linarith⟩

/-- A nonzero combination of cosine and sine vanishes only countably often. -/
theorem countable_setOf_add_eq_zero {A B : ℝ} (h : ¬ (A = 0 ∧ B = 0)) :
    {θ : ℝ | A * cos θ + B * sin θ = 0}.Countable := by
  set w : ℂ := ⟨A, B⟩
  have hw : w ≠ 0 := fun h0 => h ⟨congrArg Complex.re h0, congrArg Complex.im h0⟩
  have hA : A = ‖w‖ * cos w.arg := (Complex.norm_mul_cos_arg w).symm
  have hB : B = ‖w‖ * sin w.arg := (Complex.norm_mul_sin_arg w).symm
  refine (countable_setOf_cos_sub_eq w.arg 0).mono fun θ hθ => ?_
  have hθ' : ‖w‖ * cos (θ - w.arg) = 0 := by
    rw [cos_sub]
    have : A * cos θ + B * sin θ = 0 := hθ
    rw [hA, hB] at this
    linarith
  exact (mul_eq_zero.1 hθ').resolve_left (norm_ne_zero_iff.2 hw)

/-! ### The integral along one line -/

/-- Almost everywhere the density of a line is a combination of `log |2 sin|`. -/
theorem ae_lineDensity_eq {r c d : ℝ} (hd : cos d = c / r) :
    lineDensity r c =ᵐ[volume] fun φ => -(1 / 4) * (log |2 * sin (d + φ)| +
      log |2 * sin (d - φ)| - 2 * log |2 * sin (π / 2 - φ)|) := by
  filter_upwards [(countable_setOf_cos_sub_eq (π / 2 - d) 0).ae_notMem volume,
    (countable_setOf_cos_sub_eq (d - π / 2) 0).ae_notMem volume,
    (countable_setOf_cos_sub_eq 0 0).ae_notMem volume] with φ h1 h2 h3
  have hp : sin (d + φ) ≠ 0 := fun h => h1 (by
    show cos (φ - (π / 2 - d)) = 0
    rw [show φ - (π / 2 - d) = (d + φ) - π / 2 by ring, cos_sub_pi_div_two, h])
  have hm : sin (d - φ) ≠ 0 := fun h => h2 (by
    show cos (φ - (d - π / 2)) = 0
    rw [show φ - (d - π / 2) = π / 2 - (d - φ) by ring, cos_pi_div_two_sub, h])
  have hc : cos φ ≠ 0 := fun h => h3 (by simpa using h)
  have hid : 1 - (c / cos φ) ^ 2 / r ^ 2 = sin (d + φ) * sin (d - φ) / cos φ ^ 2 := by
    rw [div_pow, div_div, mul_comm, ← div_div, ← div_pow, ← hd, sin_add, sin_sub]
    field_simp
    linear_combination (cos d ^ 2) * sin_sq_add_cos_sq φ - cos φ ^ 2 * sin_sq_add_cos_sq d
  rw [lineDensity, radialValue, hid, sin_pi_div_two_sub, log_abs, log_abs, log_abs,
    log_mul two_ne_zero hp, log_mul two_ne_zero hm, log_mul two_ne_zero hc,
    log_div (mul_ne_zero hp hm) (pow_ne_zero 2 hc), log_mul hp hm, log_pow]
  push_cast
  ring

/-- The density of a line is integrable over every interval. -/
theorem intervalIntegrable_lineDensity {r c d : ℝ} (hd : cos d = c / r) (a b : ℝ) :
    IntervalIntegrable (lineDensity r c) volume a b := by
  have h1 : IntervalIntegrable (fun φ => log |2 * sin (d + φ)|) volume a b := by
    simpa using
      (intervalIntegrable_log_abs_two_mul_sin (d + a) (d + b)).comp_add_left d
  have h2 : IntervalIntegrable (fun φ => log |2 * sin (d - φ)|) volume a b := by
    simpa using
      (intervalIntegrable_log_abs_two_mul_sin (d - a) (d - b)).comp_sub_left d
  have h3 : IntervalIntegrable (fun φ => log |2 * sin (π / 2 - φ)|) volume a b := by
    simpa using
      (intervalIntegrable_log_abs_two_mul_sin (π / 2 - a) (π / 2 - b)).comp_sub_left (π / 2)
  exact (((h1.add h2).sub (h3.const_mul 2)).const_mul (-(1 / 4))).congr_ae
    (ae_restrict_of_ae (ae_lineDensity_eq hd).symm)

/-- The integral of the density of a line. -/
theorem integral_lineDensity {r c d : ℝ} (hd : cos d = c / r) (a b : ℝ) :
    ∫ φ in a..b, lineDensity r c φ = rightTriangleTerm d b - rightTriangleTerm d a := by
  have h1 : IntervalIntegrable (fun φ => log |2 * sin (d + φ)|) volume a b := by
    simpa using
      (intervalIntegrable_log_abs_two_mul_sin (d + a) (d + b)).comp_add_left d
  have h2 : IntervalIntegrable (fun φ => log |2 * sin (d - φ)|) volume a b := by
    simpa using
      (intervalIntegrable_log_abs_two_mul_sin (d - a) (d - b)).comp_sub_left d
  have h3 : IntervalIntegrable (fun φ => log |2 * sin (π / 2 - φ)|) volume a b := by
    simpa using
      (intervalIntegrable_log_abs_two_mul_sin (π / 2 - a) (π / 2 - b)).comp_sub_left (π / 2)
  rw [intervalIntegral.integral_congr_ae ((ae_lineDensity_eq hd).mono fun t ht _ => ht),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (h1.add h2) (h3.const_mul 2),
    intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    integral_comp_add_left (fun t => log |2 * sin t|) d,
    integral_comp_sub_left (fun t => log |2 * sin t|) d,
    integral_comp_sub_left (fun t => log |2 * sin t|) (π / 2),
    integral_log_abs_two_mul_sin_eq_sub, integral_log_abs_two_mul_sin_eq_sub,
    integral_log_abs_two_mul_sin_eq_sub, rightTriangleTerm, rightTriangleTerm]
  ring

/-- The density of a line has period `π`. -/
theorem lineDensity_add_pi (r c φ : ℝ) : lineDensity r c (φ + π) = lineDensity r c φ := by
  rw [lineDensity, lineDensity, radialValue, radialValue, cos_add_pi, div_neg, neg_sq]

/-- The contribution of a line has period `2π`. -/
theorem periodic_crossing (r c lo hi : ℝ) : Function.Periodic (crossing r c lo hi) (2 * π) := by
  intro φ
  have ht : tan (φ + 2 * π) = tan φ := by
    rw [two_mul, ← add_assoc, tan_add_pi, tan_add_pi]
  simp only [crossing, lineDensity, cos_add_two_pi, ht]

/-- The contribution of a line is integrable over every interval. -/
theorem intervalIntegrable_crossing {r c d : ℝ} (hd : cos d = c / r) (lo hi a b : ℝ) :
    IntervalIntegrable (crossing r c lo hi) volume a b := by
  have hm : MeasurableSet {φ : ℝ | 0 < c / cos φ ∧ c * tan φ ∈ Icc lo hi} := by
    have ht : Measurable fun φ : ℝ => tan φ := by
      simp only [tan_eq_sin_div_cos]
      fun_prop
    exact (measurableSet_lt measurable_const (measurable_const.div measurable_cos)).inter
      ((measurable_const.mul ht) measurableSet_Icc)
  have h : crossing r c lo hi = {φ : ℝ | 0 < c / cos φ ∧ c * tan φ ∈ Icc lo hi}.indicator
      fun φ => c / |c| * lineDensity r c φ := by
    funext φ
    simp only [crossing, indicator_apply, mem_ofPred_eq]
  rw [h]
  exact intervalIntegrable_iff.2
    ((intervalIntegrable_iff.1 ((intervalIntegrable_lineDensity hd a b).const_mul _)).indicator hm)

/-- The integral of the contribution of a line over a full turn. -/
theorem integral_crossing {r c lo hi : ℝ} (hc : c ≠ 0) (hcr : |c / r| ≤ 1) (hlh : lo ≤ hi) :
    ∫ φ in (-π)..π, crossing r c lo hi φ = edgeTerm r c hi - edgeTerm r c lo := by
  have hd : cos (arccos (c / r)) = c / r := cos_arccos (abs_le.1 hcr).1 (abs_le.1 hcr).2
  have hi' : ∀ a b, IntervalIntegrable (crossing r c lo hi) volume a b :=
    intervalIntegrable_crossing hd lo hi
  have hpi := Real.pi_pos
  set A := arctan (lo / c)
  set B := arctan (hi / c)
  have h1 : ∫ φ in (-π)..π, crossing r c lo hi φ =
      ∫ φ in (-(π / 2))..π / 2, (crossing r c lo hi φ + crossing r c lo hi (φ + π)) := by
    have h := (periodic_crossing r c lo hi).intervalIntegral_add_eq (-π) (-(π / 2))
    rw [show -π + 2 * π = π by ring] at h
    have hs : IntervalIntegrable (fun φ => crossing r c lo hi (φ + π)) volume
        (-(π / 2)) (π / 2) := by
      simpa using (hi' (-(π / 2) + π) (π / 2 + π)).comp_add_right π
    rw [h, intervalIntegral.integral_add (hi' _ _) hs,
      integral_comp_add_right (crossing r c lo hi) π,
      show -(π / 2) + π = π / 2 by ring,
      integral_add_adjacent_intervals (hi' _ _) (hi' _ _),
      show π / 2 + π = -(π / 2) + 2 * π by ring]
  have hset : ∀ φ ∈ Ioo (-(π / 2)) (π / 2), (c * tan φ ∈ Icc lo hi ↔ φ ∈ uIcc A B) := by
    intro φ hφ
    conv_rhs => rw [← arctan_tan hφ.1 hφ.2]
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · rw [uIcc_of_ge (arctan_strictMono.monotone (div_le_div_of_nonpos_of_le hneg.le hlh))]
      simp only [mem_Icc, arctan_strictMono.le_iff_le, le_div_iff_of_neg hneg,
        div_le_iff_of_neg hneg, mul_comm c (tan φ)]
      exact and_comm
    · rw [uIcc_of_le (arctan_strictMono.monotone (div_le_div_of_nonneg_right hlh hpos.le))]
      simp only [mem_Icc, arctan_strictMono.le_iff_le, le_div_iff₀ hpos,
        div_le_iff₀ hpos, mul_comm c (tan φ)]
  have hint : ∀ φ ∈ Ioo (-(π / 2)) (π / 2), crossing r c lo hi φ + crossing r c lo hi (φ + π) =
      (uIcc A B).indicator (fun φ => c / |c| * lineDensity r c φ) φ := by
    intro φ hφ
    have hcos : 0 < cos φ := cos_pos_of_mem_Ioo hφ
    rw [crossing, crossing, lineDensity_add_pi, cos_add_pi, tan_add_pi]
    by_cases hm : φ ∈ uIcc A B
    · have hm' := (hset φ hφ).2 hm
      rw [indicator_of_mem hm]
      rcases lt_or_gt_of_ne hc with hneg | hpos
      · have hn : ¬ 0 < c / cos φ := not_lt.2 (div_neg_of_neg_of_pos hneg hcos).le
        have hp : 0 < c / -cos φ := div_pos_of_neg_of_neg hneg (by linarith)
        simp only [hm', hn, hp, and_true, if_true, if_false, zero_add]
      · have hp : 0 < c / cos φ := div_pos hpos hcos
        have hn : ¬ 0 < c / -cos φ := not_lt.2 (div_neg_of_pos_of_neg hpos (by linarith)).le
        simp only [hm', hn, hp, and_true, if_true, if_false, add_zero]
    · simp only [mt (hset φ hφ).1 hm, and_false, if_false, add_zero, indicator_of_notMem hm]
  have hsub : uIcc A B ⊆ Ioo (-(π / 2)) (π / 2) :=
    ordConnected_Ioo.uIcc_subset (arctan_mem_Ioo _) (arctan_mem_Ioo _)
  rw [h1, intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hint, setIntegral_indicator measurableSet_uIcc,
    inter_eq_right.2 hsub]
  have hval : ∫ φ in A..B, lineDensity r c φ = edgeTerm r c hi - edgeTerm r c lo :=
    integral_lineDensity hd A B
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have hBA : B ≤ A := arctan_strictMono.monotone (div_le_div_of_nonpos_of_le hneg.le hlh)
    rw [MeasureTheory.integral_const_mul, uIcc_of_ge hBA, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hBA, abs_of_neg hneg, div_neg, div_self hc,
      intervalIntegral.integral_symm, hval]
    ring
  · have hAB : A ≤ B := arctan_strictMono.monotone (div_le_div_of_nonneg_right hlh hpos.le)
    rw [MeasureTheory.integral_const_mul, uIcc_of_le hAB, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hAB, abs_of_pos hpos, div_self hc, one_mul, hval]

/-! ### One ray -/

/-- The radial integral over `[L, U]`. -/
theorem lintegral_Icc_radial {r L U : ℝ} (hr : 0 < r) (hL : 0 ≤ L) (hLU : L ≤ U) (hU : U < r) :
    ∫⁻ ρ in Icc L U, ENNReal.ofReal (ρ / (2 * (r ^ 2 - ρ ^ 2))) =
      ENNReal.ofReal (radialValue r U - radialValue r L) ∧
    0 ≤ radialValue r U - radialValue r L := by
  have hpos : ∀ x ∈ Icc L U, 0 < r ^ 2 - x ^ 2 := fun x hx =>
    by nlinarith [hx.1, hx.2]
  have hcont : ContinuousOn (fun x : ℝ => x / (2 * (r ^ 2 - x ^ 2))) (Icc L U) :=
    continuousOn_id.div (by fun_prop) fun x hx => (by have := hpos x hx; positivity)
  have hder : ∀ x ∈ uIcc L U, HasDerivAt (radialValue r) (x / (2 * (r ^ 2 - x ^ 2))) x := by
    intro x hx
    rw [uIcc_of_le hLU] at hx
    have h := hpos x hx
    have hne : 1 - x ^ 2 / r ^ 2 ≠ 0 := by
      have : 1 - x ^ 2 / r ^ 2 = (r ^ 2 - x ^ 2) / r ^ 2 := by field_simp
      rw [this]
      positivity
    refine (((((hasDerivAt_pow 2 x).div_const (r ^ 2)).const_sub 1).log hne).const_mul
      (-(1 / 4) : ℝ)).congr_deriv ?_
    field_simp
    ring
  have hi : IntervalIntegrable (fun x : ℝ => x / (2 * (r ^ 2 - x ^ 2))) volume L U := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [uIcc_of_le hLU]
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi
  have hnn : ∀ x ∈ Icc L U, 0 ≤ x / (2 * (r ^ 2 - x ^ 2)) := fun x hx => by
    have := hpos x hx
    have := hL.trans hx.1
    positivity
  refine ⟨?_, by rw [← hval]; exact intervalIntegral.integral_nonneg hLU hnn⟩
  rw [← hval, intervalIntegral.integral_of_le hLU, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
      ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hnn))]

/-- The integral along one ray is the signed sum over the lines crossed. -/
theorem lintegral_ray {ι : Type*} [Fintype ι] {w c : ι → ℝ} {r : ℝ} (hr : 0 < r)
    (hw : ∀ k, w k ≠ 0) (hbd : ∀ ρ, 0 < ρ → (∀ k, ρ * w k ≤ c k) → ρ ≤ r)
    (hne : ∀ k l, k ≠ l → 0 < c k / w k → c k / w k ≠ c l / w l)
    (hedge : ∀ k, c k / w k ≠ r) :
    let σ : ι → ℝ := fun k => if 0 < c k / w k ∧ ∀ l, c k / w k * w l ≤ c l then
      c k / |c k| * radialValue r (c k / w k) else 0
    0 ≤ ∑ k, σ k ∧ ∫⁻ ρ in Ioi (0 : ℝ), {ρ : ℝ | ∀ k, ρ * w k ≤ c k}.indicator
      (fun ρ => ENNReal.ofReal (ρ / (2 * (r ^ 2 - ρ ^ 2)))) ρ = ENNReal.ofReal (∑ k, σ k) := by
  classical
  intro σ
  set S : Set ℝ := {ρ : ℝ | ∀ k, ρ * w k ≤ c k}
  by_cases hP : ∃ ρ, 0 < ρ ∧ ∀ k, ρ * w k ≤ c k
  swap
  · push Not at hP
    have hσ : ∑ k, σ k = 0 := Finset.sum_eq_zero fun k _ => if_neg fun h => by
      obtain ⟨l, hl⟩ := hP _ h.1
      exact hl.not_ge (h.2 l)
    refine ⟨hσ.ge, ?_⟩
    rw [hσ, ENNReal.ofReal_zero, setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0)
      fun ρ (hρ : 0 < ρ) => ?_, lintegral_zero]
    obtain ⟨l, hl⟩ := hP ρ hρ
    exact indicator_of_notMem (s := S) (fun h => hl.not_ge ((h : ∀ k, ρ * w k ≤ c k) l)) _
  obtain ⟨ρ₀, hρ₀, hmem₀⟩ := hP
  -- the upper end
  have hKp : (Finset.univ.filter fun k => 0 < w k).Nonempty := by
    rw [Finset.filter_nonempty_iff]
    by_contra h
    push Not at h
    have := hbd (ρ₀ + r) (by linarith) fun k => by
      nlinarith [hmem₀ k, h k (Finset.mem_univ k)]
    linarith
  obtain ⟨k₁, hk₁, hmin⟩ := Finset.exists_min_image _ (fun k => c k / w k) hKp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hmin
  set U := c k₁ / w k₁
  have hρU : ρ₀ ≤ U := (le_div_iff₀ hk₁).2 (hmem₀ k₁)
  have hU0 : 0 < U := hρ₀.trans_le hρU
  have hc₁ : 0 < c k₁ := lt_of_lt_of_le (mul_pos hρ₀ hk₁) (hmem₀ k₁)
  have hupper : ∀ ρ, (∀ k, 0 < w k → ρ * w k ≤ c k) ↔ ρ ≤ U := fun ρ =>
    ⟨fun h => (le_div_iff₀ hk₁).2 (h k₁ hk₁),
      fun h k hk => (le_div_iff₀ hk).1 (h.trans (hmin k hk))⟩
  -- the lower end
  obtain ⟨L, hL0, hLρ, hlower, hLσ⟩ : ∃ L, 0 ≤ L ∧ L ≤ ρ₀ ∧
      (∀ ρ, 0 < ρ → ((∀ k, w k < 0 → ρ * w k ≤ c k) ↔ L ≤ ρ)) ∧
      ((L = 0 ∧ ∀ k, w k < 0 → c k / w k ≤ 0) ∨
        ∃ k, w k < 0 ∧ L = c k / w k ∧ 0 < L) := by
    by_cases hneg : ∀ k, w k < 0 → c k / w k ≤ 0
    · exact ⟨0, le_rfl, hρ₀.le, fun ρ hρ => ⟨fun _ => hρ.le, fun _ k hk =>
        (div_le_iff_of_neg hk).1 ((hneg k hk).trans hρ.le)⟩, Or.inl ⟨rfl, hneg⟩⟩
    push Not at hneg
    obtain ⟨k₀, hk₀, hpos⟩ := hneg
    obtain ⟨k₂, hk₂, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun k => w k < 0)
      (fun k => c k / w k) ⟨k₀, by simp [hk₀]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₂ hmax
    have hL := hpos.trans_le (hmax k₀ hk₀)
    exact ⟨_, hL.le, (div_le_iff_of_neg hk₂).2 (hmem₀ k₂), fun ρ _ =>
      ⟨fun h => (div_le_iff_of_neg hk₂).2 (h k₂ hk₂), fun h k hk =>
        (div_le_iff_of_neg hk).1 ((hmax k hk).trans h)⟩, Or.inr ⟨k₂, hk₂, rfl, hL⟩⟩
  have hS : ∀ ρ, 0 < ρ → ((∀ k, ρ * w k ≤ c k) ↔ ρ ∈ Icc L U) := fun ρ hρ => by
    constructor
    · exact fun h => ⟨(hlower ρ hρ).1 fun k _ => h k, (hupper ρ).1 fun k _ => h k⟩
    · intro h k
      rcases lt_or_gt_of_ne (hw k) with hk | hk
      · exact (hlower ρ hρ).2 h.1 k hk
      · exact (hupper ρ).2 h.2 k hk
  have hLU : L ≤ U := hLρ.trans hρU
  have hUr : U < r :=
    lt_of_le_of_ne (hbd U hU0 ((hS U hU0).2 ⟨hLU, le_rfl⟩)) (hedge k₁)
  obtain ⟨hint, hnn⟩ := lintegral_Icc_radial hr hL0 hLU hUr
  have hσ₁ : σ k₁ = radialValue r U := by
    have h : 0 < c k₁ / w k₁ ∧ ∀ l, c k₁ / w k₁ * w l ≤ c l :=
      ⟨hU0, (hS U hU0).2 ⟨hLU, le_rfl⟩⟩
    simp only [σ, if_pos h, abs_of_pos hc₁, div_self hc₁.ne', one_mul]
    rfl
  have hsum : ∑ k, σ k = radialValue r U - radialValue r L := by
    have hother : ∀ k, σ k ≠ 0 → (0 < w k → k = k₁) ∧ (w k < 0 → L = c k / w k ∧ 0 < L) := by
      intro k hk
      have hc' : 0 < c k / w k ∧ ∀ l, c k / w k * w l ≤ c l := by
        by_contra h
        exact hk (if_neg h)
      obtain ⟨hlo, hhi⟩ := (hS _ hc'.1).1 hc'.2
      refine ⟨fun hwk => ?_, fun hwk => ?_⟩
      · by_contra hne'
        exact hne k k₁ hne' hc'.1 (le_antisymm hhi (hmin k hwk))
      · rcases hLσ with ⟨-, h⟩ | ⟨k₂, hk₂, hL2, hpos⟩
        · exact absurd hc'.1 (h k hwk).not_gt
        · refine ⟨le_antisymm hlo ?_, hpos⟩
          exact (div_le_iff_of_neg hwk).2 (((hS L hpos).2 ⟨le_rfl, hLU⟩) k)
    rcases hLσ with ⟨hL, h⟩ | ⟨k₂, hk₂, hL2, hpos⟩
    · have hz : radialValue r L = 0 := by simp [radialValue, hL]
      rw [Finset.sum_eq_single k₁ (fun k _ hk => ?_) (by simp), hσ₁, hz, sub_zero]
      by_contra h0
      rcases lt_or_gt_of_ne (hw k) with hwk | hwk
      · exact absurd ((hother k h0).2 hwk).2 (by rw [hL]; exact lt_irrefl 0)
      · exact hk ((hother k h0).1 hwk)
    · have h12 : k₁ ≠ k₂ := fun h => by rw [h] at hk₁; linarith
      have hc₂ : c k₂ < 0 := by
        rw [hL2] at hpos
        rcases div_pos_iff.1 hpos with h | h <;> linarith [h.1, h.2]
      have hσ₂ : σ k₂ = -radialValue r L := by
        have h : 0 < c k₂ / w k₂ ∧ ∀ l, c k₂ / w k₂ * w l ≤ c l :=
          ⟨hL2 ▸ hpos, hL2 ▸ (hS L hpos).2 ⟨le_rfl, hLU⟩⟩
        simp only [σ, if_pos h, abs_of_neg hc₂, div_neg, div_self hc₂.ne, ← hL2, neg_one_mul]
      rw [Finset.sum_eq_add k₁ k₂ h12 (fun k _ hk => ?_) (by simp) (by simp), hσ₁, hσ₂,
        sub_eq_add_neg]
      by_contra h0
      rcases lt_or_gt_of_ne (hw k) with hwk | hwk
      · obtain ⟨he, -⟩ := (hother k h0).2 hwk
        exact hne k₂ k (Ne.symm hk.2) (hL2 ▸ hpos) (hL2.symm.trans he)
      · exact hk.1 ((hother k h0).1 hwk)
  refine ⟨hsum ▸ hnn, ?_⟩
  rw [hsum, ← hint]
  have hS' : Ioi (0 : ℝ) ∩ S = Ioi 0 ∩ Icc L U := by
    ext ρ
    exact and_congr_right fun hρ => hS ρ hρ
  have hSm : MeasurableSet S := by
    simp only [S, ofPred_forall]
    exact MeasurableSet.iInter fun k =>
      measurableSet_le (measurable_id.mul_const (w k)) measurable_const
  rw [setLIntegral_indicator hSm, inter_comm, hS']
  refine setLIntegral_congr ?_
  have h := ae_eq_set_inter (Ioi_ae_eq_Ici (μ := volume) (a := (0 : ℝ)))
    (Filter.EventuallyEq.refl (ae volume) (Icc L U))
  rwa [inter_eq_right.2 (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hL0))] at h

/-! ### Polar coordinates -/

/-- The point with polar coordinates `(ρ, θ)` as seen by a linear form. -/
theorem re_im_polar (ρ θ α : ℝ) :
    ((ρ : ℂ) * (cos θ + sin θ * Complex.I)).re * cos α +
      ((ρ : ℂ) * (cos θ + sin θ * Complex.I)).im * sin α = ρ * cos (θ - α) := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.add_im, Complex.I_re, Complex.I_im, cos_sub]
  ring

/-- The square of the absolute value of the point with polar coordinates `(ρ, θ)`. -/
theorem normSq_polar (ρ θ : ℝ) :
    Complex.normSq ((ρ : ℂ) * (cos θ + sin θ * Complex.I)) = ρ ^ 2 := by
  rw [map_mul, Complex.normSq_ofReal, Complex.normSq_add_mul_I, cos_sq_add_sin_sq, mul_one, sq]

end RadialPolygon

open RadialPolygon in
/-- The integral of `1 / (2 (r² - |z|²))` over a polygon contained in the disc of radius `r`.
The polygon is `z.re cos αₖ + z.im sin αₖ ≤ cₖ` for all `k`; on a line missing the centre the
parameter `t` of the side runs over `[loₖ, hiₖ]`. -/
theorem lintegral_polygon {ι : Type*} [Fintype ι] {α c lo hi : ι → ℝ} {r : ℝ} (hr : 0 < r)
    (hdisc : ∀ z : ℂ, (∀ k, z.re * cos (α k) + z.im * sin (α k) ≤ c k) →
      Complex.normSq z ≤ r ^ 2)
    (hside : ∀ k, c k ≠ 0 → lo k ≤ hi k ∧ ∀ t,
      ((∀ l, c k * cos (α k - α l) - t * sin (α k - α l) ≤ c l) ↔ t ∈ Icc (lo k) (hi k)))
    (hdistinct : ∀ k l, k ≠ l → c k * cos (α l) = c l * cos (α k) →
      c k * sin (α l) = c l * sin (α k) → c k = 0) :
    0 ≤ ∑ k, (edgeTerm r (c k) (hi k) - edgeTerm r (c k) (lo k)) ∧
    ∫⁻ z in {z : ℂ | ∀ k, z.re * cos (α k) + z.im * sin (α k) ≤ c k},
        ENNReal.ofReal (1 / (2 * (r ^ 2 - Complex.normSq z))) =
      ENNReal.ofReal (∑ k, (edgeTerm r (c k) (hi k) - edgeTerm r (c k) (lo k))) := by
  set S : Set ℂ := {z : ℂ | ∀ k, z.re * cos (α k) + z.im * sin (α k) ≤ c k}
  have hSm : MeasurableSet S := by
    simp only [S, ofPred_forall]
    exact MeasurableSet.iInter fun k =>
      (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hcr : ∀ k, c k ≠ 0 → |c k / r| ≤ 1 := fun k hk => by
    obtain ⟨hle, hiff⟩ := hside k hk
    have h := hdisc ⟨c k * cos (α k) - lo k * sin (α k), c k * sin (α k) + lo k * cos (α k)⟩
      fun l => by
        have h2 := (hiff (lo k)).2 ⟨le_rfl, hle⟩ l
        rw [cos_sub, sin_sub] at h2
        linarith
    rw [Complex.normSq_apply] at h
    simp only at h
    rw [abs_div, abs_of_pos hr, div_le_one hr]
    refine abs_le_of_sq_le_sq ?_ hr.le
    nlinarith [sin_sq_add_cos_sq (α k), sq_nonneg (lo k)]
  set T : ι → ℝ → ℝ := fun k θ => crossing r (c k) (lo k) (hi k) (θ - α k)
  have hray : ∀ᵐ θ : ℝ, 0 ≤ ∑ k, T k θ ∧
      (∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * S.indicator
        (fun z : ℂ => ENNReal.ofReal (1 / (2 * (r ^ 2 - Complex.normSq z))))
        ((ρ : ℂ) * (cos θ + sin θ * Complex.I))) = ENNReal.ofReal (∑ k, T k θ) := by
    have hA : ∀ᵐ θ : ℝ, ∀ k, cos (θ - α k) ≠ 0 := ae_all_iff.2 fun k =>
      (countable_setOf_cos_sub_eq (α k) 0).ae_notMem volume
    have hB : ∀ᵐ θ : ℝ, ∀ k, c k / cos (θ - α k) ≠ r := by
      refine ae_all_iff.2 fun k => ?_
      filter_upwards [(countable_setOf_cos_sub_eq (α k) (c k / r)).ae_notMem volume] with θ h h'
      rcases eq_or_ne (cos (θ - α k)) 0 with h0 | h0
      · rw [h0, div_zero] at h'
        exact hr.ne h'
      · exact h ((eq_div_iff hr.ne').2 (by rw [← h']; field_simp))
    have hC : ∀ᵐ θ : ℝ, ∀ k l, k ≠ l → c k ≠ 0 →
        c k * cos (θ - α l) ≠ c l * cos (θ - α k) := by
      refine ae_all_iff.2 fun k => ae_all_iff.2 fun l => ?_
      by_cases h : k ≠ l ∧ c k ≠ 0
      · have hne : ¬ (c k * cos (α l) - c l * cos (α k) = 0 ∧
            c k * sin (α l) - c l * sin (α k) = 0) := fun h0 =>
          h.2 (hdistinct k l h.1 (sub_eq_zero.1 h0.1) (sub_eq_zero.1 h0.2))
        filter_upwards [(countable_setOf_add_eq_zero hne).ae_notMem volume] with θ hθ _ _ heq
        refine hθ ?_
        show _ + _ = _
        rw [cos_sub, cos_sub] at heq
        linarith
      · exact Filter.Eventually.of_forall fun θ h1 h2 => absurd ⟨h1, h2⟩ h
    filter_upwards [hA, hB, hC] with θ hθA hθB hθC
    obtain ⟨hnn, hval⟩ := lintegral_ray (w := fun k => cos (θ - α k)) (c := c) hr hθA
      (fun ρ hρ h => by
        have h2 := hdisc ((ρ : ℂ) * (cos θ + sin θ * Complex.I)) fun k => by
          rw [re_im_polar]
          exact h k
        rw [normSq_polar] at h2
        exact (pow_le_pow_iff_left₀ hρ.le hr.le two_ne_zero).1 h2)
      (fun k l hkl hpos heq => by
        have hck : c k ≠ 0 := by
          rintro h
          simp [h] at hpos
        rw [div_eq_div_iff (hθA k) (hθA l)] at heq
        exact hθC k l hkl hck heq)
      hθB
    have hσ : ∀ k, T k θ = if 0 < c k / cos (θ - α k) ∧
        ∀ l, c k / cos (θ - α k) * cos (θ - α l) ≤ c l then
          c k / |c k| * radialValue r (c k / cos (θ - α k)) else 0 := by
      intro k
      by_cases hpos : 0 < c k / cos (θ - α k)
      · have hck : c k ≠ 0 := by
          rintro h
          simp [h] at hpos
        have hmem : (c k * tan (θ - α k) ∈ Icc (lo k) (hi k)) ↔
            ∀ l, c k / cos (θ - α k) * cos (θ - α l) ≤ c l := by
          rw [← (hside k hck).2]
          refine forall_congr' fun l => ?_
          have hid : c k * cos (α k - α l) - c k * tan (θ - α k) * sin (α k - α l) =
              c k / cos (θ - α k) * cos (θ - α l) := by
            rw [show θ - α l = (θ - α k) + (α k - α l) by ring, cos_add (θ - α k),
              tan_eq_sin_div_cos]
            field_simp [hθA k]
          rw [hid]
        simp only [T, crossing, lineDensity, hmem, hpos, true_and]
      · simp only [T, crossing, hpos, false_and, if_false]
    refine ⟨by simpa only [hσ] using hnn, ?_⟩
    simp only [hσ]
    rw [← hval]
    refine setLIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) => ?_
    have hiff : (ρ : ℂ) * (cos θ + sin θ * Complex.I) ∈ S ↔
        ρ ∈ {ρ : ℝ | ∀ k, ρ * cos (θ - α k) ≤ c k} :=
      forall_congr' fun k => by rw [re_im_polar]
    by_cases h : ρ ∈ {ρ : ℝ | ∀ k, ρ * cos (θ - α k) ≤ c k}
    · rw [indicator_of_mem (hiff.2 h), indicator_of_mem h, normSq_polar,
        ← ENNReal.ofReal_mul hρ.le, mul_one_div]
    · rw [indicator_of_notMem fun h' => h (hiff.1 h'), indicator_of_notMem h, mul_zero]
  set G : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (1 / (2 * (r ^ 2 - Complex.normSq z)))
  have hGm : Measurable G :=
    ENNReal.measurable_ofReal.comp (measurable_const.div
      (measurable_const.mul (measurable_const.sub Complex.continuous_normSq.measurable)))
  have hKm : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 • S.indicator G (Complex.polarCoord.symm p) := by
    have hs : Measurable fun p : ℝ × ℝ => (Complex.polarCoord.symm p : ℂ) := by
      simp only [Complex.polarCoord_symm_apply]
      fun_prop
    exact (ENNReal.measurable_ofReal.comp measurable_fst).smul ((hGm.indicator hSm).comp hs)
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  have hpi := Real.pi_pos
  have hae : ∀ᵐ θ ∂(volume.restrict (Ioo (-π) π)),
      (∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ • S.indicator G (Complex.polarCoord.symm (ρ, θ))) =
        ENNReal.ofReal (∑ k, T k θ) := by
    filter_upwards [ae_restrict_of_ae hray] with θ hθ
    simp only [Complex.polarCoord_symm_apply, smul_eq_mul]
    exact hθ.2
  have hT : ∀ k a b, IntervalIntegrable (T k) volume a b := fun k a b => by
    by_cases hk : c k = 0
    · have : T k = fun _ => 0 := funext fun θ => by simp [T, crossing, hk]
      rw [this]
      exact intervalIntegrable_const
    · have hd : cos (arccos (c k / r)) = c k / r :=
        cos_arccos (abs_le.1 (hcr k hk)).1 (abs_le.1 (hcr k hk)).2
      simpa [T] using
        (intervalIntegrable_crossing hd (lo k) (hi k) (a - α k) (b - α k)).comp_sub_right (α k)
  have hint : IntegrableOn (fun θ => ∑ k, T k θ) (Ioo (-π) π) :=
    integrable_finsetSum _ fun k _ =>
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).1 (hT k (-π) π)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (-π) π)] fun θ => ∑ k, T k θ :=
    (ae_restrict_of_ae hray).mono fun θ h => h.1
  have hsum : ∫ θ in Ioo (-π) π, ∑ k, T k θ =
      ∑ k, (edgeTerm r (c k) (hi k) - edgeTerm r (c k) (lo k)) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_finsetSum fun k _ => hT k (-π) π]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : c k = 0
    · simp [T, crossing, hk, edgeTerm_zero_left]
    have h := (periodic_crossing r (c k) (lo k) (hi k)).intervalIntegral_add_eq (-π - α k) (-π)
    rw [show -π + 2 * π = π by ring, integral_crossing hk (hcr k hk) (hside k hk).1] at h
    rw [← h]
    simp only [T]
    rw [integral_comp_sub_right (crossing r (c k) (lo k) (hi k)) (α k)]
    congr 1
    ring
  refine ⟨hsum ▸ integral_nonneg_of_ae hnn, ?_⟩
  rw [← lintegral_indicator hSm, ← Complex.lintegral_comp_polarCoord_symm,
    htarget, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_symm _ hKm.aemeasurable, lintegral_congr_ae hae,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn, hsum]

/-- The same with the lines given by outer unit normals `eₖ` and unit directions `τₖ`, the point
with parameter `t` on the `k`-th line being `cₖ eₖ + t τₖ`. -/
theorem lintegral_polygon_of_normals {ι : Type*} [Fintype ι] {e τ : ι → ℂ} {c lo hi : ι → ℝ}
    {r : ℝ} (hr : 0 < r) (he : ∀ k, Complex.normSq (e k) = 1)
    (hτ : ∀ k, Complex.normSq (τ k) = 1) (horth : ∀ k, (τ k * conj (e k)).re = 0)
    (hdisc : ∀ z : ℂ, (∀ k, (z * conj (e k)).re ≤ c k) → Complex.normSq z ≤ r ^ 2)
    (hside : ∀ k, c k ≠ 0 → lo k ≤ hi k ∧ ∀ t : ℝ,
      ((∀ l, ((c k * e k + t * τ k) * conj (e l)).re ≤ c l) ↔ t ∈ Icc (lo k) (hi k)))
    (hdistinct : ∀ k l, k ≠ l → (c k : ℂ) * e l = c l * e k → c k = 0) :
    0 ≤ ∑ k, (edgeTerm r (c k) (hi k) - edgeTerm r (c k) (lo k)) ∧
    ∫⁻ z in {z : ℂ | ∀ k, (z * conj (e k)).re ≤ c k},
        ENNReal.ofReal (1 / (2 * (r ^ 2 - Complex.normSq z))) =
      ENNReal.ofReal (∑ k, (edgeTerm r (c k) (hi k) - edgeTerm r (c k) (lo k))) := by
  set α : ι → ℝ := fun k => Complex.arg (e k) with hα
  have hnorm : ∀ k, ‖e k‖ = 1 := fun k => by rw [Complex.norm_def, he, sqrt_one]
  have hre : ∀ k, (e k).re = cos (α k) := fun k => by
    have := Complex.norm_mul_cos_arg (e k)
    rw [hnorm, one_mul] at this
    exact this.symm
  have him : ∀ k, (e k).im = sin (α k) := fun k => by
    have := Complex.norm_mul_sin_arg (e k)
    rw [hnorm, one_mul] at this
    exact this.symm
  have hdot : ∀ (z : ℂ) k, (z * conj (e k)).re = z.re * cos (α k) + z.im * sin (α k) :=
      fun z k => by
    rw [← hre, ← him, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  -- the direction is the normal turned by `± π/2`
  set s : ι → ℝ := fun k => (τ k * conj (e k)).im
  have hs : ∀ k, s k = 1 ∨ s k = -1 := fun k => by
    have h : Complex.normSq (τ k * conj (e k)) = 1 := by
      rw [map_mul, Complex.normSq_conj, hτ, he, one_mul]
    rw [Complex.normSq_apply, horth k, zero_mul, zero_add] at h
    exact mul_self_eq_one_iff.1 h
  have hτe : ∀ k, τ k = (s k * Complex.I) * e k := fun k => by
    have h : τ k * conj (e k) * e k = τ k := by
      rw [mul_assoc, ← Complex.normSq_eq_conj_mul_self, he, Complex.ofReal_one, mul_one]
    conv_lhs => rw [← h]
    congr 1
    exact Complex.ext (by simp [horth k]) (by simp [s])
  set lo' : ι → ℝ := fun k => if s k = 1 then lo k else -hi k
  set hi' : ι → ℝ := fun k => if s k = 1 then hi k else -lo k
  have hedge : ∀ k t, t ∈ Icc (lo' k) (hi' k) ↔ s k * t ∈ Icc (lo k) (hi k) := fun k t => by
    rcases hs k with h | h
    · simp [lo', hi', h]
    · simp only [lo', hi', h, show (-1 : ℝ) ≠ 1 by norm_num, if_false, mem_Icc]
      constructor <;> intro ht <;> constructor <;> linarith [ht.1, ht.2]
  have hterm : ∀ k, edgeTerm r (c k) (hi' k) - edgeTerm r (c k) (lo' k) =
      edgeTerm r (c k) (hi k) - edgeTerm r (c k) (lo k) := fun k => by
    by_cases h : s k = 1
    · simp [lo', hi', h]
    · simp only [lo', hi', h, if_false, edgeTerm, neg_div, arctan_neg, rightTriangleTerm_neg]
      ring
  have hset : {z : ℂ | ∀ k, (z * conj (e k)).re ≤ c k} =
      {z : ℂ | ∀ k, z.re * cos (α k) + z.im * sin (α k) ≤ c k} := by
    ext z
    simp only [mem_ofPred_eq, hdot]
  obtain ⟨h1, h2⟩ := lintegral_polygon (α := α) (c := c) (lo := lo') (hi := hi') hr
    (fun z hz => hdisc z fun k => by rw [hdot]; exact hz k)
    (fun k hk => by
      obtain ⟨hle, hiff⟩ := hside k hk
      refine ⟨?_, fun t => ?_⟩
      · rcases hs k with h | h <;> simp only [lo', hi', h] <;> norm_num <;> exact hle
      rw [hedge, ← hiff]
      refine forall_congr' fun l => ?_
      have hss : s k * s k = 1 := by rcases hs k with h | h <;> norm_num [h]
      rw [hdot, hτe k]
      have hre' : ((c k : ℂ) * e k + (s k * t : ℝ) * (s k * Complex.I * e k)).re =
          c k * cos (α k) - s k * s k * t * sin (α k) := by
        simp [hre, him]
        ring
      have him' : ((c k : ℂ) * e k + (s k * t : ℝ) * (s k * Complex.I * e k)).im =
          c k * sin (α k) + s k * s k * t * cos (α k) := by
        simp [hre, him]
        ring
      rw [hre', him', hss, cos_sub, sin_sub]
      constructor <;> intro h <;> linarith)
    (fun k l hkl hc hsn => hdistinct k l hkl (Complex.ext (by simp [hre, hc]) (by simp [him, hsn])))
  simp only [hterm] at h1 h2
  rw [hset]
  exact ⟨h1, h2⟩

end Hyperbolic
