/-
A round solid ring in space as the points below a regular level of a function.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The solid ring round a band

The band of the circles of radius `3 / 4` round the axis `q 1`, at the heights below `4 / 5`, lies
in solid rings, the points below a regular level of a polynomial.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.ringHeight`

## Main results

* `FurtherTheorems.GraphLikeBasis.isCompact_ringHeight_le`,
  `FurtherTheorems.GraphLikeBasis.fderiv_ringHeight_ne_zero`,
  `FurtherTheorems.GraphLikeBasis.isConnected_ringHeight`: the ring has a smooth connected boundary.
-/

open scoped ContDiff
open Set Real

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- The function of space whose level one is the boundary of the solid ring of the width `a`. -/
def ringHeight (a : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ((q 0 ^ 2 + q 2 ^ 2 - 9 / 16) / a) ^ 2 + (q 1 / (4 / 5)) ^ 2

theorem contDiff_ringHeight (a : ℝ) : ContDiff ℝ ∞ (ringHeight a) := by
  unfold ringHeight
  fun_prop

variable {a : ℝ}

theorem isCompact_ringHeight_le (ha : 0 < a) (c : ℝ) : IsCompact {q | ringHeight a q ≤ c} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (contDiff_ringHeight a).continuous continuous_const)
    (isBounded_iff_forall_norm_le.2 ⟨√(9 / 16 + a * (1 + c) + c), fun q hq => ?_⟩)
  have hq : ringHeight a q ≤ c := hq
  rw [ringHeight] at hq
  refine Real.le_sqrt_of_sq_le ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  set u := (q 0 ^ 2 + q 2 ^ 2 - 9 / 16) / a
  have hu : q 0 ^ 2 + q 2 ^ 2 = 9 / 16 + a * u := by
    simp only [u]
    field_simp
    ring
  have h1 : u ≤ 1 + c := by nlinarith [sq_nonneg (u - 1), sq_nonneg (q 1 / (4 / 5))]
  have h2 : q 1 ^ 2 ≤ c := by
    have : (q 1 / (4 / 5)) ^ 2 = 25 / 16 * q 1 ^ 2 := by ring
    nlinarith [sq_nonneg u, sq_nonneg (q 1)]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha.le]

theorem fderiv_ringHeight_ne_zero (ha : 0 < a) (ha' : a < 9 / 16) {s : ℝ} (hs : 0 < s)
    (hs' : s ≤ 1) {q : EuclideanSpace ℝ (Fin 3)} (hq : ringHeight a q = s) :
    fderiv ℝ (ringHeight a) q ≠ 0 := by
  set u := (q 0 ^ 2 + q 2 ^ 2 - 9 / 16) / a with hu
  have hr : q 0 ^ 2 + q 2 ^ 2 = 9 / 16 + a * u := by
    simp only [u]
    field_simp
    ring
  let w : EuclideanSpace ℝ (Fin 3) := !₂[u * q 0, q 1, u * q 2]
  have hl : HasDerivAt (fun t : ℝ => q + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
  have h1 := ((contDiff_ringHeight a).differentiable (by simp) q).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have h2 : HasDerivAt (ringHeight a ∘ fun t : ℝ => q + t • w)
      (4 * u ^ 2 * (q 0 ^ 2 + q 2 ^ 2) / a + 2 * (q 1 / (4 / 5)) ^ 2) 0 := by
    have h : ∀ c : ℝ, HasDerivAt (fun t : ℝ => 1 + t * c) c 0 := fun c => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add 1
    have e : ringHeight a ∘ (fun t : ℝ => q + t • w) = fun t =>
        (((q 0 ^ 2 + q 2 ^ 2) * (1 + t * u) ^ 2 - 9 / 16) / a) ^ 2 +
          (q 1 / (4 / 5)) ^ 2 * (1 + t * 1) ^ 2 := by
      funext t
      simp only [Function.comp_apply, ringHeight, w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      simp
      ring
    rw [e]
    refine (((((h u).pow 2).const_mul (q 0 ^ 2 + q 2 ^ 2)).sub_const (9 / 16)).div_const a
      |>.pow 2).add (((h 1).pow 2).const_mul _) |>.congr_deriv ?_
    simp only [hu]
    simp
    ring
  intro h0
  rw [h0] at h1
  have h3 : 0 = 4 * u ^ 2 * (q 0 ^ 2 + q 2 ^ 2) / a + 2 * (q 1 / (4 / 5)) ^ 2 := h1.unique h2
  have hq : u ^ 2 + (q 1 / (4 / 5)) ^ 2 = s := hq
  have hu1 : -1 ≤ u := by nlinarith [sq_nonneg (q 1 / (4 / 5))]
  have hr0 : 0 < q 0 ^ 2 + q 2 ^ 2 := by rw [hr]; nlinarith
  have h4 : 0 ≤ 4 * u ^ 2 * (q 0 ^ 2 + q 2 ^ 2) / a := by positivity
  have h5 : (q 1 / (4 / 5)) ^ 2 = 0 := by nlinarith [sq_nonneg (q 1 / (4 / 5))]
  rw [h5, add_zero] at hq
  rw [hq, h5] at h3
  have h6 : 0 < 4 * s * (q 0 ^ 2 + q 2 ^ 2) / a := by positivity
  linarith

/-- The points of the solid ring in polar coordinates. -/
def ringPoint (a : ℝ) (z : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[√(9 / 16 + a * (z.2.1 * cos z.2.2)) * cos z.1, 4 / 5 * (z.2.1 * sin z.2.2),
    √(9 / 16 + a * (z.2.1 * cos z.2.2)) * sin z.1]

theorem continuous_ringPoint (a : ℝ) : Continuous (ringPoint a) := by
  unfold ringPoint
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- Every point of the plane has polar coordinates. -/
theorem exists_polar (x y : ℝ) :
    ∃ θ, x = √(x ^ 2 + y ^ 2) * cos θ ∧ y = √(x ^ 2 + y ^ 2) * sin θ := by
  have h : ‖(⟨x, y⟩ : ℂ)‖ = √(x ^ 2 + y ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
  exact ⟨Complex.arg ⟨x, y⟩, by rw [← h, Complex.norm_mul_cos_arg], by
    rw [← h, Complex.norm_mul_sin_arg]⟩

theorem image_ringPoint (ha : 0 < a) (ha' : a < 9 / 16) {J : Set ℝ} (hJ : J ⊆ Icc 0 1) :
    ringPoint a '' (univ ×ˢ J ×ˢ univ) = {q | √(ringHeight a q) ∈ J} := by
  ext q
  constructor
  · rintro ⟨⟨θ, s, φ⟩, ⟨-, hs, -⟩, rfl⟩
    obtain ⟨h0, h1⟩ := hJ hs
    have hr : 0 ≤ 9 / 16 + a * (s * cos φ) := by
      nlinarith [neg_one_le_cos φ, mul_le_mul_of_nonneg_left (neg_one_le_cos φ) h0]
    have h : ringHeight a (ringPoint a (θ, s, φ)) = s ^ 2 := by
      have h2 : (√(9 / 16 + a * (s * cos φ)) * cos θ) ^ 2 +
          (√(9 / 16 + a * (s * cos φ)) * sin θ) ^ 2 = 9 / 16 + a * (s * cos φ) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hr, ← mul_add, cos_sq_add_sin_sq, mul_one]
      show (((√(9 / 16 + a * (s * cos φ)) * cos θ) ^ 2 +
          (√(9 / 16 + a * (s * cos φ)) * sin θ) ^ 2 - 9 / 16) / a) ^ 2 +
        (4 / 5 * (s * sin φ) / (4 / 5)) ^ 2 = s ^ 2
      rw [h2, add_sub_cancel_left, mul_div_cancel_left₀ _ ha.ne',
        mul_div_cancel_left₀ _ (by norm_num), mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq,
        mul_one]
    show √(ringHeight a (ringPoint a (θ, s, φ))) ∈ J
    rwa [h, Real.sqrt_sq h0]
  · intro hq
    obtain ⟨φ, hu, hb⟩ := exists_polar ((q 0 ^ 2 + q 2 ^ 2 - 9 / 16) / a) (q 1 / (4 / 5))
    obtain ⟨θ, hx, hy⟩ := exists_polar (q 0) (q 2)
    refine ⟨(θ, √(ringHeight a q), φ), ⟨mem_univ _, hq, mem_univ _⟩, ?_⟩
    have hr : 9 / 16 + a * (√(ringHeight a q) * cos φ) = q 0 ^ 2 + q 2 ^ 2 := by
      rw [ringHeight, ← hu]
      field_simp
      ring
    ext i
    fin_cases i
    · show √(9 / 16 + a * (√(ringHeight a q) * cos φ)) * cos θ = q 0
      rw [hr, ← hx]
    · show 4 / 5 * (√(ringHeight a q) * sin φ) = q 1
      rw [ringHeight, ← hb]
      ring
    · show √(9 / 16 + a * (√(ringHeight a q) * cos φ)) * sin θ = q 2
      rw [hr, ← hy]

/-- The solid ring and its boundary are connected. -/
theorem isConnected_ringHeight (ha : 0 < a) (ha' : a < 9 / 16) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    IsConnected {q | ringHeight a q ≤ s} ∧ IsConnected {q | ringHeight a q = s} := by
  have h : ∀ J : Set ℝ, J ⊆ Icc 0 1 → IsConnected J → IsConnected {q | √(ringHeight a q) ∈ J} :=
    fun J hJ hc => image_ringPoint ha ha' hJ ▸
      (isConnected_univ.prod (hc.prod isConnected_univ)).image _
        (continuous_ringPoint a).continuousOn
  have h1 : √s ∈ Icc (0 : ℝ) 1 := ⟨Real.sqrt_nonneg s, Real.sqrt_le_one.2 hs'⟩
  have h0 : ∀ q, 0 ≤ ringHeight a q := fun q => add_nonneg (sq_nonneg _) (sq_nonneg _)
  constructor
  · convert h (Icc 0 √s) (Icc_subset_Icc_right h1.2) (isConnected_Icc h1.1) using 2
    ext q
    simp [Real.sqrt_le_sqrt_iff hs]
  · convert h {√s} (singleton_subset_iff.2 h1) isConnected_singleton using 2
    ext q
    simp [Real.sqrt_inj (h0 q) hs]

/-- Thin solid rings lie in a given neighbourhood of the band. -/
theorem exists_ringHeight_subset {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (hb : {q : EuclideanSpace ℝ (Fin 3) | q 0 ^ 2 + q 2 ^ 2 = 9 / 16 ∧ |q 1| ≤ 4 / 5} ⊆ U) :
    ∃ a, 0 < a ∧ a < 9 / 16 ∧ {q | ringHeight a q ≤ 1} ⊆ U := by
  have h1 : ∀ {a : ℝ} {q}, 0 < a → ringHeight a q ≤ 1 →
      |q 0 ^ 2 + q 2 ^ 2 - 9 / 16| ≤ a ∧ |q 1| ≤ 4 / 5 := by
    intro a q ha hq
    rw [ringHeight] at hq
    constructor
    · have h : |(q 0 ^ 2 + q 2 ^ 2 - 9 / 16) / a| ≤ 1 :=
        abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (q 1 / (4 / 5))])
      rwa [abs_div, abs_of_pos ha, div_le_one ha] at h
    · have h : |q 1 / (4 / 5)| ≤ 1 := abs_le_one_iff_mul_self_le_one.2
        (by nlinarith [sq_nonneg ((q 0 ^ 2 + q 2 ^ 2 - 9 / 16) / a)])
      rwa [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5), div_le_one (by norm_num)] at h
  obtain ⟨δ, hδ, hmin⟩ := ((isCompact_ringHeight_le (a := 1 / 2) (by norm_num) 1).diff hU)
    |>.exists_forall_le' (f := fun q => |q 0 ^ 2 + q 2 ^ 2 - 9 / 16|) (by fun_prop) (a := 0)
      fun q hq => abs_pos.2 fun h => hq.2 (hb ⟨by linarith, (h1 (by norm_num) hq.1).2⟩)
  have ha : 0 < min (δ / 2) (1 / 2) := by positivity
  refine ⟨min (δ / 2) (1 / 2), ha, (min_le_right _ _).trans_lt (by norm_num), fun q hq => ?_⟩
  by_contra hqU
  have h2 : ringHeight (1 / 2) q ≤ 1 := (add_le_add_left (sq_le_sq.2 (by
    rw [abs_div _ (1 / 2), abs_div _ (min _ _), abs_of_pos ha,
      abs_of_pos (one_half_pos (α := ℝ))]
    exact div_le_div_of_nonneg_left (abs_nonneg _) ha (min_le_right _ _))) _).trans hq
  linarith [min_le_left (δ / 2) (1 / 2), (h1 ha hq).1, hmin q ⟨h2, hqU⟩]

end FurtherTheorems.GraphLikeBasis
