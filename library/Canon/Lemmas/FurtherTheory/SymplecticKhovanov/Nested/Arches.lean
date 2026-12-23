import Canon.SymplecticKhovanov.Matching
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Concentric arcs in the upper half plane

The height of an arch over an interval is a concave function.  So the arches over increasing
intervals lie above each other, and the arcs of the nested matching of increasing real points are a
crossingless matching.

## Main results

* `FurtherTheory.SymplecticKhovanov.concaveOn_arch`
* `FurtherTheory.SymplecticKhovanov.isCrossinglessMatching_nestedArcs`
-/

open Set SymplecticKhovanov
open scoped ContDiff Topology

namespace FurtherTheory.SymplecticKhovanov

variable {n : ℕ}

/-- The derivative of `exp (-1 / x)`. -/
theorem hasDerivAt_expNegInvGlue (x : ℝ) :
    HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x

/-- The function `exp (-1 / x)` is convex up to `1 / 2`. -/
theorem convexOn_expNegInvGlue : ConvexOn ℝ (Iic (1 / 2)) expNegInvGlue := by
  refine MonotoneOn.convexOn_of_deriv (convex_Iic _)
    (expNegInvGlue.contDiff (n := 1)).continuous.continuousOn
    (fun x _ => (hasDerivAt_expNegInvGlue x).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Iic]
  have hd : deriv expNegInvGlue = fun x => x⁻¹ ^ 2 * expNegInvGlue x :=
    funext fun x => (hasDerivAt_expNegInvGlue x).deriv
  rw [hd]
  have h2 : ∀ x : ℝ, HasDerivAt (fun x => x⁻¹ ^ 2 * expNegInvGlue x)
      ((x⁻¹ ^ 4 - 2 * x⁻¹ ^ 3) * expNegInvGlue x) x := fun x => by
    have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (Polynomial.X ^ 2) x
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at h
    refine h.congr_deriv ?_
    simp only [Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Nat.cast_ofNat]
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Iio _)
    (fun x _ => (h2 x).continuousAt.continuousWithinAt)
    (fun x _ => (h2 x).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [interior_Iio, mem_Iio] at hx
  rw [(h2 x).deriv]
  rcases le_or_gt x 0 with h | h
  · simp [expNegInvGlue.zero_of_nonpos h]
  · refine mul_nonneg ?_ (expNegInvGlue.nonneg x)
    have h3 : 2 ≤ x⁻¹ := by
      rw [le_inv_comm₀ two_pos h]
      linarith
    have h4 : x⁻¹ ^ 4 - 2 * x⁻¹ ^ 3 = x⁻¹ ^ 3 * (x⁻¹ - 2) := by ring
    rw [h4]
    exact mul_nonneg (by positivity) (by linarith)

/-- The height of an arch is concave. -/
theorem concaveOn_arch : ConcaveOn ℝ (Icc 0 1) arch := by
  have h1 : ConvexOn ℝ (Icc 0 1) fun s : ℝ => expNegInvGlue (1 / 2 - 2 * s) :=
    ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => by
      have h := convexOn_expNegInvGlue.2 (x := 1 / 2 - 2 * x) (y := 1 / 2 - 2 * y)
        (mem_Iic.2 (by linarith [hx.1])) (mem_Iic.2 (by linarith [hy.1])) ha hb hab
      have h2 : a • (1 / 2 - 2 * x) + b • (1 / 2 - 2 * y) = 1 / 2 - 2 * (a • x + b • y) := by
        simp only [smul_eq_mul]
        linear_combination hab / 2
      rwa [h2] at h⟩
  have h2 : ConvexOn ℝ (Icc 0 1) fun s : ℝ => expNegInvGlue (2 * s - 3 / 2) :=
    ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => by
      have h := convexOn_expNegInvGlue.2 (x := 2 * x - 3 / 2) (y := 2 * y - 3 / 2)
        (mem_Iic.2 (by linarith [hx.2])) (mem_Iic.2 (by linarith [hy.2])) ha hb hab
      have h2 : a • (2 * x - 3 / 2) + b • (2 * y - 3 / 2) = 2 * (a • x + b • y) - 3 / 2 := by
        simp only [smul_eq_mul]
        linear_combination -(3 / 2) * hab
      rwa [h2] at h⟩
  exact (concaveOn_const 1 (convex_Icc _ _)).sub ((h1.add h2).smul (Real.exp_pos 2).le)

/-- An arch starts on the real line. -/
theorem arch_zero : arch 0 = 0 := by
  rw [arch, expNegInvGlue.zero_of_nonpos (x := 2 * 0 - 3 / 2) (by norm_num), expNegInvGlue]
  norm_num
  rw [← Real.exp_add]
  norm_num

/-- An arch is symmetric. -/
theorem arch_symm (s : ℝ) : arch (1 - s) = arch s := by
  rw [arch, arch, add_comm, show 2 * (1 - s) - 3 / 2 = 1 / 2 - 2 * s by ring,
    show 1 / 2 - 2 * (1 - s) = 2 * s - 3 / 2 by ring]

/-- An arch ends on the real line. -/
theorem arch_one : arch 1 = 0 := by
  rw [← arch_zero, ← arch_symm, sub_self]

/-- An arch is flat near its middle. -/
theorem arch_middle {s : ℝ} (h : s ∈ Icc (1 / 4 : ℝ) (3 / 4)) : arch s = 1 := by
  rw [arch, expNegInvGlue.zero_of_nonpos (by linarith [h.1]),
    expNegInvGlue.zero_of_nonpos (by linarith [h.2])]
  ring

/-- Between its ends an arch lies in the upper half plane. -/
theorem arch_pos {s : ℝ} (h : s ∈ Ioo (0 : ℝ) 1) : 0 < arch s := by
  wlog h1 : s ≤ 1 / 2 generalizing s
  · rw [← arch_symm]
    exact this ⟨by linarith [h.2], by linarith [h.1]⟩ (by linarith [not_le.1 h1])
  have h2 := concaveOn_arch.2 (left_mem_Icc.2 zero_le_one)
    (show (1 / 2 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    (show 0 ≤ 1 - 2 * s by linarith) (show 0 ≤ 2 * s by linarith [h.1]) (by ring)
  rw [arch_zero, arch_middle (s := 1 / 2) (by constructor <;> norm_num)] at h2
  have h3 : (1 - 2 * s) • (0 : ℝ) + (2 * s) • (1 / 2 : ℝ) = s := by
    simp only [smul_eq_mul]
    ring
  rw [h3] at h2
  simp only [smul_eq_mul] at h2
  linarith [h.1]

/-- An arch over a shorter segment lies below that over a longer one. -/
theorem arch_lt {a b c d s t : ℝ} (hc : c < a) (hab : a < b) (hd : b < d) (hs : s ∈ Icc (0 : ℝ) 1)
    (h : (1 - s) * a + s * b = (1 - t) * c + t * d) :
    (b - a) * arch s < (d - c) * arch t := by
  have h0 : 0 < d - c := by linarith
  have h1 : 0 < (d - c) - (b - a) := by linarith
  let q := (a - c) / ((d - c) - (b - a))
  have hq : q ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (by linarith) h1, (div_lt_one h1).2 (by linarith)⟩
  have hq' : q * ((d - c) - (b - a)) = a - c := div_mul_cancel₀ _ h1.ne'
  have h2 := concaveOn_arch.2 hs ⟨hq.1.le, hq.2.le⟩
    (show 0 ≤ (b - a) / (d - c) from div_nonneg (by linarith) h0.le)
    (show 0 ≤ ((d - c) - (b - a)) / (d - c) from div_nonneg h1.le h0.le) (by field_simp; ring)
  have h3 : ((b - a) / (d - c)) • s + (((d - c) - (b - a)) / (d - c)) • q = t := by
    simp only [smul_eq_mul]
    field_simp
    linear_combination hq' + h
  rw [h3] at h2
  simp only [smul_eq_mul] at h2
  have h4 := arch_pos hq
  have h5 : (b - a) * arch s + ((d - c) - (b - a)) * arch q ≤ (d - c) * arch t := by
    have := mul_le_mul_of_nonneg_left h2 h0.le
    have h6 : (d - c) * ((b - a) / (d - c) * arch s + ((d - c) - (b - a)) / (d - c) * arch q) =
      (b - a) * arch s + ((d - c) - (b - a)) * arch q := by field_simp
    linarith
  nlinarith [mul_pos h1 h4]

/-- The height of an arch is smooth. -/
theorem contDiff_arch : ContDiff ℝ ∞ arch :=
  contDiff_const.sub (contDiff_const.mul ((expNegInvGlue.contDiff.comp (by fun_prop)).add
    (expNegInvGlue.contDiff.comp (by fun_prop))))

/-- The real part of a nested arc runs along the segment between its ends. -/
theorem re_nestedArcs (μ : Fin (2 * n) → ℝ) (k : Fin n) (s : ℝ) : (nestedArcs μ k s).re =
    (1 - s) * μ ⟨n - 1 - k.val, by omega⟩ + s * μ ⟨n + k.val, by omega⟩ := by
  simp [nestedArcs]
  ring

/-- The height of a nested arc. -/
theorem im_nestedArcs (μ : Fin (2 * n) → ℝ) (k : Fin n) (s : ℝ) : (nestedArcs μ k s).im =
    (μ ⟨n + k.val, by omega⟩ - μ ⟨n - 1 - k.val, by omega⟩) * arch s := by
  simp [nestedArcs]

/-- Near its midpoint a nested arc is a straight line. -/
theorem nestedArcs_middle (μ : Fin (2 * n) → ℝ) (k : Fin n) {s : ℝ} (h : |s - 1 / 2| < 1 / 4) :
    nestedArcs μ k s = nestedArcs μ k (1 / 2) +
      (s - 1 / 2) * (μ ⟨n + k.val, by omega⟩ - μ ⟨n - 1 - k.val, by omega⟩) := by
  rw [abs_lt] at h
  rw [nestedArcs, nestedArcs, arch_middle ⟨by linarith, by linarith⟩,
    arch_middle (s := 1 / 2) (by constructor <;> norm_num)]
  push_cast
  ring

/-- **The nested arcs are a crossingless matching** of increasing points. -/
theorem isCrossinglessMatching_nestedArcs {μ : Fin (2 * n) → ℝ} (hμ : StrictMono μ) :
    IsCrossinglessMatching (nestedArcs μ) := by
  have hlt : ∀ k : Fin n, μ ⟨n - 1 - k.val, by omega⟩ < μ ⟨n + k.val, by omega⟩ := fun k =>
    hμ (Fin.lt_def.2 (by dsimp only; omega))
  have hc : ∀ k, ContDiff ℝ ∞ (nestedArcs μ k) := fun k =>
    contDiff_const.add (contDiff_const.mul (Complex.ofRealCLM.contDiff.add
      ((Complex.ofRealCLM.contDiff.comp contDiff_arch).mul contDiff_const)))
  refine ⟨fun k => ⟨hc k, fun s _ t _ h => ?_, fun s _ h => ?_, _, Metric.eventually_nhds_iff.2
    ⟨1 / 4, by norm_num, fun {s} hs => nestedArcs_middle μ k hs⟩⟩, fun k l hkl => ?_⟩
  · have h1 := congrArg Complex.re h
    rw [re_nestedArcs, re_nestedArcs] at h1
    have h2 : (s - t) * (μ ⟨n + k.val, by omega⟩ - μ ⟨n - 1 - k.val, by omega⟩) = 0 := by
      linear_combination h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 (hlt k).ne'))
  · have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      (((hc k).differentiable (by simp)) s).hasDerivAt
    rw [h, map_zero] at h1
    have h2 : HasDerivAt (fun s => (1 - s) * μ ⟨n - 1 - k.val, by omega⟩ +
        s * μ ⟨n + k.val, by omega⟩) (μ ⟨n + k.val, by omega⟩ - μ ⟨n - 1 - k.val, by omega⟩) s :=
      ((((hasDerivAt_id s).const_sub 1).mul_const _).add
        ((hasDerivAt_id s).mul_const _)).congr_deriv (by ring)
    have h3 := h1.unique (h2.congr_of_eventuallyEq (.of_forall fun t => re_nestedArcs μ k t))
    linarith [hlt k]
  · wlog h : k < l generalizing k l
    · exact (this l k hkl.symm (hkl.lt_or_gt.resolve_left h)).symm
    rw [disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, -, hst⟩
    have h1 := congrArg Complex.re hst
    have h2 := congrArg Complex.im hst
    rw [re_nestedArcs, re_nestedArcs] at h1
    rw [im_nestedArcs, im_nestedArcs] at h2
    exact (arch_lt (hμ (Fin.lt_def.2 (by dsimp only; have := Fin.lt_def.1 h; omega))) (hlt k)
      (hμ (Fin.lt_def.2 (by dsimp only; have := Fin.lt_def.1 h; omega))) hs h1.symm).ne' h2

end FurtherTheory.SymplecticKhovanov
