/-
The solution of a linear differential equation in a Banach algebra as a smooth function of the
parameters, with bounds on its derivatives.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Canon.Lemmas.Analysis.PrimitiveDerivBound

/-!
# Linear differential equations depending on parameters

For a smooth function `β (x, τ)` with values in a Banach algebra, the series of iterated
integrals `Pₙ₊₁ (x, τ) = ∫₀^τ β Pₙ`, `P₀ = 1`, sums for `τ ∈ [0, 1]` to the solution of
`u' = β u`, `u 0 = 1`.

## Main results

* `LinearTransport.hasDerivWithinAt_solution`, `LinearTransport.eq_solution`: existence and
  uniqueness of the solution.
* `LinearTransport.contDiff_solution`: it is smooth in the parameter.
* `LinearTransport.norm_iteratedFDeriv_solution_le`: its derivatives of order at most `m` in the
  parameter are at most `exp (2 ^ m R)` where those of `β` are at most `R`.
-/

open Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace LinearTransport

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The iterated integrals `P₀ = 1`, `Pₙ₊₁ (x, τ) = ∫₀^τ β (x, σ) Pₙ (x, σ)`, with the integral
written over the unit interval. -/
def term (β : E × ℝ → 𝔸) : ℕ → E × ℝ → 𝔸
  | 0, _ => 1
  | n + 1, p => p.2 • ∫ t in (0 : ℝ)..1, β (p.1, p.2 * t) * term β n (p.1, p.2 * t)

/-- The sum of the iterated integrals. -/
def solution (β : E × ℝ → 𝔸) (p : E × ℝ) : 𝔸 :=
  ∑' n, term β n p

variable {β : E × ℝ → 𝔸}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The iterated integral of order `n + 1` is the integral of `β` times that of order `n`. -/
theorem term_succ_eq_integral (n : ℕ) (x : E) (τ : ℝ) :
    term β (n + 1) (x, τ) = ∫ σ in (0 : ℝ)..τ, β (x, σ) * term β n (x, σ) := by
  show τ • ∫ t in (0 : ℝ)..1, β (x, τ * t) * term β n (x, τ * t) = _
  rw [intervalIntegral.smul_integral_comp_mul_left (fun σ => β (x, σ) * term β n (x, σ)) τ,
    mul_zero, mul_one]

variable [FiniteDimensional ℝ E]

/-- The iterated integrals of a smooth function are smooth. -/
theorem contDiff_term (hβ : ContDiff ℝ ∞ β) (n : ℕ) : ContDiff ℝ ∞ (term β n) := by
  induction n with
  | zero => exact contDiff_const
  | succ n ih =>
    have hg : ContDiff ℝ ∞ fun q : (E × ℝ) × ℝ => (q.1.1, q.1.2 * q.2) := by fun_prop
    have h := ParametricInterval.contDiffOn_integral (a := (0 : ℝ)) (b := 1) isOpen_univ
      (f := fun q : (E × ℝ) × ℝ => β (q.1.1, q.1.2 * q.2) * term β n (q.1.1, q.1.2 * q.2))
      ((hβ.comp hg).mul (ih.comp hg)).contDiffOn
    exact contDiff_snd.smul (contDiffOn_univ.1 h)

variable [NormOneClass 𝔸]

/-- Where the derivatives of order at most `m` of `β` in the parameter are at most `R` for the
times in `[0, 1]`, those of the iterated integral of order `n` are at most
`(2 ^ m R τ) ^ n / n!`. -/
theorem norm_iteratedFDeriv_term_le (hβ : ContDiff ℝ ∞ β) {m : ℕ} {R : ℝ} {x : E}
    (hR : ∀ i ≤ m, ∀ τ ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ i (fun y => β (y, τ)) x‖ ≤ R)
    (n : ℕ) : ∀ k ≤ m, ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ k (fun y => term β n (y, τ)) x‖ ≤ (2 ^ m * R * τ) ^ n / n.factorial := by
  induction n with
  | zero =>
    intro k _ τ _
    rcases eq_or_ne k 0 with rfl | hk
    · simp [term]
    · simp [term, iteratedFDeriv_const_of_ne hk]
  | succ n ih =>
    intro k hk τ hτ
    have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 (Nat.zero_le m) 0 ⟨le_rfl, zero_le_one⟩)
    set C : ℝ := 2 ^ m * R with hC
    have hC0 : 0 ≤ C := by positivity
    set f : E × ℝ → 𝔸 := fun q => β (q.1, τ * q.2) * term β n (q.1, τ * q.2) with hf
    have hg : ContDiff ℝ ∞ fun q : E × ℝ => (q.1, τ * q.2) := by fun_prop
    have hfc : ContDiff ℝ ∞ f := (hβ.comp hg).mul ((contDiff_term hβ n).comp hg)
    have hint : ContDiff ℝ ∞ fun y => ∫ t in (0 : ℝ)..1, f (y, t) :=
      contDiffOn_univ.1 (ParametricInterval.contDiffOn_integral isOpen_univ hfc.contDiffOn)
    have hsmul : iteratedFDeriv ℝ k (fun y => term β (n + 1) (y, τ)) x =
        τ • iteratedFDeriv ℝ k (fun y => ∫ t in (0 : ℝ)..1, f (y, t)) x :=
      iteratedFDeriv_const_smul_apply (a := τ) ((hint.of_le (mod_cast le_top)).contDiffAt)
    have hbound : ‖iteratedFDeriv ℝ k (fun y => ∫ t in (0 : ℝ)..1, f (y, t)) x‖ ≤
        ∫ t in (0 : ℝ)..1, C * ((C * (τ * t)) ^ n / n.factorial) := by
      refine PrimitiveDerivBound.norm_iteratedFDeriv_integral_le k hfc (by fun_prop)
        fun t ht => ?_
      have hτt : τ * t ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg hτ.1 ht.1, (mul_le_mul hτ.2 ht.2 ht.1 zero_le_one).trans (by rw [mul_one])⟩
      refine (norm_iteratedFDeriv_mul_le (hβ.comp (by fun_prop : ContDiff ℝ ∞ fun y : E => (y, τ * t)))
        ((contDiff_term hβ n).comp (by fun_prop : ContDiff ℝ ∞ fun y : E => (y, τ * t))) x
        (mod_cast le_top)).trans ?_
      have hB : 0 ≤ (C * (τ * t)) ^ n / n.factorial :=
        div_nonneg (pow_nonneg (mul_nonneg hC0 hτt.1) n) (Nat.cast_nonneg _)
      calc _ ≤ ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * (R * ((C * (τ * t)) ^ n / n.factorial)) := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [Finset.mem_range, Nat.lt_succ_iff] at hi
              rw [mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              exact mul_le_mul (hR i (hi.trans hk) _ hτt)
                (ih (k - i) ((Nat.sub_le k i).trans hk) _ hτt) (norm_nonneg _) hR0
        _ = 2 ^ k * (R * ((C * (τ * t)) ^ n / n.factorial)) := by
              rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
              norm_num
        _ ≤ C * ((C * (τ * t)) ^ n / n.factorial) := by
              rw [← mul_assoc (2 ^ k : ℝ) R]
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hR0) hB
              exact pow_le_pow_right₀ (by norm_num) hk
    rw [hsmul, norm_smul, Real.norm_of_nonneg hτ.1]
    refine (mul_le_mul_of_nonneg_left hbound hτ.1).trans (le_of_eq ?_)
    have he : (fun t : ℝ => C * ((C * (τ * t)) ^ n / n.factorial)) =
        fun t : ℝ => C ^ (n + 1) * τ ^ n / n.factorial * t ^ n := by
      funext t
      rw [mul_pow, mul_pow]
      ring
    rw [he, intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- For a bound `R` on `β` at the parameter `x`, the iterated integral of order `n` is at most
`(R τ) ^ n / n!`. -/
theorem norm_term_le (hβ : ContDiff ℝ ∞ β) {R : ℝ} {x : E}
    (hR : ∀ τ ∈ Icc (0 : ℝ) 1, ‖β (x, τ)‖ ≤ R) (n : ℕ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖term β n (x, τ)‖ ≤ (R * τ) ^ n / n.factorial := by
  have h := norm_iteratedFDeriv_term_le hβ (m := 0) (R := R) (x := x)
    (fun i hi σ hσ => by
      rw [Nat.le_zero.1 hi, norm_iteratedFDeriv_zero]
      exact hR σ hσ) n 0 le_rfl τ hτ
  simpa using h

omit [FiniteDimensional ℝ E] [NormOneClass 𝔸] in
/-- A smooth function is bounded over the times in `[0, 1]` at each parameter. -/
theorem exists_bound (hβ : ContDiff ℝ ∞ β) (x : E) :
    ∃ R, 0 ≤ R ∧ ∀ τ ∈ Icc (0 : ℝ) 1, ‖β (x, τ)‖ ≤ R := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (f := fun τ => β (x, τ)) (hβ.continuous.comp (by fun_prop)).continuousOn
  exact ⟨max R 0, le_max_right _ _, fun τ hτ => (hR τ hτ).trans (le_max_left _ _)⟩

variable [CompleteSpace 𝔸]

/-- The series of iterated integrals converges for the times in `[0, 1]`. -/
theorem summable_term (hβ : ContDiff ℝ ∞ β) (x : E) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    Summable fun n => term β n (x, τ) := by
  obtain ⟨R, -, hR⟩ := exists_bound hβ x
  exact .of_norm_bounded (Real.summable_pow_div_factorial _) fun n => norm_term_le hβ hR n hτ

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormOneClass 𝔸]
  [CompleteSpace 𝔸] in
/-- The sum starts at `1`. -/
theorem solution_zero (x : E) : solution β (x, 0) = 1 := by
  rw [solution, tsum_eq_single 0]
  · rfl
  · rintro (_ | n) hn
    · exact absurd rfl hn
    · simp [term]

/-- The sum is continuous in the time on `[0, 1]`. -/
theorem continuousOn_solution (hβ : ContDiff ℝ ∞ β) (x : E) :
    ContinuousOn (fun τ => solution β (x, τ)) (Icc 0 1) := by
  obtain ⟨R, hR0, hR⟩ := exists_bound hβ x
  refine continuousOn_tsum
    (fun n => ((contDiff_term hβ n).continuous.comp (by fun_prop)).continuousOn)
    (Real.summable_pow_div_factorial R) fun n τ hτ => (norm_term_le hβ hR n hτ).trans ?_
  have h : R * τ ≤ R := mul_le_of_le_one_right hR0 hτ.2
  have h' : 0 ≤ R * τ := mul_nonneg hR0 hτ.1
  gcongr

/-- The sum is `1` plus the integral of `β` times it. -/
theorem solution_eq_add_integral (hβ : ContDiff ℝ ∞ β) (x : E) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    solution β (x, τ) = 1 + ∫ σ in (0 : ℝ)..τ, β (x, σ) * solution β (x, σ) := by
  obtain ⟨R, hR0, hR⟩ := exists_bound hβ x
  have hI : uIoc 0 τ ⊆ Icc (0 : ℝ) 1 := by
    rw [uIoc_of_le hτ.1]
    exact fun σ hσ => ⟨hσ.1.le, hσ.2.trans hτ.2⟩
  have hsum : HasSum (fun n => ∫ σ in (0 : ℝ)..τ, β (x, σ) * term β n (x, σ))
      (∫ σ in (0 : ℝ)..τ, β (x, σ) * solution β (x, σ)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => R * (R ^ n / n.factorial)) (fun n => ?_) (fun n => ae_of_all _ fun σ hσ => ?_)
      (ae_of_all _ fun σ _ => (Real.summable_pow_div_factorial R).mul_left R)
      intervalIntegrable_const (ae_of_all _ fun σ hσ => ?_)
    · exact ((hβ.continuous.comp (by fun_prop : Continuous fun σ : ℝ => (x, σ))).mul
        ((contDiff_term hβ n).continuous.comp
          (by fun_prop : Continuous fun σ : ℝ => (x, σ)))).aestronglyMeasurable
    · refine (norm_mul_le _ _).trans (mul_le_mul (hR σ (hI hσ))
        ((norm_term_le hβ hR n (hI hσ)).trans ?_) (norm_nonneg _) hR0)
      have h : R * σ ≤ R := mul_le_of_le_one_right hR0 (hI hσ).2
      have h' : 0 ≤ R * σ := mul_nonneg hR0 (hI hσ).1
      gcongr
    · exact (summable_term hβ x (hI hσ)).hasSum.mul_left _
  rw [solution, (summable_term hβ x hτ).tsum_eq_zero_add]
  simp only [term_succ_eq_integral]
  rw [hsum.tsum_eq]
  rfl

/-- The sum solves `u' = β u` on `[0, 1]`. -/
theorem hasDerivWithinAt_solution (hβ : ContDiff ℝ ∞ β) (x : E) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t => solution β (x, t)) (β (x, τ) * solution β (x, τ)) (Icc 0 1) τ := by
  have hc : ContinuousOn (fun σ => β (x, σ) * solution β (x, σ)) (Icc 0 1) :=
    (hβ.continuous.comp (by fun_prop : Continuous fun σ : ℝ => (x, σ))).continuousOn.mul
      (continuousOn_solution hβ x)
  have : Fact (τ ∈ Icc (0 : ℝ) 1) := ⟨hτ⟩
  have hi : IntervalIntegrable (fun σ => β (x, σ) * solution β (x, σ)) volume 0 τ :=
    (hc.mono (Icc_subset_Icc le_rfl hτ.2)).intervalIntegrable_of_Icc hτ.1
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc (0 : ℝ) 1)
    (t := Icc (0 : ℝ) 1) hi
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc τ) (hc τ hτ)
  exact (hd.const_add 1).congr (fun t ht => solution_eq_add_integral hβ x ht)
    (solution_eq_add_integral hβ x hτ)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [NormOneClass 𝔸] [CompleteSpace 𝔸] in
/-- Two solutions of a linear equation on `[0, 1]` with one initial value agree. -/
theorem eqOn_of_hasDerivWithinAt {γ u v : ℝ → 𝔸} (hγ : ContinuousOn γ (Icc (0 : ℝ) 1))
    (hu : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (γ τ * u τ) (Icc 0 1) τ)
    (hv : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v (γ τ * v τ) (Icc 0 1) τ) (h0 : u 0 = v 0) :
    EqOn u v (Icc 0 1) := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ
  refine ODE_solution_unique_of_mem_Icc_right (v := fun t z => γ t * z) (s := fun _ => univ)
    (K := K.toNNReal) (fun t ht => ?_) (fun t ht => (hu t ht).continuousWithinAt)
    (fun t ht => (hu t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun t _ => mem_univ _) (fun t ht => (hv t ht).continuousWithinAt)
    (fun t ht => (hv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun t _ => mem_univ _) h0
  refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun z w => ?_)
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    ((hK t (Ico_subset_Icc_self ht)).trans (Real.le_coe_toNNReal K)) (norm_nonneg _))

/-- A solution of `u' = β u` on `[0, 1]` from `1` is the sum of the iterated integrals. -/
theorem eq_solution (hβ : ContDiff ℝ ∞ β) (x : E) {u : ℝ → 𝔸} (hu0 : u 0 = 1)
    (hu : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (β (x, τ) * u τ) (Icc 0 1) τ) :
    ∀ τ ∈ Icc (0 : ℝ) 1, u τ = solution β (x, τ) :=
  eqOn_of_hasDerivWithinAt (hβ.continuous.comp (by fun_prop)).continuousOn hu
    (fun _ hτ => hasDerivWithinAt_solution hβ x hτ) (hu0.trans (solution_zero x).symm)

omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in
/-- Near every parameter the sum of the iterated integrals is that of a function whose
derivatives in the parameter are bounded on all of `E × [0, 1]`. -/
theorem exists_bounded_modification (hβ : ContDiff ℝ ∞ β) (x : E) :
    ∃ β' : E × ℝ → 𝔸, ContDiff ℝ ∞ β' ∧
      (∀ᶠ y in 𝓝 x, ∀ τ, β' (y, τ) = β (y, τ)) ∧
      ∀ k : ℕ, ∃ R, ∀ i ≤ k, ∀ y : E, ∀ τ ∈ Icc (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ i (fun z => β' (z, τ)) y‖ ≤ R := by
  let χ : ContDiffBump x := ⟨1, 2, zero_lt_one, one_lt_two⟩
  set β' : E × ℝ → 𝔸 := fun p => χ p.1 • β p with hβ'
  have hc : ContDiff ℝ ∞ β' := (χ.contDiff.comp contDiff_fst).smul hβ
  refine ⟨β', hc, ?_, fun k => ?_⟩
  · filter_upwards [χ.eventuallyEq_one] with y hy τ
    rw [hβ']
    simp only [hy, Pi.one_apply, one_smul]
  · have hK : IsCompact (Metric.closedBall x 2 ×ˢ Icc (0 : ℝ) 1) :=
      (isCompact_closedBall x 2).prod isCompact_Icc
    choose R hR using fun i : ℕ =>
      hK.exists_bound_of_continuousOn (hc.continuous_iteratedFDeriv (mod_cast le_top : (i : WithTop ℕ∞) ≤ ∞)).continuousOn
    refine ⟨∑ i ∈ Finset.range (k + 1), |R i|, fun i hi y τ hτ => ?_⟩
    have hle : |R i| ≤ ∑ i ∈ Finset.range (k + 1), |R i| :=
      Finset.single_le_sum (f := fun i => |R i|) (fun j _ => abs_nonneg (R j))
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    refine le_trans ?_ hle
    by_cases hy : y ∈ Metric.closedBall x 2
    · have h := (ContinuousLinearMap.inl ℝ E ℝ).iteratedFDeriv_comp_right
        (f := fun p : E × ℝ => β' (p + ((0 : E), τ)))
        ((hc.comp (contDiff_id.add contDiff_const)).of_le (mod_cast le_top)) y
        (le_refl (i : WithTop ℕ∞))
      have e : (fun p : E × ℝ => β' (p + ((0 : E), τ))) ∘ ContinuousLinearMap.inl ℝ E ℝ =
          fun z => β' (z, τ) := by
        funext z
        simp
      rw [e] at h
      rw [h, iteratedFDeriv_comp_add_right]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
        fun _ _ => ContinuousLinearMap.norm_inl_le_one ℝ E ℝ)).trans ?_
      have : (ContinuousLinearMap.inl ℝ E ℝ y + ((0 : E), τ)) = (y, τ) := by simp
      rw [this]
      exact (hR i (y, τ) ⟨hy, hτ⟩).trans (le_abs_self _)
    · have h0 : (fun z => β' (z, τ)) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
        rw [hβ']
        simp only
        rw [χ.zero_of_le_dist (le_of_lt (not_le.1 fun h => hz h)), zero_smul]
      rw [(h0.iteratedFDeriv ℝ i).eq_of_nhds]
      rcases eq_or_ne i 0 with rfl | hi0
      · simp
      · simp [iteratedFDeriv_const_of_ne hi0]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormOneClass 𝔸]
  [CompleteSpace 𝔸] in
/-- The iterated integrals at a parameter depend only on `β` at that parameter. -/
theorem term_congr {β' : E × ℝ → 𝔸} {x : E} (h : ∀ τ, β' (x, τ) = β (x, τ)) (n : ℕ) (τ : ℝ) :
    term β' n (x, τ) = term β n (x, τ) := by
  induction n generalizing τ with
  | zero => rfl
  | succ n ih => simp only [term, h, ih]

/-- The sum of the iterated integrals is smooth in the parameter. -/
theorem contDiff_solution (hβ : ContDiff ℝ ∞ β) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ fun x => solution β (x, τ) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  obtain ⟨β', hc, heq, hbd⟩ := exists_bounded_modification hβ x
  choose R hR using hbd
  have hb : ∀ (k n : ℕ) (y : E), (k : ℕ∞) ≤ (⊤ : ℕ∞) →
      ‖iteratedFDeriv ℝ k (fun z => term β' n (z, τ)) y‖ ≤ (2 ^ k * |R k|) ^ n / n.factorial := by
    intro k n y _
    refine (norm_iteratedFDeriv_term_le hc (m := k) (R := |R k|) (x := y)
      (fun i hi σ hσ => (hR k i hi y σ hσ).trans (le_abs_self _)) n k le_rfl τ hτ).trans ?_
    have h' : (0 : ℝ) ≤ 2 ^ k * |R k| * τ := mul_nonneg (by positivity) hτ.1
    have h : 2 ^ k * |R k| * τ ≤ 2 ^ k * |R k| := mul_le_of_le_one_right (by positivity) hτ.2
    gcongr
  have hs : ContDiff ℝ ∞ fun y => solution β' (y, τ) :=
    contDiff_tsum (fun n => (contDiff_term hc n).comp (by fun_prop))
      (fun k _ => Real.summable_pow_div_factorial _) hb
  refine hs.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [heq] with y hy
  exact tsum_congr fun n => (term_congr hy n τ).symm

/-- The derivatives of order at most `m` of the sum in the parameter are at most
`exp (2 ^ m R)`, where those of `β` are at most `R` for all times in `[0, 1]`. -/
theorem norm_iteratedFDeriv_solution_le (hβ : ContDiff ℝ ∞ β) {m : ℕ} {R : ℝ} {x : E}
    (hR : ∀ i ≤ m, ∀ τ ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ i (fun y => β (y, τ)) x‖ ≤ R)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖iteratedFDeriv ℝ m (fun y => solution β (y, τ)) x‖ ≤ Real.exp (2 ^ m * R) := by
  obtain ⟨β', hc, heq, hbd⟩ := exists_bounded_modification hβ x
  choose R' hR' using hbd
  have hb : ∀ (k n : ℕ) (y : E), (k : ℕ∞) ≤ (⊤ : ℕ∞) →
      ‖iteratedFDeriv ℝ k (fun z => term β' n (z, τ)) y‖ ≤ (2 ^ k * |R' k| * τ) ^ n / n.factorial :=
    fun k n y _ => norm_iteratedFDeriv_term_le hc
      (fun i hi σ hσ => (hR' k i hi y σ hσ).trans (le_abs_self _)) n k le_rfl τ hτ
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 (Nat.zero_le m) 0 ⟨le_rfl, zero_le_one⟩)
  have hsol : (fun y => solution β (y, τ)) =ᶠ[𝓝 x] fun y => solution β' (y, τ) := by
    filter_upwards [heq] with y hy
    exact tsum_congr fun n => (term_congr hy n τ).symm
  rw [(hsol.iteratedFDeriv ℝ m).eq_of_nhds]
  show ‖iteratedFDeriv ℝ m (fun y => ∑' n, term β' n (y, τ)) x‖ ≤ _
  rw [iteratedFDeriv_tsum_apply (N := (⊤ : ℕ∞)) (f := fun n y => term β' n (y, τ))
    (fun n => (contDiff_term hc n).comp (by fun_prop))
    (fun k _ => Real.summable_pow_div_factorial _) hb le_top x]
  have hR1 : ∀ i ≤ m, ∀ σ ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ i (fun y => β' (y, σ)) x‖ ≤ R := fun i hi σ hσ => by
    have h : (fun y => β' (y, σ)) =ᶠ[𝓝 x] fun y => β (y, σ) := by
      filter_upwards [heq] with y hy
      exact hy σ
    rw [(h.iteratedFDeriv ℝ i).eq_of_nhds]
    exact hR i hi σ hσ
  have hle : ∀ n, ‖iteratedFDeriv ℝ m (fun y => term β' n (y, τ)) x‖ ≤
      (2 ^ m * R) ^ n / n.factorial := fun n => by
    refine (norm_iteratedFDeriv_term_le hc hR1 n m le_rfl τ hτ).trans ?_
    have h' : (0 : ℝ) ≤ 2 ^ m * R * τ := mul_nonneg (by positivity) hτ.1
    have h : 2 ^ m * R * τ ≤ 2 ^ m * R := mul_le_of_le_one_right (by positivity) hτ.2
    gcongr
  refine tsum_of_norm_bounded ?_ hle
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (Real.summable_pow_div_factorial _).hasSum

end LinearTransport
