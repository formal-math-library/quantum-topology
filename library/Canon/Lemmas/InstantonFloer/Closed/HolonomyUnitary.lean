/-
Linear differential equations in the quaternions with imaginary coefficient, depending on
parameters: bounds by integrals over the time, and expansion along a direction.
-/
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Quaternion
import Canon.Lemmas.InstantonFloer.Closed.HolonomyTimeOne

/-!
# Linear equations with imaginary quaternion coefficient

For `u' = β (x, τ) u`, `u 0 = 1`, with `β` imaginary the solution consists of unit quaternions, so
conjugating by the solution at one parameter removes the values of `β` there: the derivatives in
the parameter are bounded by the integrals over the time of those of `β` of positive order alone.
Along the coefficients `β + s δ` the solution is a power series in `s` whose terms are iterated
integrals of `ū δ u`.

## Main results

* `LinearTransport.norm_iteratedFDeriv_term_le_integral`: a bound by the integral over the time.
* `LinearTransport.norm_iteratedFDeriv_solution_le_frozen`: the bound with the value removed.
* `LinearTransport.solution_add_smul`: the expansion along a direction.
* `LinearTransport.iteratedDeriv_solution_add_smul`: its derivatives at `s = 0`.
-/

open Set MeasureTheory Filter
open scoped ContDiff Topology Quaternion RealInnerProductSpace

noncomputable section

namespace LinearTransport

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section Algebra

variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸] {β : E × ℝ → 𝔸}

/-- Where the derivatives of order at most `m` of `β` in the parameter are at most `R τ`, those of
the iterated integral of order `n` are at most `(2 ^ m ∫₀^τ R) ^ n / n!`. -/
theorem norm_iteratedFDeriv_term_le_integral (hβ : ContDiff ℝ ∞ β) {m : ℕ} {R : ℝ → ℝ}
    (hRc : Continuous R) (hR0 : ∀ t, 0 ≤ R t) {x : E}
    (hR : ∀ i ≤ m, ∀ τ ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ i (fun y => β (y, τ)) x‖ ≤ R τ)
    (n : ℕ) : ∀ k ≤ m, ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ k (fun y => term β n (y, τ)) x‖ ≤
        (2 ^ m * ∫ σ in (0 : ℝ)..τ, R σ) ^ n / n.factorial := by
  set G : ℝ → ℝ := fun τ => 2 ^ m * ∫ σ in (0 : ℝ)..τ, R σ with hG
  have hG' : ∀ s, HasDerivAt G (2 ^ m * R s) s := fun s =>
    (hRc.integral_hasStrictDerivAt 0 s).hasDerivAt.const_mul _
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun s => (hG' s).continuousAt
  have hG0 : ∀ s, 0 ≤ s → 0 ≤ G s := fun s hs =>
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hs fun r _ => hR0 r)
  induction n with
  | zero =>
    intro k _ τ hτ
    rcases eq_or_ne k 0 with rfl | hk
    · simp [term]
    · simp [term, iteratedFDeriv_const_of_ne hk]
  | succ n ih =>
    intro k hk τ hτ
    set f : E × ℝ → 𝔸 := fun q => β (q.1, τ * q.2) * term β n (q.1, τ * q.2) with hf
    have hg : ContDiff ℝ ∞ fun q : E × ℝ => (q.1, τ * q.2) := by fun_prop
    have hfc : ContDiff ℝ ∞ f := (hβ.comp hg).mul ((contDiff_term hβ n).comp hg)
    have hint : ContDiff ℝ ∞ fun y => ∫ t in (0 : ℝ)..1, f (y, t) :=
      contDiffOn_univ.1 (ParametricInterval.contDiffOn_integral isOpen_univ hfc.contDiffOn)
    have hsmul : iteratedFDeriv ℝ k (fun y => term β (n + 1) (y, τ)) x =
        τ • iteratedFDeriv ℝ k (fun y => ∫ t in (0 : ℝ)..1, f (y, t)) x :=
      iteratedFDeriv_const_smul_apply (a := τ) ((hint.of_le (mod_cast le_top)).contDiffAt)
    set B : ℝ → ℝ := fun σ => 2 ^ m * R σ * (G σ ^ n / n.factorial) with hB
    have hBc : Continuous B := (continuous_const.mul hRc).mul ((hGc.pow n).div_const _)
    have hbound : ‖iteratedFDeriv ℝ k (fun y => ∫ t in (0 : ℝ)..1, f (y, t)) x‖ ≤
        ∫ t in (0 : ℝ)..1, B (τ * t) := by
      refine PrimitiveDerivBound.norm_iteratedFDeriv_integral_le k hfc (by fun_prop)
        fun t ht => ?_
      have hτt : τ * t ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg hτ.1 ht.1, (mul_le_mul hτ.2 ht.2 ht.1 zero_le_one).trans (by rw [mul_one])⟩
      refine (norm_iteratedFDeriv_mul_le
        (hβ.comp (by fun_prop : ContDiff ℝ ∞ fun y : E => (y, τ * t)))
        ((contDiff_term hβ n).comp (by fun_prop : ContDiff ℝ ∞ fun y : E => (y, τ * t))) x
        (mod_cast le_top)).trans ?_
      have hQ : 0 ≤ G (τ * t) ^ n / n.factorial :=
        div_nonneg (pow_nonneg (hG0 _ hτt.1) n) (Nat.cast_nonneg _)
      calc _ ≤ ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * (R (τ * t) * (G (τ * t) ^ n / n.factorial)) := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [Finset.mem_range, Nat.lt_succ_iff] at hi
              rw [mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              exact mul_le_mul (hR i (hi.trans hk) _ hτt)
                (ih (k - i) ((Nat.sub_le k i).trans hk) _ hτt) (norm_nonneg _) (hR0 _)
        _ = 2 ^ k * (R (τ * t) * (G (τ * t) ^ n / n.factorial)) := by
              rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
              norm_num
        _ ≤ B (τ * t) := by
              simp only [hB]
              rw [← mul_assoc (2 ^ k : ℝ) (R _)]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (by norm_num) hk) (hR0 _)) hQ
    rw [hsmul, norm_smul, Real.norm_of_nonneg hτ.1]
    refine (mul_le_mul_of_nonneg_left hbound hτ.1).trans (le_of_eq ?_)
    rw [← smul_eq_mul τ, intervalIntegral.smul_integral_comp_mul_left B τ, mul_zero, mul_one]
    have hd : ∀ s, HasDerivAt (fun s => G s ^ (n + 1) / (n + 1).factorial) (B s) s := fun s => by
      refine (((hG' s).pow (n + 1)).div_const _).congr_deriv ?_
      simp only [hB, Nat.factorial_succ, Nat.add_sub_cancel]
      push_cast
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (hBc.intervalIntegrable 0 τ)]
    simp [hG]

variable [CompleteSpace 𝔸]

/-- Where the derivatives of order at most `m` of `β` are at most `R τ`, those of the sum of the
iterated integrals are at most `exp (2 ^ m ∫₀¹ R)`. -/
theorem norm_iteratedFDeriv_solution_le_integral (hβ : ContDiff ℝ ∞ β) {m : ℕ} {R : ℝ → ℝ}
    (hRc : Continuous R) (hR0 : ∀ t, 0 ≤ R t) {x : E}
    (hR : ∀ i ≤ m, ∀ τ ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ i (fun y => β (y, τ)) x‖ ≤ R τ)
    {k : ℕ} (hk : k ≤ m) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖iteratedFDeriv ℝ k (fun y => solution β (y, τ)) x‖ ≤
      Real.exp (2 ^ m * ∫ σ in (0 : ℝ)..1, R σ) := by
  obtain ⟨β', hc, heq, hbd⟩ := exists_bounded_modification hβ x
  choose R' hR' using hbd
  have hb : ∀ (i n : ℕ) (y : E), (i : ℕ∞) ≤ (⊤ : ℕ∞) →
      ‖iteratedFDeriv ℝ i (fun z => term β' n (z, τ)) y‖ ≤ (2 ^ i * |R' i| * τ) ^ n / n.factorial :=
    fun i n y _ => norm_iteratedFDeriv_term_le hc
      (fun l hl σ hσ => (hR' i l hl y σ hσ).trans (le_abs_self _)) n i le_rfl τ hτ
  have hsol : (fun y => solution β (y, τ)) =ᶠ[𝓝 x] fun y => solution β' (y, τ) := by
    filter_upwards [heq] with y hy
    exact tsum_congr fun n => (term_congr hy n τ).symm
  rw [(hsol.iteratedFDeriv ℝ k).eq_of_nhds]
  show ‖iteratedFDeriv ℝ k (fun y => ∑' n, term β' n (y, τ)) x‖ ≤ _
  rw [iteratedFDeriv_tsum_apply (N := (⊤ : ℕ∞)) (f := fun n y => term β' n (y, τ))
    (fun n => (contDiff_term hc n).comp (by fun_prop))
    (fun i _ => Real.summable_pow_div_factorial _) hb le_top x]
  have hR1 : ∀ i ≤ m, ∀ σ ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ i (fun y => β' (y, σ)) x‖ ≤ R σ := fun i hi σ hσ => by
    have h : (fun y => β' (y, σ)) =ᶠ[𝓝 x] fun y => β (y, σ) := by
      filter_upwards [heq] with y hy
      exact hy σ
    rw [(h.iteratedFDeriv ℝ i).eq_of_nhds]
    exact hR i hi σ hσ
  refine tsum_of_norm_bounded ?_ fun n =>
    (norm_iteratedFDeriv_term_le_integral hc hRc hR0 hR1 n k hk τ hτ).trans
      (show (2 ^ m * ∫ σ in (0 : ℝ)..τ, R σ) ^ n / n.factorial ≤
        (2 ^ m * ∫ σ in (0 : ℝ)..1, R σ) ^ n / n.factorial from ?_)
  · rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial _).hasSum
  · have h0 : 0 ≤ ∫ σ in (0 : ℝ)..τ, R σ :=
      intervalIntegral.integral_nonneg hτ.1 fun r _ => hR0 r
    have hle : ∫ σ in (0 : ℝ)..τ, R σ ≤ ∫ σ in (0 : ℝ)..1, R σ :=
      intervalIntegral.integral_mono_interval le_rfl hτ.1 hτ.2 (ae_of_all _ hR0)
        (hRc.intervalIntegrable 0 1)
    gcongr

omit [FiniteDimensional ℝ E] [NormOneClass 𝔸] [CompleteSpace 𝔸] in
/-- The iterated integrals of a multiple. -/
theorem term_const_smul (s : ℝ) (n : ℕ) (x : E) (τ : ℝ) :
    term (fun p => s • β p) n (x, τ) = s ^ n • term β n (x, τ) := by
  induction n generalizing τ with
  | zero => simp [term]
  | succ n ih =>
    simp only [term, ih, smul_mul_smul_comm, ← pow_succ', intervalIntegral.integral_smul]
    rw [smul_comm]

end Algebra

/-! ### Imaginary coefficients -/

/-- A solution of `u' = w u` with imaginary `w` and `u 0 = 1` consists of unit quaternions. -/
theorem norm_eq_one_of_re_eq_zero {u w : ℝ → ℍ[ℝ]} (hd : ∀ t, HasDerivAt u (w t * u t) t)
    (hw : ∀ t, (w t).re = 0) (h0 : u 0 = 1) (t : ℝ) : ‖u t‖ = 1 := by
  have h : ∀ s, HasDerivAt (fun r => ⟪u r, u r⟫) 0 s := fun s => by
    refine ((hd s).inner ℝ (hd s)).congr_deriv ?_
    simp [Quaternion.inner_def, hw s]
    ring
  have hc := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0
  simp only [h0, real_inner_self_eq_norm_sq, norm_one] at hc
  nlinarith [norm_nonneg (u t)]

/-- The conjugate of a unit quaternion is its inverse, on both sides. -/
theorem star_mul_self_of_norm_eq_one {u : ℍ[ℝ]} (h : ‖u‖ = 1) :
    star u * u = 1 ∧ u * star u = 1 := by
  constructor
  · rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, h]; simp
  · rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, h]; simp

/-- The linear map `v ↦ a v b`. -/
def mulLeftRight (a b : ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  (ContinuousLinearMap.mul ℝ ℍ[ℝ] a).comp ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip b)

/-- The linear map `v ↦ a v b` evaluated. -/
theorem mulLeftRight_apply (a b v : ℍ[ℝ]) : mulLeftRight a b v = a * (v * b) := rfl

/-- Multiplication by two unit quaternions does not increase norms. -/
theorem norm_mulLeftRight_le {a b : ℍ[ℝ]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖mulLeftRight a b‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [mulLeftRight_apply, norm_mul, norm_mul, ha, hb]
    simp

/-- Conjugation of quaternions is smooth. -/
theorem contDiff_quaternion_star : ContDiff ℝ ∞ (star : ℍ[ℝ] → ℍ[ℝ]) :=
  (LinearMap.toContinuousLinearMap ({ toFun := star
                                      map_add' := star_add
                                      map_smul' := fun c q => by simp } :
    ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ])).contDiff

variable {β : E × ℝ → ℍ[ℝ]}

/-- **The derivatives in the parameter of the solution, with the value at the parameter
removed.**  Where `u` solves the equation at `x` on the line and the derivatives of `β` of the
orders `1, …, m` at `x` are at most `R τ`, those of order at most `m` of the solution are at most
`exp (2 ^ m ∫₀¹ R)`. -/
theorem norm_iteratedFDeriv_solution_le_frozen (hβ : ContDiff ℝ ∞ β) {m : ℕ} {R : ℝ → ℝ}
    (hRc : Continuous R) (hR0 : ∀ t, 0 ≤ R t) {x : E}
    (hre : ∀ t, (β (x, t)).re = 0)
    (hR : ∀ i, 1 ≤ i → i ≤ m → ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ i (fun y => β (y, τ)) x‖ ≤ R τ)
    {u : ℝ → ℍ[ℝ]} (hu : ContDiff ℝ ∞ u) (hu0 : u 0 = 1)
    (hud : ∀ t, HasDerivAt u (β (x, t) * u t) t) {k : ℕ} (hk : k ≤ m) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖iteratedFDeriv ℝ k (fun y => solution β (y, τ)) x‖ ≤
      Real.exp (2 ^ m * ∫ σ in (0 : ℝ)..1, R σ) := by
  have h1 : ∀ t, ‖u t‖ = 1 := norm_eq_one_of_re_eq_zero hud hre hu0
  set γ : E × ℝ → ℍ[ℝ] := fun p => star (u p.2) * ((β p - β (x, p.2)) * u p.2) with hγ
  have hstar : ContDiff ℝ ∞ fun t => star (u t) := contDiff_quaternion_star.comp hu
  have hγc : ContDiff ℝ ∞ γ :=
    (hstar.comp contDiff_snd).mul ((hβ.sub (hβ.comp (by fun_prop))).mul (hu.comp contDiff_snd))
  have hsol : (fun y => solution β (y, τ)) = fun y => u τ * solution γ (y, τ) := by
    funext y
    refine (eq_solution hβ y (u := fun t => u t * solution γ (y, t)) ?_ (fun t ht => ?_) τ hτ).symm
    · simp [hu0, solution_zero]
    · refine ((hud t).hasDerivWithinAt.mul (hasDerivWithinAt_solution hγc y ht)).congr_deriv ?_
      simp only [hγ, mul_assoc]
      rw [← mul_assoc (u t) (star (u t)), (star_mul_self_of_norm_eq_one (h1 t)).2, one_mul,
        ← add_mul, add_sub_cancel]
  have hγb : ∀ i ≤ m, ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ i (fun y => γ (y, t)) x‖ ≤ R t := by
    intro i hi t ht
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · simp [hγ, hR0 t]
    · have he : (fun y => γ (y, t)) =
          mulLeftRight (star (u t)) (u t) ∘ fun y => β (y, t) - β (x, t) := rfl
      have hd : ContDiff ℝ ∞ fun y : E => β (y, t) := hβ.comp (by fun_prop)
      rw [he]
      refine ((mulLeftRight (star (u t)) (u t)).norm_iteratedFDeriv_comp_left
        ((hd.sub contDiff_const).contDiffAt) (mod_cast le_top)).trans ?_
      refine (mul_le_of_le_one_left (norm_nonneg _)
        (norm_mulLeftRight_le (by rw [norm_star, h1 t]) (h1 t))).trans ?_
      rw [show (fun y => β (y, t) - β (x, t)) = (fun y => β (y, t)) - fun _ => β (x, t) from rfl,
        iteratedFDeriv_sub_apply ((hd.of_le (mod_cast le_top)).contDiffAt)
        contDiffAt_const, iteratedFDeriv_const_of_ne hi1.ne', Pi.zero_apply, sub_zero]
      exact hR i hi1 hi t ht
  rw [hsol]
  refine ((ContinuousLinearMap.mul ℝ ℍ[ℝ] (u τ)).norm_iteratedFDeriv_comp_left
    (contDiff_solution hγc hτ).contDiffAt (mod_cast le_top)).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
    (norm_iteratedFDeriv_solution_le_integral hγc hRc hR0 hγb hk hτ)
  exact (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℍ[ℝ] _).trans (h1 τ).le

/-- **The solution along `β + s δ`.**  Where `U` solves the equation of `β` at every parameter and
consists of unit quaternions, the solution is `U ∑ sⁿ` times the iterated integrals of
`Ū δ U`. -/
theorem solution_add_smul {δ U : E × ℝ → ℍ[ℝ]} (hβ : ContDiff ℝ ∞ β) (hδ : ContDiff ℝ ∞ δ)
    (hU : ContDiff ℝ ∞ U) (hU0 : ∀ x, U (x, 0) = 1)
    (hUd : ∀ x t, HasDerivAt (fun r => U (x, r)) (β (x, t) * U (x, t)) t)
    (hU1 : ∀ p, ‖U p‖ = 1) (s : ℝ) (x : E) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    HasSum (fun n => s ^ n • (U (x, τ) * term (fun p => star (U p) * δ p * U p) n (x, τ)))
      (solution (fun p => β p + s • δ p) (x, τ)) := by
  set γ : E × ℝ → ℍ[ℝ] := fun p => star (U p) * δ p * U p with hγ
  have hγc : ContDiff ℝ ∞ γ :=
    ((contDiff_quaternion_star.comp hU).mul hδ).mul hU
  have hsγ : ContDiff ℝ ∞ fun p => s • γ p := hγc.const_smul s
  have he : solution (fun p => β p + s • δ p) (x, τ) =
      U (x, τ) * solution (fun p => s • γ p) (x, τ) := by
    refine (eq_solution (hβ.add (hδ.const_smul s)) x
      (u := fun t => U (x, t) * solution (fun p => s • γ p) (x, t)) ?_ (fun t ht => ?_) τ hτ).symm
    · simp [hU0, solution_zero]
    · refine ((hUd x t).hasDerivWithinAt.mul (hasDerivWithinAt_solution hsγ x ht)).congr_deriv ?_
      simp only [hγ, smul_mul_assoc, mul_smul_comm, add_mul, mul_assoc]
      rw [← mul_assoc (U (x, t)) (star (U (x, t))), (star_mul_self_of_norm_eq_one (hU1 _)).2,
        one_mul]
  rw [he]
  have h := (summable_term hsγ x hτ).hasSum.mul_left (U (x, τ))
  simp only [term_const_smul, mul_smul_comm] at h
  simp only [solution, term_const_smul]
  exact h

/-- The derivatives at `s = 0` of the solution along `β + s δ`. -/
theorem iteratedDeriv_solution_add_smul {δ U : E × ℝ → ℍ[ℝ]} (hβ : ContDiff ℝ ∞ β)
    (hδ : ContDiff ℝ ∞ δ) (hU : ContDiff ℝ ∞ U) (hU0 : ∀ x, U (x, 0) = 1)
    (hUd : ∀ x t, HasDerivAt (fun r => U (x, r)) (β (x, t) * U (x, t)) t)
    (hU1 : ∀ p, ‖U p‖ = 1) (x : E) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (j : ℕ) :
    iteratedDeriv j (fun s : ℝ => solution (fun p => β p + s • δ p) (x, τ)) 0 =
      (j.factorial : ℝ) • (U (x, τ) * term (fun p => star (U p) * δ p * U p) j (x, τ)) := by
  set c : ℕ → ℍ[ℝ] := fun n => U (x, τ) * term (fun p => star (U p) * δ p * U p) n (x, τ)
  set p : FormalMultilinearSeries ℝ ℝ ℍ[ℝ] := fun n =>
    ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (c n)
  have hp : HasFPowerSeriesAt (fun s : ℝ => solution (fun p => β p + s • δ p) (x, τ)) p 0 := by
    refine hasFPowerSeriesAt_iff.2 (Eventually.of_forall fun s => ?_)
    simpa [p, c, FormalMultilinearSeries.coeff] using
      solution_add_smul hβ hδ hU hU0 hUd hU1 s x hτ
  obtain ⟨r, hr⟩ := hp
  have h := hr.factorial_smul (1 : ℝ) j
  simp only [p, ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const_one, one_smul] at h
  rw [iteratedDeriv_eq_iteratedFDeriv, ← h, Nat.cast_smul_eq_nsmul]

end LinearTransport
