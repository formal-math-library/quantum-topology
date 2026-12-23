/-
The holonomy of a connection on a line of connections as a power series, and the derivatives of
the cylinder functions of the real part of one holonomy.
-/
import Canon.InstantonFloer.Perturbation
import Canon.Lemmas.InstantonFloer.Holonomy
import Canon.Lemmas.InstantonFloer.UnitQuaternion
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The holonomy along a line of connections

For a continuous family `γ` of paths of quaternions the series `∑ Pₙ` of iterated integrals,
`P₀ = 1` and `Pₙ₊₁(τ) = -∫₀^τ γ Pₙ`, solves `u' = -γ u`, `u(0) = 1`, and `|Pₙ(τ)| ≤ (M|τ|)ⁿ/n!`
when `|γ| ≤ M`.  For connections `A` and directions `b` with imaginary values along a family of
curves this writes the holonomy of `A + s b` as the product of that of `A` with a power series in
`s` whose coefficients are bounded by the data of `b` alone, the parallel transport of `A` being
by unit quaternions.  So the cylinder function of the real part of one holonomy is smooth along
lines, and its derivative of order `n` is bounded by `(2π M)ⁿ` uniformly in the connection, when
`b` is bounded by `M` on the velocities of the curves.
-/

open scoped Quaternion ContDiff RealInnerProductSpace Topology
open MeasureTheory Metric Filter

noncomputable section

namespace SingularInstanton

variable {Y : Type*} [TopologicalSpace Y]

/-! ### Iterated integrals -/

/-- The iterated integrals of a family of paths of quaternions: `P₀ = 1` and
`Pₙ₊₁(τ) = -∫₀^τ γ Pₙ`, the terms of the series that solves `u' = -γ u` from `1`. -/
def iteratedTransport (γ : ℝ → Y → ℍ[ℝ]) : ℕ → ℝ → Y → ℍ[ℝ]
  | 0, _, _ => 1
  | n + 1, τ, y => -∫ σ in (0 : ℝ)..τ, γ σ y * iteratedTransport γ n σ y

variable {γ : ℝ → Y → ℍ[ℝ]}

/-- The iterated integrals of a continuous family are continuous in the time and the
parameter. -/
theorem continuous_iteratedTransport (hγ : Continuous γ.uncurry) (n : ℕ) :
    Continuous fun p : ℝ × Y => iteratedTransport γ n p.1 p.2 := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℝ × Y) σ => γ σ p.2 * iteratedTransport γ n σ p.2) ?_ continuous_fst).neg
    exact (hγ.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).mul
      (ih.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))

/-- The derivative in the time of the iterated integral of order `n + 1` is `-γ Pₙ`. -/
theorem hasDerivAt_iteratedTransport_succ (hγ : Continuous γ.uncurry) (n : ℕ) (τ : ℝ) (y : Y) :
    HasDerivAt (fun t => iteratedTransport γ (n + 1) t y)
      (-(γ τ y * iteratedTransport γ n τ y)) τ := by
  have hc : Continuous fun σ => γ σ y * iteratedTransport γ n σ y :=
    (hγ.comp (continuous_id.prodMk continuous_const)).mul
      ((continuous_iteratedTransport hγ n).comp (continuous_id.prodMk continuous_const))
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).neg

/-- The iterated integral of order `n` is bounded by `(M |τ|)ⁿ / n!`. -/
theorem norm_iteratedTransport_le {M : ℝ} {y : Y}
    (hM : ∀ σ, ‖γ σ y‖ ≤ M) (n : ℕ) (τ : ℝ) :
    ‖iteratedTransport γ n τ y‖ ≤ (M * |τ|) ^ n / n.factorial := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  induction n generalizing τ with
  | zero => simp [iteratedTransport]
  | succ n ih =>
    show ‖-∫ σ in (0 : ℝ)..τ, γ σ y * iteratedTransport γ n σ y‖ ≤ _
    rw [norm_neg]
    have hg : ∀ σ, ‖γ σ y * iteratedTransport γ n σ y‖ ≤ M * ((M * |σ|) ^ n / n.factorial) :=
      fun σ => by
        rw [norm_mul]
        exact mul_le_mul (hM σ) (ih σ) (norm_nonneg _) hM0
    refine (intervalIntegral.norm_integral_le_abs_of_norm_le
      (Filter.Eventually.of_forall fun σ => hg σ)
      ((by fun_prop : Continuous fun σ : ℝ => M * ((M * |σ|) ^ n / n.factorial)).intervalIntegrable
        0 τ)).trans (le_of_eq ?_)
    obtain ⟨ε, hε, hετ⟩ : ∃ ε : ℝ, |ε| = 1 ∧ ∀ σ ∈ Set.uIcc 0 τ, |σ| = ε * σ := by
      rcases le_total 0 τ with h | h
      · refine ⟨1, abs_one, fun σ hσ => ?_⟩
        rw [Set.uIcc_of_le h] at hσ
        rw [abs_of_nonneg hσ.1, one_mul]
      · refine ⟨-1, by rw [abs_neg, abs_one], fun σ hσ => ?_⟩
        rw [Set.uIcc_of_ge h] at hσ
        rw [abs_of_nonpos hσ.2, neg_one_mul]
    have e : (∫ σ in (0 : ℝ)..τ, M * ((M * |σ|) ^ n / n.factorial)) =
        ∫ σ in (0 : ℝ)..τ, M * (M * ε) ^ n / n.factorial * σ ^ n :=
      intervalIntegral.integral_congr fun σ hσ => by
        show M * ((M * |σ|) ^ n / n.factorial) = _
        rw [hετ σ hσ, ← mul_assoc M ε σ, mul_pow]
        ring
    rw [e, intervalIntegral.integral_const_mul, integral_pow]
    rw [zero_pow (Nat.succ_ne_zero n), sub_zero, abs_mul, abs_div, abs_mul, abs_pow, abs_mul,
      abs_of_nonneg hM0, hε, mul_one, Nat.abs_cast, abs_div, abs_pow, Nat.factorial_succ]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    push_cast
    field_simp
    ring

/-- The sum `∑ sⁿ Pₙ` of the iterated integrals. -/
def seriesTransport (γ : ℝ → Y → ℍ[ℝ]) (s τ : ℝ) (y : Y) : ℍ[ℝ] :=
  ∑' n : ℕ, s ^ n • iteratedTransport γ n τ y

/-- The series of iterated integrals converges absolutely, dominated by that of the exponential. -/
theorem norm_smul_iteratedTransport_le {M : ℝ} {y : Y} (hM : ∀ σ, ‖γ σ y‖ ≤ M) (s τ : ℝ)
    (n : ℕ) :
    ‖s ^ n • iteratedTransport γ n τ y‖ ≤ (|s| * (M * |τ|)) ^ n / n.factorial := by
  rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_pow, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (norm_iteratedTransport_le hM n τ) (by positivity)

/-- The series starts at `1`. -/
theorem seriesTransport_zero (s : ℝ) (y : Y) : seriesTransport γ s 0 y = 1 := by
  rw [seriesTransport, tsum_eq_single 0]
  · simp [iteratedTransport]
  · rintro (_ | n) hn
    · exact absurd rfl hn
    · simp [iteratedTransport]

/-- The series `∑ sⁿ Pₙ` solves `u' = -(s γ) u`. -/
theorem hasDerivAt_seriesTransport (hγ : Continuous γ.uncurry) {M : ℝ} {y : Y}
    (hM : ∀ σ, ‖γ σ y‖ ≤ M) (s τ : ℝ) :
    HasDerivAt (fun t => seriesTransport γ s t y) (-(s • γ τ y) * seriesTransport γ s τ y) τ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set R := |τ| + 1 with hR
  let g' : ℕ → ℝ → ℍ[ℝ] := fun n t =>
    match n with
    | 0 => 0
    | n + 1 => s ^ (n + 1) • -(γ t y * iteratedTransport γ n t y)
  let u : ℕ → ℝ := fun n =>
    match n with
    | 0 => 0
    | n + 1 => |s| * M * ((|s| * (M * R)) ^ n / n.factorial)
  have hu : Summable u :=
    (summable_nat_add_iff 1).1 ((Real.summable_pow_div_factorial (|s| * (M * R))).mul_left (|s| * M))
  have hd : ∀ n t, t ∈ ball (0 : ℝ) R →
      HasDerivAt (fun t => s ^ n • iteratedTransport γ n t y) (g' n t) t := by
    rintro (_ | n) t -
    · exact hasDerivAt_const t ((s ^ 0) • (1 : ℍ[ℝ]))
    · exact (hasDerivAt_iteratedTransport_succ hγ n t y).const_smul (s ^ (n + 1))
  have hb : ∀ n t, t ∈ ball (0 : ℝ) R → ‖g' n t‖ ≤ u n := by
    rintro (_ | n) t ht
    · simp [g', u]
    · have ht' : |t| ≤ R := by
        rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
        exact ht.le
      show ‖s ^ (n + 1) • -(γ t y * iteratedTransport γ n t y)‖ ≤ _
      rw [norm_smul, norm_neg, norm_mul, Real.norm_eq_abs, abs_pow]
      calc |s| ^ (n + 1) * (‖γ t y‖ * ‖iteratedTransport γ n t y‖) ≤
            |s| ^ (n + 1) * (M * ((M * R) ^ n / n.factorial)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul (hM t) ?_ (norm_nonneg _) hM0)
                (by positivity)
              refine (norm_iteratedTransport_le hM n t).trans ?_
              gcongr
        _ = |s| * M * ((|s| * (M * R)) ^ n / n.factorial) := by
              rw [mul_pow |s| (M * R)]
              ring
  have h0 : τ ∈ ball (0 : ℝ) R := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    linarith
  have hs0 : Summable fun n : ℕ => s ^ n • iteratedTransport γ n τ y :=
    Summable.of_norm_bounded (Real.summable_pow_div_factorial _)
      fun n => norm_smul_iteratedTransport_le hM s τ n
  have h := hasDerivAt_tsum_of_isPreconnected hu isOpen_ball (convex_ball _ _).isPreconnected hd hb
    h0 hs0 h0
  have e : ∑' n, g' n τ = -(s • γ τ y) * seriesTransport γ s τ y := by
    rw [(Summable.of_norm_bounded hu fun n => hb n τ h0).tsum_eq_zero_add, seriesTransport,
      ← hs0.tsum_mul_left]
    show (0 : ℍ[ℝ]) + ∑' n : ℕ, s ^ (n + 1) • -(γ τ y * iteratedTransport γ n τ y) = _
    rw [zero_add]
    refine tsum_congr fun n => ?_
    rw [neg_mul, smul_mul_smul_comm, smul_neg, pow_succ']
  rw [e] at h
  exact h

/-- For imaginary `γ` the series at `s = 1` has unit norm at every time. -/
theorem norm_seriesTransport_one (hγ : Continuous γ.uncurry) {M : ℝ} {y : Y}
    (hM : ∀ σ, ‖γ σ y‖ ≤ M) (hre : ∀ σ, (γ σ y).re = 0) (τ : ℝ) :
    ‖seriesTransport γ 1 τ y‖ = 1 := by
  have hd : ∀ t, HasDerivAt (fun t => ‖seriesTransport γ 1 t y‖ ^ 2) 0 t := by
    intro t
    have h1 := (hasDerivAt_seriesTransport hγ hM 1 t).norm_sq
    have h2 : inner ℝ (seriesTransport γ 1 t y)
        (-((1 : ℝ) • γ t y) * seriesTransport γ 1 t y) = 0 := by
      rw [one_smul, Quaternion.inner_def, star_mul, ← mul_assoc, Quaternion.self_mul_star,
        Quaternion.coe_mul_eq_smul, Quaternion.re_smul, Quaternion.re_star, Quaternion.re_neg,
        hre t, neg_zero, smul_zero]
    rwa [h2, mul_zero] at h1
  have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) τ 0
  rw [seriesTransport_zero, norm_one, one_pow] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h, one_pow])

/-- The series at `s = 1` is continuous in the time and the parameter, when `γ` is bounded. -/
theorem continuous_seriesTransport_one (hγ : Continuous γ.uncurry) {M : ℝ}
    (hM : ∀ σ y, ‖γ σ y‖ ≤ M) :
    Continuous fun p : ℝ × Y => seriesTransport γ 1 p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  have hs : {q : ℝ × Y | |q.1| ≤ |p.1| + 1} ∈ 𝓝 p := by
    filter_upwards [(continuous_fst.abs.tendsto p).eventually
      (Iic_mem_nhds (lt_add_one |p.1|))] with q hq using hq
  refine ContinuousOn.continuousAt ?_ hs
  refine continuousOn_tsum
    (fun n => ((continuous_iteratedTransport hγ n).const_smul ((1 : ℝ) ^ n)).continuousOn)
    (Real.summable_pow_div_factorial (|(1 : ℝ)| * (M * (|p.1| + 1)))) fun n q hq => ?_
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 q.2)
  refine (norm_smul_iteratedTransport_le (fun σ => hM σ q.2) 1 q.1 n).trans ?_
  gcongr
  exact hq

/-- For continuous bounded imaginary `α` and continuous bounded `β` the product of the series of
`α` and of that of `u* β u`, `u` the series of `α`, is a power series in `s` whose coefficient of
order `n` is bounded by `(M |τ|)ⁿ / n!`, and it solves `u' = -(α + s β) u`. -/
theorem exists_product_series {α β : ℝ → Y → ℍ[ℝ]} (hα : Continuous α.uncurry)
    (hβ : Continuous β.uncurry) {L M : ℝ} (hL : ∀ τ y, ‖α τ y‖ ≤ L) (hM : ∀ τ y, ‖β τ y‖ ≤ M)
    (hre : ∀ τ y, (α τ y).re = 0) :
    ∃ P : ℕ → ℝ → Y → ℍ[ℝ], (∀ n τ, Continuous (P n τ)) ∧
      (∀ n τ y, ‖P n τ y‖ ≤ (M * |τ|) ^ n / n.factorial) ∧
      ∀ (s : ℝ) (y : Y), ∃ u : ℝ → ℍ[ℝ], u 0 = 1 ∧
        (∀ τ, HasDerivAt u (-(α τ y + s • β τ y) * u τ) τ) ∧
        ∀ τ, HasSum (fun n => s ^ n • P n τ y) (u τ) := by
  have hu1 : ∀ τ y, ‖seriesTransport α 1 τ y‖ = 1 := fun τ y =>
    norm_seriesTransport_one hα (fun σ => hL σ y) (fun σ => hre σ y) τ
  have hu := continuous_seriesTransport_one hα hL
  let γ : ℝ → Y → ℍ[ℝ] := fun τ y =>
    star (seriesTransport α 1 τ y) * β τ y * seriesTransport α 1 τ y
  have hγ : Continuous γ.uncurry := (hu.star.mul hβ).mul hu
  have hγM : ∀ τ y, ‖γ τ y‖ ≤ M := fun τ y => by
    show ‖_ * _ * _‖ ≤ M
    rw [norm_mul, norm_mul, norm_star, hu1 τ y, one_mul, mul_one]
    exact hM τ y
  refine ⟨fun n τ y => seriesTransport α 1 τ y * iteratedTransport γ n τ y, fun n τ => ?_,
    fun n τ y => ?_, fun s y => ?_⟩
  · exact (hu.comp (continuous_const.prodMk continuous_id)).mul
      ((continuous_iteratedTransport hγ n).comp (continuous_const.prodMk continuous_id))
  · rw [norm_mul, hu1, one_mul]
    exact norm_iteratedTransport_le (fun σ => hγM σ y) n τ
  · refine ⟨fun τ => seriesTransport α 1 τ y * seriesTransport γ s τ y,
      by simp [seriesTransport_zero], fun τ => ?_, fun τ => ?_⟩
    · have hd := (hasDerivAt_seriesTransport hα (fun σ => hL σ y) 1 τ).mul
        (hasDerivAt_seriesTransport hγ (fun σ => hγM σ y) s τ)
      have hun : seriesTransport α 1 τ y * star (seriesTransport α 1 τ y) = 1 := by
        rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu1 τ y]
        simp
      have e : -((1 : ℝ) • α τ y) * seriesTransport α 1 τ y * seriesTransport γ s τ y +
          seriesTransport α 1 τ y * (-(s • γ τ y) * seriesTransport γ s τ y) =
          -(α τ y + s • β τ y) * (seriesTransport α 1 τ y * seriesTransport γ s τ y) := by
        simp only [γ, one_smul, neg_mul, mul_neg, neg_add_rev, add_mul, smul_mul_assoc,
          mul_smul_comm, ← mul_assoc, hun, one_mul]
        abel
      rw [← e]
      exact hd
    · have hs0 : Summable fun n : ℕ => s ^ n • iteratedTransport γ n τ y :=
        Summable.of_norm_bounded (Real.summable_pow_div_factorial _)
          fun n => norm_smul_iteratedTransport_le (fun σ => hγM σ y) s τ n
      simpa [mul_smul_comm, seriesTransport] using
        hs0.hasSum.mul_left (seriesTransport α 1 τ y)

/-! ### Holonomy along a line of connections -/

/-- For imaginary continuous bounded values `α` of `A` and `β` of `b` on the velocities of a
family of curves, the holonomy of `A + s b` around each curve is that of `A` times the series of
iterated integrals of `u* β u`, where `u` is the parallel transport of `A`; the coefficient of
`sⁿ` is continuous and bounded by `(2π M)ⁿ / n!` when `|β| ≤ M`. -/
theorem exists_holonomy_series {A b : Form} {c : ℝ → Y → ℍ[ℝ]}
    (hα : Continuous fun p : ℝ × Y => alongCurve A (fun τ => c τ p.2) p.1)
    (hβ : Continuous fun p : ℝ × Y => alongCurve b (fun τ => c τ p.2) p.1) {L M : ℝ}
    (hL : ∀ τ y, ‖alongCurve A (fun τ => c τ y) τ‖ ≤ L)
    (hM : ∀ τ y, ‖alongCurve b (fun τ => c τ y) τ‖ ≤ M)
    (hre : ∀ τ y, (alongCurve A (fun τ => c τ y) τ).re = 0) :
    ∃ P : ℕ → Y → ℍ[ℝ], (∀ n, Continuous (P n)) ∧
      (∀ n y, ‖P n y‖ ≤ (2 * Real.pi * M) ^ n / n.factorial) ∧
      ∀ (s : ℝ) (y : Y), HasSum (fun n => s ^ n • P n y)
        (holonomyAround (A + s • b) fun τ => c τ y) := by
  obtain ⟨P, hPc, hPb, hPs⟩ :=
    exists_product_series (α := fun τ y => alongCurve A (fun τ => c τ y) τ)
      (β := fun τ y => alongCurve b (fun τ => c τ y) τ) hα hβ hL hM hre
  refine ⟨fun n => P n (2 * Real.pi), fun n => hPc n _, fun n y => ?_, fun s y => ?_⟩
  · refine (hPb n _ y).trans (le_of_eq ?_)
    rw [abs_of_pos (by positivity), mul_comm M]
  · obtain ⟨u, hu0, hud, hsum⟩ := hPs s y
    have hline : ∀ τ, alongCurve (A + s • b) (fun τ => c τ y) τ =
        alongCurve A (fun τ => c τ y) τ + s • alongCurve b (fun τ => c τ y) τ := fun τ => by
      simp only [alongCurve, Pi.add_apply, Pi.smul_apply, smul_add, smul_comm s]
      abel
    have hbound : ∀ τ ∈ Set.Ico 0 (2 * Real.pi),
        ‖alongCurve (A + s • b) (fun τ => c τ y) τ‖ ≤ L + |s| * M := fun τ _ => by
      rw [hline]
      refine (norm_add_le _ _).trans (add_le_add (hL τ y) ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM τ y) (abs_nonneg s)
    rw [holonomyAround_eq_of_solution hbound hu0 fun τ => by rw [hline]; exact hud τ]
    exact hsum _

/-! ### Cylinder functions of the real part of one holonomy -/

/-- The cylinder function of the real part of one holonomy, over a set `V` of the sphere, is
smooth along the line `B + s b` of connections with imaginary values that are continuous on `V`,
and its derivative of order `n` at `s = 0` is bounded by `(2π M)ⁿ` when `b` is bounded by `M` on
the velocities of the curves: the bound does not involve `B`. -/
theorem contDiff_and_abs_iteratedDeriv_le {V : Set ℍ[ℝ]}
    {q : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]} {μ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcyl : IsCylinder V q (fun w => (w 0).re) μ) {B b : Form}
    (hB : ∀ a, ContinuousOn (B a) V) (hBre : ∀ a, ∀ x ∈ V, (B a x).re = 0)
    (hb : ∀ a, ContinuousOn (b a) V) (hbre : ∀ a, ∀ x ∈ V, (b a x).re = 0) {M : ℝ}
    (hM : ∀ τ y, ‖y‖ ≤ 1 → ‖alongCurve b (fun τ => q 0 τ y) τ‖ ≤ M) :
    ContDiff ℝ ∞ (fun s : ℝ => cylinderFunctional q (fun w => (w 0).re) μ (B + s • b)) ∧
      ∀ n, |iteratedDeriv n
        (fun s : ℝ => cylinderFunctional q (fun w => (w 0).re) μ (B + s • b)) 0| ≤
          (2 * Real.pi * M) ^ n := by
  obtain ⟨hq, hper, hqV, -, -, -, hμd, hμ0, ⟨r, hr, hμr⟩, hμ1⟩ := hcyl
  let π₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y => (max 1 ‖y‖)⁻¹ • y
  have hmax : Continuous fun y : EuclideanSpace ℝ (Fin 2) => max (1 : ℝ) ‖y‖ := by fun_prop
  have hπc : Continuous π₁ :=
    (hmax.inv₀ fun y => (lt_of_lt_of_le one_pos (le_max_left 1 ‖y‖)).ne').smul continuous_id
  have hπ1 : ∀ y, ‖π₁ y‖ ≤ 1 := fun y => by
    show ‖(max 1 ‖y‖)⁻¹ • y‖ ≤ 1
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (by positivity),
      inv_mul_le_one₀ (by positivity)]
    exact le_max_right _ _
  have hπid : ∀ y, ‖y‖ ≤ 1 → π₁ y = y := fun y hy => by
    show (max 1 ‖y‖)⁻¹ • y = y
    rw [max_eq_left hy, inv_one, one_smul]
  let c : ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ] := fun τ y => q 0 τ (π₁ y)
  have hcV : ∀ τ y, c τ y ∈ V := fun τ y => (hqV 0 τ _ (hπ1 y)).1
  have hcc : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) => c p.1 p.2 :=
    (hq 0).continuous.comp (continuous_fst.prodMk (hπc.comp continuous_snd))
  have hcd : ∀ p : ℝ × EuclideanSpace ℝ (Fin 2), deriv (fun τ => c τ p.2) p.1 =
      fderiv ℝ (fun r : ℝ × EuclideanSpace ℝ (Fin 2) => q 0 r.1 r.2) (p.1, π₁ p.2) (1, 0) :=
    fun p => by
      have h1 : HasDerivAt (fun τ : ℝ => (τ, π₁ p.2))
          ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 _)
      exact (((hq 0).differentiable (by simp) (p.1, π₁ p.2)).hasFDerivAt.comp_hasDerivAt p.1
        h1).deriv
  have hvel : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) => deriv (fun τ => c τ p.2) p.1 := by
    simp only [hcd]
    exact (((hq 0).continuous_fderiv (by simp)).comp
      (continuous_fst.prodMk (hπc.comp continuous_snd))).clm_apply continuous_const
  have halong : ∀ F : Form, (∀ a, ContinuousOn (F a) V) →
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
        alongCurve F (fun τ => c τ p.2) p.1 := by
    intro F hF
    have hFc : ∀ a, Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) => F a (c p.1 p.2) :=
      fun a => (hF a).comp_continuous hcc fun p => hcV p.1 p.2
    have hw : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
        star (c p.1 p.2) * deriv (fun τ => c τ p.2) p.1 := hcc.star.mul hvel
    exact (((Quaternion.continuous_imI.comp hw).smul (hFc 0)).add
      ((Quaternion.continuous_imJ.comp hw).smul (hFc 1))).add
      ((Quaternion.continuous_imK.comp hw).smul (hFc 2))
  have hbdd : ∀ F : Form, (∀ a, ContinuousOn (F a) V) →
      ∃ L, ∀ τ y, ‖alongCurve F (fun τ => c τ y) τ‖ ≤ L := by
    intro F hF
    obtain ⟨L, hL⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).bddAbove_image
      (halong F hF).norm.continuousOn
    refine ⟨L, fun τ y => ?_⟩
    have hp : Function.Periodic (fun τ => q 0 τ (π₁ y)) (2 * Real.pi) := hper 0 _
    have hpd : Function.Periodic (fun t => alongCurve F (fun τ => c τ y) t) (2 * Real.pi) := by
      intro t
      have hdd : deriv (fun τ => c τ y) (t + 2 * Real.pi) = deriv (fun τ => c τ y) t := by
        have e : (fun τ => c τ y) = fun τ => (fun τ => c τ y) (τ + 2 * Real.pi) :=
          funext fun τ => (hp τ).symm
        conv_rhs => rw [e]
        exact (deriv_comp_add_const (fun τ => c τ y) (2 * Real.pi) t).symm
      show alongCurve F _ _ = alongCurve F _ _
      simp only [alongCurve, hdd]
      rw [show c (t + 2 * Real.pi) y = c t y from hp t]
    obtain ⟨t, ht, e⟩ := hpd.exists_mem_Ico₀ (by positivity) τ
    rw [e]
    refine hL ⟨(t, π₁ y), ⟨Set.Ico_subset_Icc_self ht, mem_closedBall_zero_iff.2 (hπ1 y)⟩, ?_⟩
    show ‖alongCurve F (fun τ => q 0 τ (π₁ (π₁ y))) t‖ = _
    rw [hπid _ (hπ1 y)]
  have hreal : ∀ F : Form, (∀ a, ∀ x ∈ V, (F a x).re = 0) → ∀ τ y,
      (alongCurve F (fun τ => c τ y) τ).re = 0 := fun F hF τ y => by
    simp only [alongCurve, Quaternion.re_add, Quaternion.re_smul, hF _ _ (hcV τ y), smul_zero,
      add_zero]
  have hMc : ∀ τ y, ‖alongCurve b (fun τ => c τ y) τ‖ ≤ M := fun τ y => hM τ _ (hπ1 y)
  have hμc : HasCompactSupport μ := HasCompactSupport.intro (isCompact_closedBall 0 1)
    fun y hy => hμr y (by rw [mem_closedBall_zero_iff, not_le] at hy; linarith)
  have hμi : Integrable μ := hμd.continuous.integrable_of_hasCompactSupport hμc
  have hcyl' : ∀ F : Form, cylinderFunctional q (fun w => (w 0).re) μ F =
      ∫ y, (holonomyAround F fun τ => c τ y).re * μ y := fun F => by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : ‖y‖ ≤ 1
    · show (holonomyAround F fun τ => q 0 τ y).re * μ y = _
      simp only [c, hπid y hy]
    · show _ * μ y = _ * μ y
      rw [hμr y (by linarith), mul_zero, mul_zero]
  -- a power series around every point of the line
  have hser : ∀ s₀ : ℝ, ∃ a : ℕ → ℝ, (∀ n, |a n| ≤ (2 * Real.pi * M) ^ n / n.factorial) ∧
      ∀ t : ℝ, HasSum (fun n => t ^ n * a n)
        (cylinderFunctional q (fun w => (w 0).re) μ (B + (s₀ + t) • b)) := by
    intro s₀
    have hA : ∀ a, ContinuousOn ((B + s₀ • b) a) V := fun a => (hB a).add ((hb a).const_smul s₀)
    have hAre : ∀ a, ∀ x ∈ V, ((B + s₀ • b) a x).re = 0 := fun a x hx => by
      simp [hBre a x hx, hbre a x hx]
    obtain ⟨L, hL⟩ := hbdd _ hA
    obtain ⟨P, hPc, hPb, hPs⟩ :=
      exists_holonomy_series (halong _ hA) (halong b hb) hL hMc (hreal _ hAre)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hMc 0 0)
    have hPre : ∀ n y, |(P n y).re| ≤ (2 * Real.pi * M) ^ n / n.factorial := fun n y => by
      refine le_trans ?_ (hPb n y)
      refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [sq ‖P n y‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      nlinarith [sq_nonneg (P n y).imI, sq_nonneg (P n y).imJ, sq_nonneg (P n y).imK]
    refine ⟨fun n => ∫ y, (P n y).re * μ y, fun n => ?_, fun t => ?_⟩
    · calc |∫ y, (P n y).re * μ y| ≤
            ∫ y, (2 * Real.pi * M) ^ n / n.factorial * μ y := by
            rw [← Real.norm_eq_abs]
            refine norm_integral_le_of_norm_le (hμi.const_mul _)
              (Filter.Eventually.of_forall fun y => ?_)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hμ0 y)]
            exact mul_le_mul_of_nonneg_right (hPre n y) (hμ0 y)
        _ = (2 * Real.pi * M) ^ n / n.factorial := by rw [integral_const_mul, hμ1, mul_one]
    · rw [hcyl']
      have hline : B + (s₀ + t) • b = B + s₀ • b + t • b := by rw [add_smul, add_assoc]
      rw [hline]
      let f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun n y => t ^ n * ((P n y).re * μ y)
      have hfm : ∀ n, AEStronglyMeasurable (f n) volume := fun n =>
        (continuous_const.mul ((Quaternion.continuous_re.comp (hPc n)).mul
          hμd.continuous)).aestronglyMeasurable
      let w : ℕ → ℝ := fun n => (|t| * (2 * Real.pi * M)) ^ n / n.factorial
      have hw : Summable w := Real.summable_pow_div_factorial _
      have hfb : ∀ n, ∀ y, ‖f n y‖ ≤ w n * μ y := fun n y => by
        show ‖t ^ n * ((P n y).re * μ y)‖ ≤ _
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (hμ0 y), ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (hμ0 y)
        show |t| ^ n * |(P n y).re| ≤ (|t| * (2 * Real.pi * M)) ^ n / n.factorial
        rw [mul_pow, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hPre n y) (by positivity)
      have hsum := hasSum_integral_of_dominated_convergence (F := f)
        (f := fun y => (holonomyAround (B + s₀ • b + t • b) fun τ => c τ y).re * μ y)
        (fun n y => w n * μ y) hfm (fun n => Filter.Eventually.of_forall (hfb n))
        (Filter.Eventually.of_forall fun y => hw.mul_right (μ y))
        (by simpa [tsum_mul_right] using hμi.const_mul (∑' n, w n))
        (Filter.Eventually.of_forall fun y => by
          have h1 := ((hPs t y).mapL (innerSL ℝ (1 : ℍ[ℝ]))).mul_right (μ y)
          simpa [f, innerSL_apply_apply, Quaternion.inner_def, mul_assoc] using h1)
      simpa only [f, integral_const_mul] using hsum
  have hps : ∀ s₀, ∃ a : ℕ → ℝ, (∀ n, |a n| ≤ (2 * Real.pi * M) ^ n / n.factorial) ∧
      HasFPowerSeriesAt (fun s : ℝ => cylinderFunctional q (fun w => (w 0).re) μ (B + s • b))
        (FormalMultilinearSeries.ofScalars ℝ a) s₀ := fun s₀ => by
    obtain ⟨a, ha, hs⟩ := hser s₀
    refine ⟨a, ha, hasFPowerSeriesAt_iff.2 (Filter.Eventually.of_forall fun t => ?_)⟩
    simpa [smul_eq_mul, FormalMultilinearSeries.coeff_ofScalars] using hs t
  refine ⟨AnalyticOnNhd.contDiff fun s₀ _ => ?_, fun n => ?_⟩
  · obtain ⟨a, -, h⟩ := hps s₀
    exact h.analyticAt
  · obtain ⟨a, ha, h⟩ := hps 0
    have e := congrArg (fun p => FormalMultilinearSeries.coeff p n)
      (h.eq_formalMultilinearSeries h.analyticAt.hasFPowerSeriesAt)
    simp only [FormalMultilinearSeries.coeff_ofScalars] at e
    have hn : (0 : ℝ) < n.factorial := by positivity
    rw [eq_div_iff hn.ne'] at e
    rw [← e, abs_mul, Nat.abs_cast]
    exact (le_div_iff₀ hn).1 (ha n)

end SingularInstanton
