/-
The bidifferential in a coordinate less its double pole, as a double series.
-/
import Canon.Lemmas.Homfly.FangZong.Coefficients
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# The annulus potential and the form `C`

In a coordinate `S` at the origin the bidifferential less its double pole is the sum of a power
series in two variables.  Its derivative along the common scaling of the variables multiplies the
coefficients by the degree, and the double pole drops out.

## Main definitions

* `FurtherTheory.TorusKnotBrane.scalingForm`: the derivative of the bidifferential along scalings.

## Main results

* `FurtherTheory.TorusKnotBrane.exists_hasSum_sub_sq`: the double series.
* `FurtherTheory.TorusKnotBrane.eventually_deriv_annulusPotential`: the annulus potential solves
  the equation of the scaling form.
* `FurtherTheory.TorusKnotBrane.hasDivisiblePart_scalingForm`: the coefficients of the integral of
  the scaling form.
-/

noncomputable section

open Filter GromovWitten.TorusKnotBrane Homfly.TorusKnot Metric TopologicalRecursion
open scoped Topology

namespace FurtherTheory.TorusKnotBrane

variable {S : ℂ → ℂ}

/-- A disc on which a coordinate and its local inverse are inverse to each other. -/
theorem exists_ball_localInverse (hS : AnalyticAt ℂ S 0) (h0 : S 0 = 0) (h1 : deriv S 0 ≠ 0) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 ∧ (∀ᶠ z in 𝓝 0, φ (S z) = z) ∧
      ∃ r > 0, DifferentiableOn ℂ S (ball 0 r) ∧ Set.InjOn S (ball 0 r) ∧
        ∀ z ∈ ball (0 : ℂ) r, deriv S z ≠ 0 := by
  obtain ⟨φ, hφ, -, -, hl, -⟩ := exists_localInverse hS h1
  rw [h0] at hφ
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 (hS.eventually_analyticAt.and
    ((hS.deriv.continuousAt.eventually_ne h1).and hl))
  exact ⟨φ, hφ, hl, r, hr, fun z hz => (hb hz).1.differentiableAt.differentiableWithinAt,
    fun z hz w hw e => by rw [← (hb hz).2.2, e, (hb hw).2.2], fun z hz => (hb hz).2.1⟩

/-- **The double series** of the bidifferential less its double pole. -/
theorem exists_hasSum_sub_sq (hS : AnalyticAt ℂ S 0) (h0 : S 0 = 0) (h1 : deriv S 0 ≠ 0) :
    ∃ b : (Fin 2 → ℕ) → ℂ, ∀ᶠ ξ in 𝓝 (0 : Fin 2 → ℂ), ξ 0 ≠ ξ 1 →
      HasSum (fun e => b e * ∏ i, ξ i ^ e i)
        (deriv S (ξ 0) * deriv S (ξ 1) / (S (ξ 0) - S (ξ 1)) ^ 2 - 1 / (ξ 0 - ξ 1) ^ 2) := by
  obtain ⟨ρ, hρ, hκS, r₀, hr₀, hSd, hinj, hb⟩ := exists_ball_localInverse hS h0 h1
  have hm0 : (0 : ℂ) ∈ ball (0 : ℂ) r₀ := mem_ball_self hr₀
  have hne : ∀ z ∈ ball (0 : ℂ) r₀, z ≠ 0 → S z ≠ 0 := fun z hz hz0 e =>
    hz0 (hinj hz hm0 (by rw [e, h0]))
  have hS'd : DifferentiableOn ℂ (deriv S) (ball 0 r₀) :=
    (hSd.analyticOnNhd isOpen_ball).deriv.differentiableOn
  -- the coefficients in the second variable
  set g : ℕ → ℂ → ℂ := fun j s =>
    deriv S s * deriv (coordTest ρ (j + 1)) (S s) - (j + 1 : ℕ) / s ^ (j + 2) with hg
  have hgd : ∀ j, DifferentiableOn ℂ (g j) (ball 0 r₀ \ {0}) := fun j z hz => by
    have ha : AnalyticAt ℂ (deriv (coordTest ρ (j + 1))) (S z) :=
      (analyticAt_coordTest hρ _ (hne z hz.1 hz.2)).deriv
    exact (((hS'd.differentiableAt (isOpen_ball.mem_nhds hz.1)).mul
      (ha.differentiableAt.comp z (hSd.differentiableAt (isOpen_ball.mem_nhds hz.1)))).sub
      ((differentiableAt_const _).fun_div (differentiableAt_fun_id.fun_pow _)
        (pow_ne_zero _ (by simpa using hz.2)))).differentiableWithinAt
  set F : ℂ → ℂ → ℂ := fun s y =>
    deriv S s * deriv S y / (S s - S y) ^ 2 - 1 / (s - y) ^ 2 with hF
  have hres : ∀ s ∈ ball (0 : ℂ) r₀, s ≠ 0 → ∀ j,
      residue (fun y => F s y / y ^ (j + 1)) 0 = g j s := by
    intro s hs hs0 j
    have hb0 := hne s hs hs0
    set φ : ℂ → ℂ := fun u => ((u - S s) ^ (1 + 1))⁻¹ / ρ u ^ (j + 1) with hφ
    have hφm : MeromorphicAt φ 0 :=
      (AnalyticAt.meromorphicAt (by fun_prop (disch := simp [hb0]))).fun_div
        (hρ.fun_pow _).meromorphicAt
    have hcomp : MeromorphicAt (fun y => φ (S y) * deriv S y) 0 :=
      (show MeromorphicAt φ (S 0) by rwa [h0]).comp_analyticAt hS |>.fun_mul
        hS.deriv.meromorphicAt
    have he : (fun y => F s y / y ^ (j + 1)) =ᶠ[𝓝[≠] 0] fun y =>
        deriv S s * (φ (S y) * deriv S y) - 1 / (s - y) ^ 2 / y ^ (j + 1) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hκS, self_mem_nhdsWithin] with y hy (hy0 : y ≠ 0)
      simp only [hF, hφ]
      rw [hy, sub_div, ← neg_sub (S y) (S s), neg_sq]
      field_simp
    rw [residue_congr he, residue_sub ((MeromorphicAt.const _ 0).fun_mul hcomp)
        (by fun_prop), residue_const_mul hcomp, residue_comp_mul_deriv hS h0 h1 hφm,
      residue_sub_sq_inv_div_pow hs0,
      show residue φ 0 = taylorCoeff (S s) 1 (coordTest ρ (j + 1)) from
        (taylorCoeff_coordTest hρ (j + 1) hb0 1).symm, taylorCoeff]
    simp only [hg, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
  refine ⟨fun e => residue (fun s => g (e 1) s / s ^ (e 0 + 1)) 0, ?_⟩
  obtain ⟨r, hr, ρ', hρ', hrr, hρr⟩ : ∃ r > (0 : ℝ), ∃ ρ' > (0 : ℝ), r < r₀ ∧ ρ' < r :=
    ⟨r₀ / 2, by linarith, r₀ / 4, by linarith, by linarith, by linarith⟩
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 r₀ := closedBall_subset_ball hrr
  have hsub' : closedBall (0 : ℂ) ρ' ⊆ ball 0 r₀ :=
    (closedBall_subset_closedBall hρr.le).trans hsub
  have hsep : ∀ s ∈ sphere (0 : ℂ) r, ∀ y ∈ closedBall (0 : ℂ) ρ', s ≠ y :=
    fun s hs y hy e => by
      rw [mem_sphere_zero_iff_norm, e] at hs
      exact hρr.not_ge (hs ▸ mem_closedBall_zero_iff.1 hy)
  have hden : ∀ s ∈ sphere (0 : ℂ) r, ∀ y ∈ closedBall (0 : ℂ) ρ', S s - S y ≠ 0 :=
    fun s hs y hy => sub_ne_zero.2 fun e =>
      hsep s hs y hy (hinj (hsub (sphere_subset_closedBall hs)) (hsub' hy) e)
  have hFd : ∀ s ∈ sphere (0 : ℂ) r, DifferentiableOn ℂ (F s) (closedBall 0 ρ') := fun s hs =>
    (((hS'd.mono hsub').const_mul _).div (((hSd.mono hsub').const_sub _).pow 2)
      fun y hy => pow_ne_zero 2 (hden s hs y hy)).sub
      ((differentiableOn_const _).div (by fun_prop)
        fun y hy => pow_ne_zero 2 (sub_ne_zero.2 (hsep s hs y hy)))
  have hFc : ContinuousOn (fun p : ℂ × ℂ => F p.1 p.2) (sphere 0 r ×ˢ closedBall 0 ρ') := by
    have c1 := fun {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 r₀)) =>
      hh.continuousOn.comp (s := sphere (0 : ℂ) r ×ˢ closedBall (0 : ℂ) ρ') continuousOn_fst
        fun p hp => hsub (sphere_subset_closedBall hp.1)
    have c2 := fun {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 r₀)) =>
      hh.continuousOn.comp (s := sphere (0 : ℂ) r ×ˢ closedBall (0 : ℂ) ρ') continuousOn_snd
        fun p hp => hsub' hp.2
    exact (((c1 hS'd).mul (c2 hS'd)).div (((c1 hSd).sub (c2 hSd)).pow 2)
      fun p hp => pow_ne_zero 2 (hden _ hp.1 _ hp.2)).sub
      (continuousOn_const.div (by fun_prop)
        fun p hp => pow_ne_zero 2 (sub_ne_zero.2 (hsep _ hp.1 _ hp.2)))
  obtain ⟨M, hM⟩ := ((isCompact_sphere _ _).prod
    (isCompact_closedBall _ _)).exists_bound_of_continuousOn hFc
  have hsph : ∀ s ∈ sphere (0 : ℂ) r, s ≠ 0 := fun s hs => ne_of_mem_sphere hs hr.ne'
  have hgM : ∀ j, ∀ s ∈ sphere (0 : ℂ) r, ‖g j s‖ * ρ' ^ j ≤ M := fun j s hs => by
    rw [← hres s (hsub (sphere_subset_closedBall hs)) (hsph s hs) j]
    exact norm_residue_div_pow_mul_le hρ' ((hFd s hs).mono Set.sdiff_subset)
      (fun y hy => hM (s, y) ⟨hs, sphere_subset_closedBall hy⟩) j
  filter_upwards [ball_mem_nhds (0 : Fin 2 → ℂ) hρ'] with ξ hξ hξne
  rw [mem_ball_zero_iff] at hξ
  have hx : ‖ξ 0‖ < r := ((norm_le_pi_norm ξ 0).trans_lt hξ).trans hρr
  have hy : ‖ξ 1‖ < ρ' := (norm_le_pi_norm ξ 1).trans_lt hξ
  have hym : ξ 1 ∈ ball (0 : ℂ) r₀ := hsub' (mem_closedBall_zero_iff.2 hy.le)
  obtain ⟨G, hGd, hGe⟩ := exists_differentiableOn_sub_sq isOpen_ball hSd hinj hym (hb _ hym)
  have hsum := hasSum_prod_residue_div_pow hρ'
    (fun j => (hgd j).mono (Set.sdiff_subset_sdiff_left hsub)) hgM hx hy (hGd.mono hsub)
    fun s hs => by
      rw [hGe s (hsub (sphere_subset_closedBall hs))
        (hsep s hs _ (mem_closedBall_zero_iff.2 hy.le))]
      refine (hasSum_residue_div_pow (hFd s hs) hy).congr_fun fun j => ?_
      rw [hres s (hsub (sphere_subset_closedBall hs)) (hsph s hs) j]
  rw [hGe _ (hsub (mem_closedBall_zero_iff.2 hx.le)) hξne] at hsum
  rw [← (finTwoArrowEquiv ℕ).symm.hasSum_iff]
  refine hsum.congr_fun fun e => ?_
  simp [finTwoArrowEquiv, Fin.prod_univ_two]

/-- The derivative of `s² B (s t₀, s t₁)` at `s = 1`, over `Q`, where `B` is the bidifferential
along `ρ`: in the coordinates `x_i = -Q log η_i` it is `-(∂/∂x₁ + ∂/∂x₂) (ω₀₂ / dx₁ dx₂) dx₁ dx₂`. -/
def scalingForm (Q : ℕ) (ρ : ℂ → ℂ) (t : Fin 2 → ℂ) : ℂ :=
  deriv (fun s => s ^ 2 * (deriv ρ (s * t 0) * deriv ρ (s * t 1) /
    (ρ (s * t 0) - ρ (s * t 1)) ^ 2)) 1 / Q

/-- A linear factor times a power is bounded by a larger power. -/
theorem add_two_mul_pow_le (n : ℕ) : ((n : ℝ) + 2) * (3 / 2) ^ (n + 1) ≤ 9 / 2 * 2 ^ n := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 3 by norm_num) n
  calc ((n : ℝ) + 2) * (3 / 2) ^ (n + 1) ≤ (3 * (1 + 1 / 3) ^ n) * (3 / 2) ^ (n + 1) := by
        gcongr
        linarith
    _ = 9 / 2 * ((1 + 1 / 3) * (3 / 2)) ^ n := by rw [mul_pow, pow_succ]; ring
    _ = 9 / 2 * 2 ^ n := by norm_num

/-- **Termwise derivative along scalings**: if a power series in two variables converges at `2 x`,
the sum of `b e x^e s^(|e| + 2)` has the derivative `∑ (|e| + 2) b e x^e` at `s = 1`. -/
theorem hasDerivAt_scaling {b : (Fin 2 → ℕ) → ℂ} {x : Fin 2 → ℂ}
    (h : Summable fun e => b e * ∏ i, (2 * x i) ^ e i) :
    Summable (fun e => ((e 0 + e 1 + 2 : ℕ) : ℂ) * (b e * ∏ i, x i ^ e i)) ∧
      HasDerivAt (fun s => ∑' e, b e * (∏ i, x i ^ e i) * s ^ (e 0 + e 1 + 2))
        (∑' e, ((e 0 + e 1 + 2 : ℕ) : ℂ) * (b e * ∏ i, x i ^ e i)) 1 := by
  have hu := h.norm.mul_left (9 / 2)
  have hn : ∀ e : Fin 2 → ℕ, ‖b e * ∏ i, (2 * x i) ^ e i‖ =
      ‖b e * ∏ i, x i ^ e i‖ * 2 ^ (e 0 + e 1) := fun e => by
    simp only [Fin.prod_univ_two, norm_mul, norm_pow, mul_pow, Complex.norm_ofNat, pow_add]
    ring
  have hb : ∀ (e : Fin 2 → ℕ) (s : ℂ), s ∈ ball (1 : ℂ) (1 / 2) →
      ‖b e * (∏ i, x i ^ e i) * (((e 0 + e 1 + 2 : ℕ) : ℂ) * s ^ (e 0 + e 1 + 1))‖ ≤
        9 / 2 * ‖b e * ∏ i, (2 * x i) ^ e i‖ := fun e s hs => by
    have hs' : ‖s‖ ≤ 3 / 2 := by
      have h1 := norm_sub_norm_le s 1
      have h2 := mem_ball_iff_norm.1 hs
      rw [norm_one] at h1
      linarith
    rw [hn, norm_mul (b e * _), norm_mul (Nat.cast _), norm_pow, Complex.norm_natCast]
    have h2 := add_two_mul_pow_le (e 0 + e 1)
    have h3 : ((e 0 + e 1 + 2 : ℕ) : ℝ) * ‖s‖ ^ (e 0 + e 1 + 1) ≤ 9 / 2 * 2 ^ (e 0 + e 1) := by
      refine le_trans ?_ h2
      push_cast
      gcongr
    exact (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans_eq (by ring)
  have hone : (1 : ℂ) ∈ ball (1 : ℂ) (1 / 2) := mem_ball_self (by norm_num)
  have hs := hu.of_norm_bounded fun e => hb e 1 hone
  have hd := hasDerivAt_tsum_of_isPreconnected (t := ball (1 : ℂ) (1 / 2)) hu isOpen_ball
    (convex_ball _ _).isPreconnected
    (g := fun e s => b e * (∏ i, x i ^ e i) * s ^ (e 0 + e 1 + 2))
    (g' := fun e s => b e * (∏ i, x i ^ e i) * (((e 0 + e 1 + 2 : ℕ) : ℂ) * s ^ (e 0 + e 1 + 1)))
    (fun e s _ => by simpa using (hasDerivAt_pow (e 0 + e 1 + 2) s).const_mul _) hb hone
    (by
      refine Summable.of_norm_bounded h.norm fun e => ?_
      rw [hn, one_pow, mul_one]
      exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ one_le_two)) hone
  simp only [one_pow, mul_one] at hs hd
  simp only [mul_comm (Nat.cast _) (_ * ∏ i, x i ^ _)]
  exact ⟨hs, hd⟩

/-- The series of the scaling form. -/
theorem hasSum_scalingForm {b : (Fin 2 → ℕ) → ℂ} {x : Fin 2 → ℂ} (Q : ℕ) (hne : x 0 ≠ x 1)
    (h : Summable fun e => b e * ∏ i, (2 * x i) ^ e i)
    (hb : ∀ᶠ s in 𝓝 (1 : ℂ), HasSum (fun e => b e * ∏ i, (s * x i) ^ e i)
      (deriv S (s * x 0) * deriv S (s * x 1) / (S (s * x 0) - S (s * x 1)) ^ 2 -
        1 / (s * x 0 - s * x 1) ^ 2)) :
    HasSum (fun e => ((e 0 + e 1 + 2 : ℕ) : ℂ) / Q * b e * ∏ i, x i ^ e i)
      (scalingForm Q S x) := by
  obtain ⟨hs, hd⟩ := hasDerivAt_scaling h
  have he : (fun s => s ^ 2 * (deriv S (s * x 0) * deriv S (s * x 1) /
      (S (s * x 0) - S (s * x 1)) ^ 2)) =ᶠ[𝓝 1]
      fun s => (∑' e, b e * (∏ i, x i ^ e i) * s ^ (e 0 + e 1 + 2)) + 1 / (x 0 - x 1) ^ 2 := by
    filter_upwards [hb, eventually_ne_nhds one_ne_zero] with s hs hs0
    have h1 := (hs.mul_left (s ^ 2)).tsum_eq
    have h2 : ∀ e : Fin 2 → ℕ, b e * (∏ i, x i ^ e i) * s ^ (e 0 + e 1 + 2) =
        s ^ 2 * (b e * ∏ i, (s * x i) ^ e i) := fun e => by
      simp only [Fin.prod_univ_two, mul_pow, pow_add]
      ring
    have h3 := sub_ne_zero.2 hne
    rw [tsum_congr h2, h1, ← mul_sub s]
    field_simp
    ring
  rw [scalingForm, he.deriv_eq, deriv_add_const, hd.deriv]
  exact (hs.hasSum.div_const (Q : ℂ)).congr_fun fun e => by ring

/-- The common series: the annulus potential and the integral of the scaling form. -/
theorem exists_annulusSeries (hS : AnalyticAt ℂ S 0) (h0 : S 0 = 0) (h1 : deriv S 0 ≠ 0) (Q : ℕ) :
    ∃ c : (Fin 2 → ℕ) → ℂ,
      (∀ᶠ η in 𝓝 (0 : Fin 2 → ℂ), Summable fun e => c e * ∏ i, (2 * η i) ^ e i) ∧
      (∀ᶠ η in 𝓝 (0 : Fin 2 → ℂ),
        HasSum (fun e => c e * ∏ i, η i ^ (e i + 1)) (bidifferentialPotential S η)) ∧
      ∀ᶠ η in 𝓝 (0 : Fin 2 → ℂ), HasSum (fun e => ((e 0 + e 1 + 2 : ℕ) : ℂ) / Q *
        (c e * ∏ i, η i ^ (e i + 1))) (potential (scalingForm Q S) η) := by
  obtain ⟨b, hb⟩ := exists_hasSum_sub_sq hS h0 h1
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hb
  have hsum : ∀ x : Fin 2 → ℂ, ‖x‖ < ε / 2 → Summable fun e => b e * ∏ i, x i ^ e i := by
    set y : Fin 2 → ℂ := ![((ε / 2 : ℝ) : ℂ), -((ε / 2 : ℝ) : ℂ)] with hy
    have hn : ∀ i, ‖y i‖ = ε / 2 := fun i => by
      fin_cases i <;> simp [hy, abs_of_pos hε]
    have hne : y 0 ≠ y 1 := by
      intro e
      have : ((ε / 2 : ℝ) : ℂ) = 0 := by simpa [hy, self_eq_neg] using e
      exact (half_pos hε).ne' (Complex.ofReal_eq_zero.1 this)
    have hs := (hball (y := y) (by
      rw [dist_zero_right, pi_norm_lt_iff hε]
      intro i
      rw [hn]
      linarith) hne).summable
    refine fun x hx => Summable.of_norm_bounded hs.norm fun e => ?_
    simp only [norm_mul, norm_prod, norm_pow, hn]
    gcongr with i
    exact (norm_le_pi_norm x i).trans hx.le
  have htwo : ∀ x : Fin 2 → ℂ, ‖x‖ < ε / 4 → Summable fun e => b e * ∏ i, (2 * x i) ^ e i :=
    fun x hx => hsum (fun i => 2 * x i) <| by
      rw [show (fun i => 2 * x i) = (2 : ℂ) • x from rfl, norm_smul, Complex.norm_ofNat]
      linarith
  have hcube : ∀ {r : ℝ} {x : Fin 2 → ℂ}, ‖x‖ < r → ∀ t ∈ Set.Icc (0 : Fin 2 → ℝ) 1,
      ‖fun i => (t i : ℂ) * x i‖ < r := fun {r x} hx t ht => by
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => ?_) hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ht.1 i)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ht.2 i)).trans (norm_le_pi_norm x i)
  have hW := hasSum_potential_of_hasSum (b := b)
    (f := fun t => deriv S (t 0) * deriv S (t 1) / (S (t 0) - S (t 1)) ^ 2 - 1 / (t 0 - t 1) ^ 2)
    (by
      filter_upwards [ball_mem_nhds (0 : Fin 2 → ℂ) (half_pos hε)] with x hx
      exact hsum x (mem_ball_zero_iff.1 hx))
    (by
      filter_upwards [ball_mem_nhds (0 : Fin 2 → ℂ) hε] with x hx hx0
      filter_upwards [MeasureTheory.ae_restrict_of_ae (ae_mul_ne (hx0 0)),
        MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht htI
      exact hball (by simpa using hcube (mem_ball_zero_iff.1 hx) t htI) ht)
  have hC := hasSum_potential_of_hasSum (f := scalingForm Q S)
    (b := fun e => ((e 0 + e 1 + 2 : ℕ) : ℂ) / Q * b e)
    (by
      filter_upwards [ball_mem_nhds (0 : Fin 2 → ℂ) (by positivity : 0 < ε / 4)] with x hx
      exact ((hasDerivAt_scaling (htwo x (mem_ball_zero_iff.1 hx))).1.div_const (Q : ℂ)).congr
        fun e => by ring)
    (by
      filter_upwards [ball_mem_nhds (0 : Fin 2 → ℂ) (by positivity : 0 < ε / 4)] with x hx hx0
      filter_upwards [MeasureTheory.ae_restrict_of_ae (ae_mul_ne (hx0 0)),
        MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht htI
      have hx' := hcube (mem_ball_zero_iff.1 hx) t htI
      refine hasSum_scalingForm Q ht (htwo _ hx') ?_
      filter_upwards [ball_mem_nhds (1 : ℂ) one_pos, eventually_ne_nhds one_ne_zero] with s hs hs0
      refine hball (y := fun i => s * ((t i : ℂ) * x i)) ?_ fun e => ht (mul_left_cancel₀ hs0 e)
      have h2 : ‖s‖ < 2 := by
        have h3 := norm_sub_norm_le s 1
        have h4 := mem_ball_iff_norm.1 hs
        rw [norm_one] at h3
        linarith
      rw [dist_zero_right, show (fun i => s * ((t i : ℂ) * x i)) = s • fun i => (t i : ℂ) * x i
        from rfl, norm_smul]
      nlinarith [norm_nonneg s, norm_nonneg fun i => (t i : ℂ) * x i])
  have hinj : Function.Injective fun (e : Fin 2 → ℕ) (i : Fin 2) => e i + 1 :=
    fun e e' h => funext fun i => Nat.succ_injective (congrFun h i)
  have hoff : ∀ (b' : (Fin 2 → ℕ) → ℂ) (η : Fin 2 → ℂ),
      ∀ e ∉ Set.range fun (e : Fin 2 → ℕ) (i : Fin 2) => e i + 1,
        (if ∀ i, e i ≠ 0 then b' (fun i => e i - 1) / ∏ i, (e i : ℂ) else 0) *
          ∏ i, η i ^ e i = 0 := fun b' η e he => by
    rw [if_neg fun h => he ⟨fun i => e i - 1, funext fun i => ?_⟩, zero_mul]
    have := h i
    show e i - 1 + 1 = e i
    omega
  have hne : ∀ (e : Fin 2 → ℕ) (i : Fin 2), e i + 1 ≠ 0 := fun e i => Nat.succ_ne_zero _
  refine ⟨fun e => b e / ∏ i, ((e i + 1 : ℕ) : ℂ), ?_, ?_, ?_⟩
  · filter_upwards [ball_mem_nhds (0 : Fin 2 → ℂ) (by positivity : 0 < ε / 4)] with x hx
    refine Summable.of_norm_bounded (htwo x (mem_ball_zero_iff.1 hx)).norm fun e => ?_
    rw [div_mul_eq_mul_div, norm_div]
    refine div_le_self (norm_nonneg _) ?_
    rw [norm_prod]
    exact Finset.one_le_prod fun i _ => by
      rw [Complex.norm_natCast]
      exact_mod_cast Nat.succ_pos (e i)
  · filter_upwards [hW] with η h
    refine ((hinj.hasSum_iff (hoff b η)).2 h).congr_fun fun e => ?_
    simp only [Function.comp_apply, if_pos (hne e), Nat.add_sub_cancel]
  · filter_upwards [hC] with η h
    refine ((hinj.hasSum_iff (hoff (fun e => ((e 0 + e 1 + 2 : ℕ) : ℂ) / Q * b e) η)).2
      h).congr_fun fun e => ?_
    simp only [Function.comp_apply, if_pos (hne e), Nat.add_sub_cancel]
    ring

/-- **The annulus potential along scalings**: `(η₁ ∂₁ + η₂ ∂₂) W₀,₂ = Q ∫∫ C`. -/
theorem eventually_deriv_annulusPotential (hS : AnalyticAt ℂ S 0) (h0 : S 0 = 0)
    (h1 : deriv S 0 ≠ 0) {Q : ℕ} (hQ : 0 < Q) :
    ∀ᶠ η in 𝓝 (0 : Fin 2 → ℂ), HasDerivAt (fun s => bidifferentialPotential S fun i => s * η i)
      (Q * potential (scalingForm Q S) η) 1 := by
  obtain ⟨c, hc, hW, hC⟩ := exists_annulusSeries hS h0 h1 Q
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hW
  filter_upwards [hc, hC, ball_mem_nhds (0 : Fin 2 → ℂ) (half_pos hε)] with η hs hCη hη
  obtain ⟨hsum, hd⟩ := hasDerivAt_scaling hs
  have hQ' : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hQ.ne'
  have he : (fun s => bidifferentialPotential S fun i => s * η i) =ᶠ[𝓝 1] fun s =>
      (∏ i, η i) * ∑' e, c e * (∏ i, η i ^ e i) * s ^ (e 0 + e 1 + 2) := by
    filter_upwards [ball_mem_nhds (1 : ℂ) one_pos] with s hs
    have h2 : ‖s‖ < 2 := by
      have h3 := norm_sub_norm_le s 1
      have h4 := mem_ball_iff_norm.1 hs
      rw [norm_one] at h3
      linarith
    have h := hball (y := fun i => s * η i) (by
      rw [dist_zero_right, show (fun i => s * η i) = s • η from rfl, norm_smul]
      nlinarith [norm_nonneg s, norm_nonneg η, mem_ball_zero_iff.1 hη])
    rw [← h.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun e => ?_
    simp only [Fin.prod_univ_two, mul_pow, pow_add, pow_one]
    ring
  refine ((hd.const_mul (∏ i, η i)).congr_of_eventuallyEq he).congr_deriv ?_
  rw [← hCη.tsum_eq, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun e => ?_
  simp only [Fin.prod_univ_two, pow_add, pow_one]
  field_simp

/-- **The integral of the scaling form** has the coefficients of the annulus potential times the
sums of the exponents. -/
theorem hasDivisiblePart_scalingForm {Q : ℕ} (hQ : 0 < Q) (hS : AnalyticAt ℂ S 0) (h0 : S 0 = 0)
    (h1 : deriv S 0 ≠ 0) {a : (Fin 2 → ℕ) → ℂ}
    (ha : HasDivisiblePart Q (bidifferentialPotential S) a) :
    HasDivisiblePart Q (potential (scalingForm Q S)) fun μ => ((μ 0 + μ 1 : ℕ) : ℂ) * a μ := by
  obtain ⟨c, -, hW, hC⟩ := exists_annulusSeries hS h0 h1 Q
  obtain ⟨a', ha', haa⟩ := ha
  have hQ' : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hQ.ne'
  have hinj : Function.Injective fun (e : Fin 2 → ℕ) (i : Fin 2) => e i + 1 :=
    fun e e' h => funext fun i => Nat.succ_injective (congrFun h i)
  have hext : ∀ (c' : (Fin 2 → ℕ) → ℂ) {η : Fin 2 → ℂ} {w : ℂ},
      HasSum (fun e => c' e * ∏ i, η i ^ (e i + 1)) w →
        HasSum (fun e : Fin 2 → ℕ => (if ∀ i, e i ≠ 0 then c' (fun i => e i - 1) else 0) *
          ∏ i, η i ^ e i) w := fun c' {η w} h => by
    refine (hinj.hasSum_iff fun e he => ?_).1 (h.congr_fun fun e => ?_)
    · rw [if_neg fun h => he ⟨fun i => e i - 1, funext fun i => ?_⟩, zero_mul]
      have := h i
      show e i - 1 + 1 = e i
      omega
    · simp only [Function.comp_apply, if_pos fun i => Nat.succ_ne_zero (e i), Nat.add_sub_cancel]
  have huniq := coeff_eq_zero_of_hasSum
    (c := fun e => a' e - if ∀ i, e i ≠ 0 then c (fun i => e i - 1) else 0) (by
    filter_upwards [ha', hW] with η h h'
    have h2 := h.sub (hext c h')
    rw [sub_self] at h2
    simpa only [sub_mul] using h2)
  refine ⟨_, hC.mono fun η h => hext (fun e => ((e 0 + e 1 + 2 : ℕ) : ℂ) / Q * c e)
    (h.congr_fun fun e => mul_assoc _ _ _), fun μ => ?_⟩
  have h := sub_eq_zero.1 (congrFun huniq fun i => Q * μ i)
  simp only [haa, h]
  split_ifs with hμ
  · have h0 := hμ 0
    have h1 := hμ 1
    rw [show Q * μ 0 - 1 + (Q * μ 1 - 1) + 2 = Q * (μ 0 + μ 1) by rw [mul_add]; omega]
    push_cast
    field_simp
  · rw [mul_zero]

end FurtherTheory.TorusKnotBrane
