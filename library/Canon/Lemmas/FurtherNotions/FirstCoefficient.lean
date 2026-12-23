/-
The first coefficient of the kernel in genus one.
-/
import Canon.Lemmas.FurtherTheory.FinitePart.Series
import Canon.Lemmas.FurtherNotions.IteratedIntegral
import Canon.Lemmas.FurtherNotions.ThetaDerivative
import Canon.Lemmas.StatementNotions.EynardOrantin.LowOrder

/-!
# The first coefficient of the kernel in genus one

## Main results

* `FurtherNotions.FirstCoefficient.coeff_thetaMean`: the means of polynomials are derivatives of the
  theta function.
* `FurtherNotions.FirstCoefficient.coeff_one_kernel`: the first coefficient of the series of the kernel.
-/

noncomputable section

open Set TopologicalRecursion RiemannSurface PowerSeries
open scoped Manifold Real

namespace FurtherNotions.FirstCoefficient

section Mean

variable {τ : ℂ} (hτ : 0 < τ.im) (μ ν : Fin 1 → ℂ) (z : ℂ)
include hτ

/-- The means of polynomials are derivatives of the theta function. -/
theorem coeff_thetaMean {F : (Fin 1 → ℂ) → PowerSeries ℂ} {χ n : ℕ} {f : Fin n → ℂ}
    (hF : ∀ q, coeff χ (F q) = ∑ d, f d * q 0 ^ (d : ℕ)) :
    coeff χ (thetaMean !![τ] μ ν (fun _ => z) F) = (-1) ^ χ * ∑ d, f d *
      (iteratedDeriv d (fun w => thetaWithCharacteristic !![τ] μ ν fun _ => w) z /
        ((2 * π * Complex.I) ^ (d : ℕ) * thetaWithCharacteristic !![τ] μ ν fun _ => z)) := by
  have h1 (d : ℕ) : Summable fun p => thetaTerm !![τ] μ ν (fun _ => z) p * (p 0 + μ 0) ^ d := by
    obtain ⟨u, hu, hle⟩ := ThetaDerivative.exists_summable μ ν hτ d z
    have h2 := (hu.of_norm_bounded fun p => hle p z (Metric.mem_ball_self one_pos)).mul_right
      ((2 * π * Complex.I) ^ d)⁻¹
    refine h2.congr fun p => ?_
    rw [mul_pow, mul_assoc, mul_assoc, mul_comm ((p 0 + μ 0 : ℂ) ^ d),
      mul_inv_cancel_left₀ (pow_ne_zero d Complex.two_pi_I_ne_zero)]
  have h2 : ∀ d, ∑' p, thetaTerm !![τ] μ ν (fun _ => z) p * (p 0 + μ 0) ^ d =
      iteratedDeriv d (fun w => thetaWithCharacteristic !![τ] μ ν fun _ => w) z /
        (2 * π * Complex.I) ^ d := fun d => by
    rw [ThetaDerivative.iteratedDeriv_theta μ ν hτ,
      eq_div_iff (pow_ne_zero d Complex.two_pi_I_ne_zero), ← tsum_mul_right]
    exact tsum_congr fun p => by rw [mul_assoc, ← mul_pow, mul_comm (p 0 + μ 0 : ℂ)]
  rw [thetaMean, evalNegHom, coeff_rescale, coeff_mk]
  refine congrArg _ ?_
  simp only [hF, Finset.mul_sum, mul_left_comm _ (f _)]
  rw [Summable.tsum_finsetSum fun (d : Fin n) _ => (h1 d).mul_left (f d), Finset.sum_div]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [tsum_mul_left, h2, mul_div_assoc, div_div]

end Mean

section Curve

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g : ℕ} {A B : Fin g → ℝ → X}
  {S : EynardOrantin.SpectralCurve x ℓ A B}

/-- The terms with no points vanish. -/
theorem sum_iteratedIntegral_of_eq_zero {ι : Type*} [Fintype ι] (w : ι → ℂ) (δ : ι → ℝ → X) (h : ℕ)
    {n : ℕ} (hn : n = 0) :
    ∑ e : Fin n → ι, (∏ i, w (e i)) * iteratedIntegral n (δ ∘ e) (S.form h n) = 0 := by
  subst hn
  simp [iteratedIntegral, EynardOrantin.SpectralCurve.form]

variable (hv : ∀ a ∈ S.ramification, S.dv a ≠ 0)
include hv

/-- The integrals of `ω^0_3` are sums of products of integrals of the Bergman kernel. -/
theorem iteratedIntegral_form {n : ℕ} (hn : n = 3) {δ : Fin n → ℝ → X}
    (hδ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, δ i t ∉ S.ramification) (hB : ∀ i, ∀ a ∈ S.ramification,
      IntervalIntegrable (formAlong (fun p => S.bergman p a) (δ i)) MeasureTheory.volume 0 1) :
    iteratedIntegral n δ (S.form 0 n) = ∑ a : S.ramification,
      (deriv (chartCoeff S.du a) (extChartAt 𝓘(ℂ) (a : X) a) * S.dv a)⁻¹ *
        ∏ i, integralAlong (fun p => S.bergman p a) (δ i) := by
  subst hn
  have hI : IsIterated (iteratedIntegral (X := X)) := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  refine hI.eq_sum (A := S.ramification) (φ := fun a p => S.bergman p a) (fun a i => hB i a a.2)
    fun q hq => ?_
  rw [EynardOrantin.SpectralCurve.form_zero_three hv fun i => ?_, ← Finset.sum_coe_sort]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.prod_univ_three, div_eq_inv_mul]
  · obtain ⟨t, ht, h⟩ := hq i
    exact h ▸ hδ i t ht

/-- The first coefficient of the series of a chain. -/
theorem coeff_one_chainSeries_eq {ι : Type*} [Fintype ι] (w : ι → ℂ) {δ : ι → ℝ → X}
    (hδ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, δ i t ∉ S.ramification)
    (hB : ∀ i, ∀ a ∈ S.ramification,
      IntervalIntegrable (formAlong (fun p => S.bergman p a) (δ i)) MeasureTheory.volume 0 1) :
    coeff 1 (chainSeries S w δ) = (∑ a : S.ramification,
      (deriv (chartCoeff S.du a) (extChartAt 𝓘(ℂ) (a : X) a) * S.dv a)⁻¹ *
        (∑ i, w i * integralAlong (fun p => S.bergman p a) (δ i)) ^ 3) / 6 +
          ∑ i, w i * integralAlong (fun p => S.form 1 1 fun _ => p) (δ i) := by
  rw [FurtherTheory.coeff_one_chainSeries]
  congr 2
  simp only [Fintype.sum_pow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [iteratedIntegral_form hv rfl (δ := δ ∘ e) (fun i => hδ (e i)) fun i => hB (e i),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_mul_distrib, mul_left_comm]
  rfl

omit hv in
/-- The first coefficient of the series of the kernel in genus one. -/
theorem coeff_one_kernel {A B : Fin 1 → ℝ → X} {S : EynardOrantin.SpectralCurve x ℓ A B}
    (hv : ∀ a ∈ S.ramification, S.dv a ≠ 0) {γ : ℝ → X}
    (hδ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ![γ, B 0] i t ∉ S.ramification)
    (hB : ∀ i, ∀ a ∈ S.ramification, IntervalIntegrable
      (formAlong (fun p => S.bergman p a) (![γ, B 0] i)) MeasureTheory.volume 0 1)
    {τ : ℂ} (hτ : 0 < τ.im) {μ ν : Fin 1 → ℂ} {T : ℕ → ℂ → ℂ} {G : ℕ → ℕ → ℕ → ℂ}
    (hT : ∀ d z, T d z = iteratedDeriv d (fun w => thetaWithCharacteristic !![τ] μ ν fun _ => w) z /
      thetaWithCharacteristic !![τ] μ ν fun _ => z)
    (hG : ∀ h n d, G h n d = iteratedIntegral (n + d) (Fin.append (fun _ : Fin n => γ)
      fun _ : Fin d => B 0) (S.form h (n + d)) /
        (n.factorial * ((2 * π * Complex.I) ^ d * d.factorial)))
    {z w : ℂ} (hz : thetaWithCharacteristic !![τ] μ ν (fun _ => z) ≠ 0)
    (hw : thetaWithCharacteristic !![τ] μ ν (fun _ => w) ≠ 0) :
    coeff 1 (thetaMean !![τ] μ ν (fun _ => w)
        (fun q => chainSeries S (Sum.elim (fun _ => 1) q) (Sum.elim ![γ] B)) *
      (thetaMean !![τ] μ ν (fun _ => z) fun q => chainSeries S q B)⁻¹) =
        -(G 1 1 0 + G 0 3 0 + T 1 w * G 0 2 1 + T 2 w * G 0 1 2 + (T 3 w - T 3 z) * G 0 0 3 +
          (T 1 w - T 1 z) * G 1 0 1) := by
  set c : S.ramification → ℂ := fun a =>
    (deriv (chartCoeff S.du a) (extChartAt 𝓘(ℂ) (a : X) a) * S.dv a)⁻¹
  set J : (ℝ → X) → S.ramification → ℂ := fun δ a => integralAlong (fun p => S.bergman p a) δ
  set I₁ : (ℝ → X) → ℂ := integralAlong fun p => S.form 1 1 fun _ => p with hI
  set P : ℕ → ℕ → ℂ := fun n d => ∑ a, c a * (J γ a ^ n * J (B 0) a ^ d) with hP
  have h3 : ∀ n d, n + d = 3 →
      G 0 n d = P n d / (n.factorial * ((2 * π * Complex.I) ^ d * d.factorial)) := fun n d h => by
      rw [hG, iteratedIntegral_form hv h]
      · simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        rfl
      · exact Fin.addCases (fun i => by simpa using hδ 0) fun i => by simpa using hδ 1
      · exact Fin.addCases (fun i => by simpa using hB 0) fun i => by simpa using hB 1
  have h4 : G 1 1 0 = I₁ γ := by
    rw [hG, hI, ← FurtherTheory.comp_cons_elim0]
    simp
    rfl
  have h5 : G 1 0 1 = I₁ (B 0) / (2 * π * Complex.I) := by
    rw [hG, hI, ← FurtherTheory.comp_cons_elim0]
    simp
    rfl
  have h6 : ∀ q : Fin 1 → ℂ,
      coeff 1 (chainSeries S (Sum.elim (fun _ : Fin 1 => 1) q) (Sum.elim ![γ] B)) =
        ∑ d, ![P 3 0 / 6 + I₁ γ, P 2 1 / 2 + I₁ (B 0), P 1 2 / 2, P 0 3 / 6] d * q 0 ^ (d : ℕ) :=
    fun q => by
      rw [coeff_one_chainSeries_eq hv]
      · have h7 : ∑ a, c a * (1 * J γ a + q 0 * J (B 0) a) ^ 3 =
            P 3 0 + 3 * P 2 1 * q 0 + 3 * P 1 2 * q 0 ^ 2 + P 0 3 * q 0 ^ 3 := by
          simp only [hP, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => by ring
        simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Sum.elim_inl, Sum.elim_inr,
          Fin.sum_univ_four]
        refine (congrArg (· / 6 + (1 * I₁ γ + q 0 * I₁ (B 0))) h7).trans ?_
        simp
        ring
      · exact Sum.rec (fun i => by rw [Subsingleton.elim i 0]; exact hδ 0)
          fun i => by rw [Subsingleton.elim i 0]; exact hδ 1
      · exact Sum.rec (fun i => by rw [Subsingleton.elim i 0]; exact hB 0)
          fun i => by rw [Subsingleton.elim i 0]; exact hB 1
  have h7 : ∀ q : Fin 1 → ℂ, coeff 1 (chainSeries S q B) =
      ∑ d, ![0, I₁ (B 0), 0, P 0 3 / 6] d * q 0 ^ (d : ℕ) := fun q => by
    rw [coeff_one_chainSeries_eq hv]
    · have h7 : ∑ a, c a * (q 0 * J (B 0) a) ^ 3 = P 0 3 * q 0 ^ 3 := by
        simp only [hP, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by ring
      simp only [Fin.sum_univ_one, Fin.sum_univ_four]
      refine (congrArg (· / 6 + q 0 * I₁ (B 0)) h7).trans ?_
      simp
      ring
    · exact fun i => by rw [Subsingleton.elim i 0]; exact hδ 1
    · exact fun i => by rw [Subsingleton.elim i 0]; exact hB 1
  have h8 := coeff_thetaMean hτ μ ν w h6
  have h9 := coeff_thetaMean hτ μ ν z h7
  have h10 : ∀ F F' : PowerSeries ℂ, constantCoeff F = 1 → constantCoeff F' = 1 →
      coeff 1 (F * F'⁻¹) = coeff 1 F - coeff 1 F' := fun F F' hF hF' => by
    have h11 := congrArg (coeff 1) (PowerSeries.mul_inv_cancel F' (by simp [hF']))
    rw [coeff_one_mul, constantCoeff_inv, hF', inv_one, mul_one, mul_one, coeff_one,
      if_neg one_ne_zero] at h11
    rw [coeff_one_mul, constantCoeff_inv, hF, hF', inv_one, mul_one, mul_one]
    linear_combination h11
  have h11 : ∀ d z, iteratedDeriv d (fun w => thetaWithCharacteristic !![τ] μ ν fun _ => w) z /
      ((2 * π * Complex.I) ^ d * thetaWithCharacteristic !![τ] μ ν fun _ => z) =
        T d z / (2 * π * Complex.I) ^ d := fun d z => by rw [hT, div_div, mul_comm (_ ^ d)]
  have h12 : T 0 w = 1 := by rw [hT, iteratedDeriv_zero, div_self hw]
  have h0 : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [h10, h8, h9]
  · simp only [h11, Fin.sum_univ_four, h3 3 0 rfl, h3 2 1 rfl, h3 1 2 rfl, h3 0 3 rfl, h4, h5]
    generalize (2 * π * Complex.I : ℂ) = k at h0
    simp [h12, Nat.factorial]
    field_simp
    ring
  · exact (FurtherTheory.constantCoeff_thetaMean _ _ _ _ fun _ =>
      FurtherTheory.constantCoeff_chainSeries _ _ _).trans (div_self hw)
  · exact (FurtherTheory.constantCoeff_thetaMean _ _ _ _ fun _ =>
      FurtherTheory.constantCoeff_chainSeries _ _ _).trans (div_self hz)

end Curve

end FurtherNotions.FirstCoefficient

end
