/-
The exponential series of the integrals of the forms.
-/
import Canon.Lemmas.FurtherTheory.FinitePart.Basic
import Canon.Lemmas.PowerSeries.LogOf

/-!
# The exponential series of the integrals of the forms

## Main results

* `FurtherTheory.sum_iteratedFinitePart`: the integrals of a sum of products of one-forms over a
  chain.
* `FurtherTheory.coeff_one_finitePartSeries`: the first coefficient of the series.
* `FurtherTheory.exists_sq_eq_finitePartSeries`: it has a square root.
-/

noncomputable section

open Filter Set TopologicalRecursion PowerSeries
open scoped Topology

namespace FurtherTheory

/-- The exponential of a series without constant term, to first order. -/
theorem coeff_one_exp_subst {F : ℂ⟦X⟧} (hF : constantCoeff F = 0) :
    coeff 1 ((exp ℂ).subst F) = coeff 1 F := by
  have h := congrArg (coeff 0) (derivative_subst (f := exp ℂ) (HasSubst.of_constantCoeff_zero' hF))
  rw [derivative_exp] at h
  simpa [coeff_derivative, coeff_mul, constantCoeff_exp_subst hF] using h

/-- It is the square of the exponential of its half. -/
theorem exp_subst_half_sq {F : ℂ⟦X⟧} (hF : constantCoeff F = 0) :
    (exp ℂ).subst ((1 / 2 : ℂ) • F) ^ 2 = (exp ℂ).subst F := by
  have h0 : HasSubst ((1 / 2 : ℂ) • F) := HasSubst.of_constantCoeff_zero' (by simp [hF])
  rw [← subst_pow h0, exp_pow_eq_rescale_exp, rescale_eq_subst,
    subst_comp_subst_apply (HasSubst.smul_X' _) h0, subst_smul h0, subst_X h0, smul_smul]
  norm_num

/-- A series with constant term `1` has a square root with constant term `1`. -/
theorem exists_sq_eq_of_constantCoeff {F : ℂ⟦X⟧} (hF : constantCoeff F = 1) :
    ∃ T : ℂ⟦X⟧, T ^ 2 = F ∧ constantCoeff T = 1 := by
  have h0 := constantCoeff_logOf hF
  exact ⟨_, (exp_subst_half_sq h0).trans (exp_subst_logOf hF),
    constantCoeff_exp_subst (by simp [h0])⟩

/-- The square root with constant term `1` is unique. -/
theorem eq_of_sq_eq_sq {T T' : ℂ⟦X⟧} (h : T' ^ 2 = T ^ 2) (h0 : constantCoeff T = 1)
    (h0' : constantCoeff T' = 1) : T' = T := by
  refine (sq_eq_sq_iff_eq_or_eq_neg.1 h).resolve_right fun h => ?_
  have h1 := congrArg constantCoeff h
  rw [map_neg, h0, h0'] at h1
  norm_num at h1

/-- A function of families of one element. -/
theorem comp_cons_elim0 {X : Type*} (f : (Fin 1 → X) → ℂ) :
    (fun p => f (Fin.cons p Fin.elim0)) = fun p => f fun _ => p :=
  funext fun p => congrArg f (funext fun i : Fin 1 => by rw [Subsingleton.elim i 0]; rfl)

/-- The mean of series with constant term `1` has constant term `1`, unless the theta function is
`0`. -/
theorem constantCoeff_thetaMean {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (μ ν w : Fin g → ℂ)
    {F : (Fin g → ℂ) → ℂ⟦X⟧} (hF : ∀ p, constantCoeff (F p) = 1) :
    constantCoeff (thetaMean τ μ ν w F) = RiemannSurface.thetaWithCharacteristic τ μ ν w /
      RiemannSurface.thetaWithCharacteristic τ μ ν w := by
  rw [← coeff_zero_eq_constantCoeff_apply, thetaMean, evalNegHom, coeff_rescale, pow_zero, one_mul,
    coeff_mk]
  simp only [coeff_zero_eq_constantCoeff_apply, hF, mul_one]
  rw [RiemannSurface.thetaWithCharacteristic]

/-- A quotient of such means has a square root with constant term `1` exactly if the theta function
does not vanish at the two arguments. -/
theorem exists_sq_eq_thetaMean_iff {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {μ ν w w' : Fin g → ℂ}
    {F G : (Fin g → ℂ) → ℂ⟦X⟧} (hF : ∀ p, constantCoeff (F p) = 1)
    (hG : ∀ p, constantCoeff (G p) = 1) :
    (∃ T : ℂ⟦X⟧, T ^ 2 = thetaMean τ μ ν w F * (thetaMean τ μ ν w' G)⁻¹ ∧ constantCoeff T = 1) ↔
      RiemannSurface.thetaWithCharacteristic τ μ ν w ≠ 0 ∧
        RiemannSurface.thetaWithCharacteristic τ μ ν w' ≠ 0 := by
  have h1 := constantCoeff_thetaMean τ μ ν w hF
  have h2 := constantCoeff_thetaMean τ μ ν w' hG
  constructor
  · rintro ⟨T, hT, h0⟩
    have h3 := congrArg constantCoeff hT
    rw [map_pow, h0, one_pow, map_mul, constantCoeff_inv, h1, h2] at h3
    constructor <;> intro h <;> simp [h] at h3
  · rintro ⟨h, h'⟩
    refine exists_sq_eq_of_constantCoeff ?_
    rw [map_mul, constantCoeff_inv, h1, h2, div_self h, div_self h', inv_one, mul_one]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type*} [Fintype ι]

/-- The integrals of a sum of products of one-forms over a chain. -/
theorem sum_iteratedFinitePart {A : Type*} [Fintype A] {z : ℝ → ℂ}
    (hz : Tendsto z (𝓝[>] 0) (𝓝[≠] 0)) {w : ι → ℂ} {γ : ι → ℝ → X} {n : ℕ}
    {f : (Fin n → X) → ℂ} {φ : A → X → ℂ} {k : A → ℂ} {c : A → ι → ℂ}
    (hf : ∀ q : Fin n → X, (∀ i, ∃ j, q i ∈ γ j '' Ioc 0 1) → f q = ∑ a, k a * ∏ i, φ a (q i))
    (hc : ∀ a j, HasFinitePart z (formAlong (φ a) (γ j)) (c a j)) :
    ∑ e : Fin n → ι, (∏ i, w (e i)) * iteratedFinitePart z n (γ ∘ e) f =
      ∑ a, k a * (∑ j, w j * c a j) ^ n := by
  simp only [Fintype.sum_pow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [iteratedFinitePart_eq_sum (γ := γ ∘ e) hz (fun q hq => hf q fun i => ⟨e i, hq i⟩)
    fun a i => hc a (e i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

/-- A constant factor of the coordinate does not matter. -/
theorem iteratedFinitePart_const_mul {k : ℂ} (hk : k ≠ 0) (z : ℝ → ℂ) {n : ℕ} (γ : Fin n → ℝ → X)
    (f : (Fin n → X) → ℂ) :
    iteratedFinitePart (fun s => k * z s) n γ f = iteratedFinitePart z n γ f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iteratedFinitePart, ih, finitePart_const_mul hk]

variable [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] {x ℓ : X → ℂ} {g : ℕ}
  {A B : Fin g → ℝ → X} (S : EynardOrantin.SpectralCurve x ℓ A B) (z : ℝ → ℂ) (w : ι → ℂ)
  (γ : ι → ℝ → X)

/-- A constant factor of the coordinate does not matter for the series. -/
theorem finitePartSeries_const_mul {k : ℂ} (hk : k ≠ 0) :
    finitePartSeries S (fun s => k * z s) w γ = finitePartSeries S z w γ := by
  simp only [finitePartSeries, iteratedFinitePart_const_mul hk]

/-- The order of the paths does not matter for the series. -/
theorem finitePartSeries_comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) :
    finitePartSeries S z (w ∘ e) (γ ∘ e) = finitePartSeries S z w γ := by
  have h : ∀ (n : ℕ) (F : (Fin n → ι) → ℂ), ∑ k : Fin n → κ, F (e ∘ k) = ∑ k, F k := fun n F =>
    Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) e) _ _ fun _ => rfl
  simp only [finitePartSeries]
  congr! 6
  exact h _ fun k => (∏ i, w (k i)) * iteratedFinitePart z _ (γ ∘ k) (S.form _ _)

/-- Its constant term is `1`. -/
theorem constantCoeff_finitePartSeries : constantCoeff (finitePartSeries S z w γ) = 1 :=
  constantCoeff_exp_subst (by simp)

/-- The same for the integrals themselves. -/
theorem constantCoeff_chainSeries : constantCoeff (chainSeries S w γ) = 1 :=
  constantCoeff_exp_subst (by simp)

/-- The series has a square root, whose first coefficient is half its own. -/
theorem exists_sq_eq_finitePartSeries : ∃ T : ℂ⟦X⟧, T ^ 2 = finitePartSeries S z w γ ∧
    constantCoeff T = 1 ∧ coeff 1 T = coeff 1 (finitePartSeries S z w γ) / 2 := by
  rw [finitePartSeries]
  generalize hF : (mk fun χ => if χ = 0 then (0 : ℂ) else _) = F
  have h0 : constantCoeff F = 0 := by simp [← hF]
  have h1 : constantCoeff ((1 / 2 : ℂ) • F) = 0 := by simp [h0]
  refine ⟨_, exp_subst_half_sq h0, constantCoeff_exp_subst h1, ?_⟩
  rw [coeff_one_exp_subst h1, coeff_one_exp_subst h0, coeff_smul, smul_eq_mul]
  ring

/-- The first coefficient of the exponential of a series of integrals. -/
theorem coeff_one_exp_sum (I : (n : ℕ) → (Fin n → ℝ → X) → ((Fin n → X) → ℂ) → ℂ)
    (hI : ∀ γ f, I 0 γ f = f Fin.elim0) :
    coeff 1 ((exp ℂ).subst (mk fun χ => if χ = 0 then 0 else
      ∑ h ∈ Finset.range (χ + 2), ((χ + 2 - 2 * h).factorial : ℂ)⁻¹ *
        ∑ e : Fin (χ + 2 - 2 * h) → ι, (∏ i, w (e i)) *
          I (χ + 2 - 2 * h) (γ ∘ e) (S.form h (χ + 2 - 2 * h)))) =
      (∑ e : Fin 3 → ι, (∏ i, w (e i)) * I 3 (γ ∘ e) (S.form 0 3)) / 6 +
        ∑ i, w i * I 1 (fun _ => γ i) (S.form 1 1) := by
  rw [coeff_one_exp_subst (by simp), coeff_mk, if_neg one_ne_zero,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h1 : ∑ e : Fin 1 → ι, (∏ i, w (e i)) * I 1 (γ ∘ e) (S.form 1 1) =
      ∑ i, w i * I 1 (fun _ => γ i) (S.form 1 1) :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ fun e => by
      rw [Fin.prod_univ_one]
      exact congrArg (fun δ => w (e 0) * I 1 δ (S.form 1 1))
        (funext fun i => by rw [Subsingleton.elim i 0]; rfl)
  have h2 : ∑ e : Fin 0 → ι, (∏ i, w (e i)) * I 0 (γ ∘ e) (S.form 2 0) = 0 := by
    simp [hI, EynardOrantin.SpectralCurve.form]
  have h3 : ((Nat.factorial 3 : ℕ) : ℂ)⁻¹ = 1 / 6 := by norm_num [Nat.factorial]
  show ((Nat.factorial 3 : ℕ) : ℂ)⁻¹ * ∑ e : Fin 3 → ι, (∏ i, w (e i)) * I 3 (γ ∘ e) (S.form 0 3) +
    ((Nat.factorial 1 : ℕ) : ℂ)⁻¹ * ∑ e : Fin 1 → ι, (∏ i, w (e i)) * I 1 (γ ∘ e) (S.form 1 1) +
    ((Nat.factorial 0 : ℕ) : ℂ)⁻¹ * ∑ e : Fin 0 → ι, (∏ i, w (e i)) * I 0 (γ ∘ e) (S.form 2 0) = _
  rw [h1, h2, h3]
  simp
  ring

/-- The first coefficient of the series. -/
theorem coeff_one_finitePartSeries : coeff 1 (finitePartSeries S z w γ) =
    (∑ e : Fin 3 → ι, (∏ i, w (e i)) * iteratedFinitePart z 3 (γ ∘ e) (S.form 0 3)) / 6 +
      ∑ i, w i * finitePart z (formAlong (fun p => S.form 1 1 fun _ => p) (γ i)) := by
  rw [← comp_cons_elim0]
  exact coeff_one_exp_sum S w γ (iteratedFinitePart z) fun _ _ => rfl

/-- The same for the integrals themselves. -/
theorem coeff_one_chainSeries : coeff 1 (chainSeries S w γ) =
    (∑ e : Fin 3 → ι, (∏ i, w (e i)) * iteratedIntegral 3 (γ ∘ e) (S.form 0 3)) / 6 +
      ∑ i, w i * integralAlong (fun p => S.form 1 1 fun _ => p) (γ i) := by
  rw [← comp_cons_elim0]
  exact coeff_one_exp_sum S w γ iteratedIntegral fun _ _ => rfl

end FurtherTheory

end
