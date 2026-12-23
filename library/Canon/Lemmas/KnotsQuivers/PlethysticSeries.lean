/-
Plethystic exponentials in one variable.
-/
import Canon.KnotsQuivers.PlethysticExponential
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Plethystic exponentials in one variable

For one variable and the family that is `c` in degree one and zero otherwise, with `ψ_s` raising
`c` to the power `s`, the plethystic exponential is `∑ (c q) ^ n x ^ n / (q²; q²)_n`, and for the
family `-c` it is `∑ (-c q) ^ n q ^ (n (n - 1)) x ^ n / (q²; q²)_n`: the two forms of the
`q`-exponential.
-/

noncomputable section

namespace KnotsQuivers

open PowerSeries

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- The exponent has no constant term. -/
theorem constantCoeff_plethysticSum {σ : Type*} (ψ : ℕ → K →+* K) (q : K)
    (f : (σ →₀ ℕ) → K) : MvPowerSeries.constantCoeff (plethysticSum ψ q f) = 0 := by
  classical
  show plethysticSum ψ q f 0 = 0
  simp [plethysticSum]

omit [CharZero K] in
/-- The exponent can be substituted into the exponential. -/
theorem hasSubst_plethysticSum {σ : Type*} (ψ : ℕ → K →+* K) (q : K) (f : (σ →₀ ℕ) → K) :
    HasSubst (plethysticSum ψ q f) :=
  HasSubst.of_constantCoeff_zero (constantCoeff_plethysticSum ψ q f)

omit [CharZero K] in
/-- The exponent is additive in the family. -/
theorem plethysticSum_add {σ : Type*} (ψ : ℕ → K →+* K) (q : K) (f g : (σ →₀ ℕ) → K) :
    plethysticSum ψ q (f + g) = plethysticSum ψ q f + plethysticSum ψ q g := by
  classical
  funext n
  show _ = plethysticSum ψ q f n + plethysticSum ψ q g n
  simp only [plethysticSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [mul_add, add_div]

/-- The constant coefficient of an exponential of a series without constant term is one. -/
theorem constantCoeff_exp_subst {g : PowerSeries K} (hg : constantCoeff g = 0) :
    constantCoeff ((exp K).subst g) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' (HasSubst.of_constantCoeff_zero' hg),
    finsum_eq_single _ 0]
  · simp
  · intro d hd
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, hg, zero_pow hd, smul_zero]

/-- The derivative of an exponential of a series without constant term. -/
theorem derivative_exp_subst {g : PowerSeries K} (hg : constantCoeff g = 0) :
    d⁄dX K ((exp K).subst g) = (exp K).subst g * d⁄dX K g := by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hg), derivative_exp]

/-- A solution of `F' = F h` with constant term one is unique. -/
theorem eq_of_derivative_eq_mul {F G h : PowerSeries K} (hF : d⁄dX K F = F * h)
    (hG : d⁄dX K G = G * h) (hF0 : constantCoeff F = 1) (hG0 : constantCoeff G = 1) : F = G := by
  have hne : constantCoeff G ≠ 0 := by rw [hG0]; exact one_ne_zero
  have h1 : F * G⁻¹ = 1 := by
    refine derivative.ext ?_ (by simp [hF0, hG0])
    rw [Derivation.leibniz, derivative_inv', hF, hG, derivative_one, smul_eq_mul, smul_eq_mul]
    have : G * G⁻¹ = 1 := PowerSeries.mul_inv_cancel G hne
    linear_combination (F * h * G⁻¹) * (-this)
  have := congrArg (· * G) h1
  simpa [mul_assoc, PowerSeries.inv_mul_cancel G hne] using this

/-- The exponential takes sums to products. -/
theorem exp_subst_add {g h : PowerSeries K} (hg : constantCoeff g = 0)
    (hh : constantCoeff h = 0) :
    (exp K).subst (g + h) = (exp K).subst g * (exp K).subst h := by
  have hgh : constantCoeff (g + h) = 0 := by simp [hg, hh]
  refine eq_of_derivative_eq_mul (derivative_exp_subst hgh) ?_ (constantCoeff_exp_subst hgh)
    (by simp [constantCoeff_exp_subst hg, constantCoeff_exp_subst hh])
  rw [Derivation.leibniz, derivative_exp_subst hg, derivative_exp_subst hh, smul_eq_mul,
    smul_eq_mul, map_add]
  ring

/-- In one variable the plethystic exponential of a sum is the product. -/
theorem plethysticExp_add (ψ : ℕ → K →+* K) (q : K) (hψq : ∀ s, s ≠ 0 → ψ s q = q ^ s)
    (f g : (Unit →₀ ℕ) → K) :
    (plethysticExp ψ q hψq (f + g) : PowerSeries K) =
      (plethysticExp ψ q hψq f : PowerSeries K) * plethysticExp ψ q hψq g := by
  rw [plethysticExp, plethysticExp, plethysticExp, plethysticSum_add]
  exact exp_subst_add (constantCoeff_plethysticSum ψ q f) (constantCoeff_plethysticSum ψ q g)

omit [CharZero K] in
/-- The exponent in one variable, coefficient by coefficient. -/
theorem coeff_plethysticSum (ψ : ℕ → K →+* K) (q : K) (f : (Unit →₀ ℕ) → K) (n : ℕ) :
    coeff n (plethysticSum ψ q f : PowerSeries K) = ∑ s ∈ Finset.Icc 1 n with s ∣ n,
      (s : K)⁻¹ * ψ s (f (Finsupp.single () (n / s))) / ((q ^ s)⁻¹ - q ^ s) := by
  classical
  show plethysticSum ψ q f (Finsupp.single () n) = _
  rw [plethysticSum, Finsupp.degree_single]
  refine Finset.sum_congr ?_ fun s _ => ?_
  · ext s
    simp
  · rw [Finsupp.mapRange_single]

/-- The family that is `c` in degree one and zero in the other degrees. -/
def degreeOneFamily (c : K) : (Unit →₀ ℕ) → K := fun d => if d () = 1 then c else 0

omit [CharZero K] in
/-- The exponent of the family supported in degree one. -/
theorem coeff_plethysticSum_degreeOne (ψ : ℕ → K →+* K) (q c : K) {n : ℕ} (hn : n ≠ 0) :
    coeff n (plethysticSum ψ q (degreeOneFamily c) : PowerSeries K) =
      (n : K)⁻¹ * ψ n c / ((q ^ n)⁻¹ - q ^ n) := by
  rw [coeff_plethysticSum, Finset.sum_eq_single_of_mem n
    (by simp [Nat.one_le_iff_ne_zero, hn])]
  · simp [degreeOneFamily, Nat.div_self (Nat.pos_of_ne_zero hn)]
  · intro s hs hsn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hs
    obtain ⟨⟨hs1, hs2⟩, k, hk⟩ := hs
    have hk1 : n / s ≠ 1 := fun h => hsn <| by
      rw [hk, Nat.mul_div_cancel_left _ (by omega)] at h
      rw [hk, h, mul_one]
    simp [degreeOneFamily, hk1]

/-- The series `-∑ u ^ n x ^ n / n`, the logarithm of `1 - u x`. -/
def logOneSub (u : K) : PowerSeries K := mk fun n => -(u ^ n / n)

/-- The exponential of the logarithm of `1 - u x`. -/
theorem exp_subst_logOneSub (u : K) : (exp K).subst (logOneSub u) = 1 - C u * X := by
  have h0 : constantCoeff (logOneSub u) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp [logOneSub]
  refine eq_of_derivative_eq_mul (derivative_exp_subst h0) ?_ (constantCoeff_exp_subst h0)
    (by simp)
  ext n
  have hd : ∀ m, coeff m (d⁄dX K (logOneSub u)) = -u ^ (m + 1) := fun m => by
    rw [coeff_derivative, logOneSub, coeff_mk]
    have : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [show ((m : K) + 1) = ((m + 1 : ℕ) : K) by simp]
    field_simp
  rw [sub_mul, one_mul, map_sub (coeff n), mul_assoc, coeff_C_mul, hd, coeff_derivative]
  rcases n with _ | m
  · simp
  · rw [coeff_succ_X_mul, hd]
    simp
    ring

variable {ψ : ℕ → K →+* K} {q c : K} (hψq : ∀ s, s ≠ 0 → ψ s q = q ^ s)

/-- Rescaling by `q²` multiplies the exponential by that of `± logOneSub (c q)`. -/
theorem rescale_plethysticExp_degreeOne (hψ : ∀ n, n ≠ 0 → ψ n c = c ^ n)
    (hq : ∀ n, n ≠ 0 → q ^ n ≠ 1) (hq0 : q ≠ 0) :
    rescale (q ^ 2) (plethysticExp ψ q hψq (degreeOneFamily c) : PowerSeries K) =
        plethysticExp ψ q hψq (degreeOneFamily c) * (1 - C (c * q) * X) ∧
      rescale (q ^ 2) (plethysticExp ψ q hψq (degreeOneFamily (-c)) : PowerSeries K) *
          (1 - C (c * q) * X) =
        plethysticExp ψ q hψq (degreeOneFamily (-c)) := by
  set g : PowerSeries K := plethysticSum ψ q (degreeOneFamily c) with hgdef
  set g' : PowerSeries K := plethysticSum ψ q (degreeOneFamily (-c)) with hgdef'
  have hg : constantCoeff g = 0 := constantCoeff_plethysticSum ψ q _
  have hg' : constantCoeff g' = 0 := constantCoeff_plethysticSum ψ q _
  have hl : constantCoeff (logOneSub (c * q)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp [logOneSub]
  have key : rescale (q ^ 2) g = g + logOneSub (c * q) := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hg, hl, coeff_zero_eq_constantCoeff_apply]
    rw [map_add, coeff_rescale, hgdef, coeff_plethysticSum_degreeOne ψ q c hn, hψ n hn,
      logOneSub, coeff_mk, mul_pow]
    have h2 : q ^ n * q ^ n ≠ 1 := by
      rw [← pow_add]; exact hq _ (by omega)
    have hd : (q ^ n)⁻¹ - q ^ n ≠ 0 := fun h => by
      rw [sub_eq_zero] at h
      refine h2 ?_
      nth_rw 1 [← h]
      exact inv_mul_cancel₀ (pow_ne_zero n hq0)
    have hqn := pow_ne_zero n hq0
    have hd' : 1 - q ^ n * q ^ n ≠ 0 := sub_ne_zero.2 (Ne.symm h2)
    have hd'' : 1 - (q ^ n) ^ 2 ≠ 0 := by rwa [pow_two]
    rw [← pow_mul, mul_comm 2 n, pow_mul]
    generalize q ^ n = Q at hd hd' hd'' hqn ⊢
    field_simp
    ring
  have key' : g' = -g := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hg, hg', coeff_zero_eq_constantCoeff_apply]
    rw [map_neg, hgdef, hgdef', coeff_plethysticSum_degreeOne ψ q c hn,
      coeff_plethysticSum_degreeOne ψ q (-c) hn, map_neg]
    ring
  have hres : ∀ f : PowerSeries K, constantCoeff f = 0 →
      rescale (q ^ 2) ((exp K).subst f) = (exp K).subst (rescale (q ^ 2) f) := fun f hf => by
    rw [rescale_eq_subst, rescale_eq_subst]
    exact subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hf) (HasSubst.smul_X' _) _
  rw [plethysticExp, plethysticExp, ← hgdef, ← hgdef', ← exp_subst_logOneSub]
  refine ⟨?_, ?_⟩
  · exact (hres g hg).trans (key ▸ exp_subst_add hg hl)
  · have hrg : constantCoeff (rescale (q ^ 2) g') = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply,
        hg', mul_zero]
    refine (congrArg (· * _) (hres g' hg')).trans ?_
    rw [← exp_subst_add hrg hl]
    congr 1
    rw [key', map_neg, key]
    ring

/-- **The plethystic exponential of `c` in degree one.** -/
theorem coeff_plethysticExp_degreeOne (hψ : ∀ n, n ≠ 0 → ψ n c = c ^ n)
    (hq : ∀ n, n ≠ 0 → q ^ n ≠ 1) (hq0 : q ≠ 0) (n : ℕ) :
    coeff n (plethysticExp ψ q hψq (degreeOneFamily c) : PowerSeries K) =
      (c * q) ^ n / ∏ i ∈ Finset.Icc 1 n, (1 - (q ^ 2) ^ i) := by
  induction n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, plethysticExp]
    simpa using constantCoeff_exp_subst (constantCoeff_plethysticSum ψ q (degreeOneFamily c))
  | succ n ih =>
    have h := congrArg (coeff (n + 1)) (rescale_plethysticExp_degreeOne hψq hψ hq hq0).1
    rw [coeff_rescale, mul_sub, mul_one, map_sub, ← mul_assoc, mul_comm _ X, coeff_succ_X_mul,
      coeff_mul_C, ih] at h
    have hd : 1 - (q ^ 2) ^ (n + 1) ≠ 0 := sub_ne_zero.2 fun h' => by
      rw [← pow_mul] at h'
      exact hq _ (by omega) h'.symm
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), eq_div_iff (mul_ne_zero ?_ hd)]
    · have hP : ∏ i ∈ Finset.Icc 1 n, (1 - (q ^ 2) ^ i) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2 fun h' => by
          rw [← pow_mul] at h'
          exact hq _ (by simp only [Finset.mem_Icc] at hi; omega) h'.symm
      field_simp at h
      linear_combination -h
    · exact Finset.prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2 fun h' => by
        rw [← pow_mul] at h'
        exact hq _ (by simp only [Finset.mem_Icc] at hi; omega) h'.symm

/-- **The plethystic exponential of `-c` in degree one.** -/
theorem coeff_plethysticExp_degreeOne_neg (hψ : ∀ n, n ≠ 0 → ψ n c = c ^ n)
    (hq : ∀ n, n ≠ 0 → q ^ n ≠ 1) (hq0 : q ≠ 0) (n : ℕ) :
    coeff n (plethysticExp ψ q hψq (degreeOneFamily (-c)) : PowerSeries K) =
      (-(c * q)) ^ n * q ^ (n * (n - 1)) / ∏ i ∈ Finset.Icc 1 n, (1 - (q ^ 2) ^ i) := by
  induction n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, plethysticExp]
    simpa using constantCoeff_exp_subst (constantCoeff_plethysticSum ψ q (degreeOneFamily (-c)))
  | succ n ih =>
    have h := congrArg (coeff (n + 1)) (rescale_plethysticExp_degreeOne hψq hψ hq hq0).2
    rw [mul_sub, mul_one, map_sub, ← mul_assoc, mul_comm _ X, coeff_succ_X_mul,
      coeff_mul_C, coeff_rescale, coeff_rescale, ih] at h
    have hd : 1 - (q ^ 2) ^ (n + 1) ≠ 0 := sub_ne_zero.2 fun h' => by
      rw [← pow_mul] at h'
      exact hq _ (by omega) h'.symm
    have hP : ∏ i ∈ Finset.Icc 1 n, (1 - (q ^ 2) ^ i) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2 fun h' => by
        rw [← pow_mul] at h'
        exact hq _ (by simp only [Finset.mem_Icc] at hi; omega) h'.symm
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), eq_div_iff (mul_ne_zero hP hd)]
    have he : q ^ ((n + 1) * (n + 1 - 1)) = q ^ (n * (n - 1)) * (q ^ 2) ^ n := by
      rw [← pow_mul, ← pow_add]
      rcases n with _ | m
      · rfl
      · congr 1; simp; ring
    rw [he, pow_succ (-(c * q))]
    generalize ∏ i ∈ Finset.Icc 1 n, (1 - (q ^ 2) ^ i) = P at h hP ⊢
    generalize q ^ (n * (n - 1)) = Q at h ⊢
    field_simp at h
    linear_combination -h

end KnotsQuivers
