/-
The linearised gauge fixing operator at a form with small `L⁴` norm.
-/
import Canon.Lemmas.Gauge.Uhlenbeck.Operators
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The linearised gauge fixing operator

For a form `a` the linearisation of Coulomb gauge fixing is `ξ ↦ ξ + K ξ` with
`K ξ = Δ⁻¹ d⋆ [a, ξ]` (`Gauge.Uhlenbeck.Wiener.linearPart`).  If `K` halves the `L²_1` norm,
which is the case for a small `L⁴` norm of `a`, then every `ξ` of weight one is bounded by
`ξ + θ K ξ` with a constant depending on the norm of `a` alone: `K` gains one derivative, which
leads from `L²_1` through `L²_2` and the masses of weight `-1` and `0` to the mass of weight one.
By the continuity method `1 + K` is invertible on the functions of mean zero with values in the
Lie algebra.

## Main results

* `Gauge.Uhlenbeck.Wiener.exists_le_norm_add_smul_linearPart`: the a priori bound.
* `ContinuousLinearMap.exists_rightInverse_of_forall_le_norm_add_smul`: the continuity method.
* `Gauge.Uhlenbeck.Wiener.exists_solve_linearPart`: solvability with a uniform bound.
-/

open scoped ENNReal NNReal

noncomputable section

/-- **The continuity method.**  If `‖x‖ ≤ C ‖x + θ K x‖` for all `θ ∈ [0, 1]` then `1 + K` has a
right inverse of norm at most `C`. -/
theorem ContinuousLinearMap.exists_rightInverse_of_forall_le_norm_add_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (K : E →L[ℝ] E) {C : ℝ}
    (hC : 0 < C) (h : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ x, ‖x‖ ≤ C * ‖x + θ • K x‖) :
    ∃ S : E →L[ℝ] E, (∀ y, S y + K (S y) = y) ∧ ∀ y, ‖S y‖ ≤ C * ‖y‖ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (C * ‖K‖)
  have hN0 : (0 : ℝ) < N + 1 := by positivity
  have key : ∀ k : ℕ, k ≤ N + 1 → IsUnit ((1 : E →L[ℝ] E) + ((k : ℝ) / (N + 1)) • K) := by
    intro k
    induction k with
    | zero => intro; simp
    | succ k ih =>
      intro hk
      obtain ⟨u, hu⟩ := ih (Nat.le_of_succ_le hk)
      have hθ : ((k : ℝ) / (N + 1)) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN0).2 (by exact_mod_cast Nat.le_of_succ_le hk)⟩
      have hinv : ‖(↑u⁻¹ : E →L[ℝ] E)‖ ≤ C := by
        refine ContinuousLinearMap.opNorm_le_bound _ hC.le fun y => ?_
        have hy : (↑u : E →L[ℝ] E) ((↑u⁻¹ : E →L[ℝ] E) y) = y := by
          rw [← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
        calc ‖(↑u⁻¹ : E →L[ℝ] E) y‖
            ≤ C * ‖(↑u⁻¹ : E →L[ℝ] E) y + ((k : ℝ) / (N + 1)) • K ((↑u⁻¹ : E →L[ℝ] E) y)‖ :=
              h _ hθ _
          _ = C * ‖(↑u : E →L[ℝ] E) ((↑u⁻¹ : E →L[ℝ] E) y)‖ := by rw [hu]; simp
          _ = C * ‖y‖ := by rw [hy]
      have hsmall : ‖-((↑u⁻¹ : E →L[ℝ] E) * ((1 / (N + 1 : ℝ)) • K))‖ < 1 := by
        rw [norm_neg]
        refine (norm_mul_le _ _).trans_lt ?_
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        calc ‖(↑u⁻¹ : E →L[ℝ] E)‖ * (1 / (N + 1) * ‖K‖) ≤ C * (1 / (N + 1) * ‖K‖) := by gcongr
          _ = C * ‖K‖ / (N + 1) := by ring
          _ < 1 := by rw [div_lt_one hN0]; linarith
      have heq : (1 : E →L[ℝ] E) + (((k + 1 : ℕ) : ℝ) / (N + 1)) • K =
          ↑u * (1 - -((↑u⁻¹ : E →L[ℝ] E) * ((1 / (N + 1 : ℝ)) • K))) := by
        rw [sub_neg_eq_add, mul_add, mul_one, Units.mul_inv_cancel_left, hu, add_assoc, ← add_smul]
        push_cast
        ring_nf
      rw [heq]
      exact u.isUnit.mul (Units.oneSub _ hsmall).isUnit
  obtain ⟨u, hu⟩ := key (N + 1) le_rfl
  have hone : (((N + 1 : ℕ) : ℝ) / (N + 1)) = 1 := by push_cast; exact div_self hN0.ne'
  rw [hone, one_smul] at hu
  have hy : ∀ y, (↑u⁻¹ : E →L[ℝ] E) y + K ((↑u⁻¹ : E →L[ℝ] E) y) = y := fun y => by
    have : (↑u : E →L[ℝ] E) ((↑u⁻¹ : E →L[ℝ] E) y) = y := by
      rw [← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
    simpa [hu] using this
  refine ⟨↑u⁻¹, hy, fun y => ?_⟩
  have := h 1 ⟨zero_le_one, le_rfl⟩ ((↑u⁻¹ : E →L[ℝ] E) y)
  rwa [one_smul, hy] at this

namespace Gauge.Uhlenbeck.Wiener

variable {𝔹 : Type*} [CStarAlgebra 𝔹]

/-- The bracket with a fixed element. -/
def ad {s : ℕ} (a : Wiener 𝔹 s) : Wiener 𝔹 s →L[ℂ] Wiener 𝔹 s :=
  ContinuousLinearMap.mul ℂ (Wiener 𝔹 s) a - (ContinuousLinearMap.mul ℂ (Wiener 𝔹 s)).flip a

theorem ad_apply {s : ℕ} (a ξ : Wiener 𝔹 s) : ad a ξ = a * ξ - ξ * a := by
  simp [ad]

/-- The map `ξ ↦ Δ⁻¹ d⋆ [a, ξ]` on functions of weight one. -/
def linearPart (a : Fin 4 → Wiener 𝔹 1) : Wiener 𝔹 1 →L[ℂ] Wiener 𝔹 1 :=
  (invDiv (s := 0)).comp (ContinuousLinearMap.pi fun i => (incl (s := 0)).comp (ad (a i)))

theorem linearPart_apply (a : Fin 4 → Wiener 𝔹 1) (ξ : Wiener 𝔹 1) :
    linearPart a ξ = invDiv (fun i => incl (a i * ξ - ξ * a i)) := by
  simp only [linearPart, ContinuousLinearMap.comp_apply, ← ad_apply]
  rfl

/-- The coefficients of `Δ⁻¹ d⋆ [a, ξ]`. -/
theorem coef_linearPart (a : Fin 4 → Wiener 𝔹 1) (ξ : Wiener 𝔹 1) :
    coef (linearPart a ξ) = ∑ i, (fun n => invDivSymbol i n • (conv (coef (a i)) (coef ξ) -
      conv (coef ξ) (coef (a i))) n) := by
  rw [linearPart_apply, coef_invDiv]
  funext n
  simp only [coef_incl, coef_sub, coef_mul, Finset.sum_apply, Pi.sub_apply]

/-- The mass of a finite sum is at most the sum of the masses. -/
theorem mass_sum_le {ι : Type*} (t : Finset ι) (z : ℤ) (f : ι → (Fin 4 → ℤ) → 𝔹) :
    mass z (∑ i ∈ t, f i) ≤ ∑ i ∈ t, mass z (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [mass]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (mass_add_le z _ _).trans (add_le_add le_rfl ih)

/-- The mass of a difference is at most the sum of the masses. -/
theorem mass_sub_le (z : ℤ) (f g : (Fin 4 → ℤ) → 𝔹) : mass z (f - g) ≤ mass z f + mass z g := by
  rw [sub_eq_add_neg]
  refine (mass_add_le z f (-g)).trans (le_of_eq ?_)
  simp [mass]

/-- The sum of squares of a difference. -/
theorem sqMass_sub_le (k : ℕ) (f g : (Fin 4 → ℤ) → 𝔹) :
    sqMass k (f - g) ≤ 2 * (sqMass k f + sqMass k g) := by
  rw [sub_eq_add_neg]
  refine (sqMass_add_le k f (-g)).trans (le_of_eq ?_)
  simp [sqMass]

/-- The sum of squares of a sum of four families. -/
theorem sqMass_sum_fin_four_le (k : ℕ) (f : Fin 4 → (Fin 4 → ℤ) → 𝔹) :
    sqMass k (∑ i, f i) ≤ 8 * ∑ i, sqMass k (f i) := by
  simp only [Fin.sum_univ_four]
  refine (sqMass_add_le k _ _).trans ((mul_le_mul' le_rfl (add_le_add
    ((sqMass_add_le k _ _).trans (mul_le_mul' le_rfl (add_le_add (sqMass_add_le k _ _) le_rfl)))
      le_rfl)).trans ?_)
  have h : ∀ a b c d : ℝ≥0∞, 2 * (2 * (2 * (a + b) + c) + d) ≤ 8 * (a + b + c + d) := by
    intro a b c d
    have hc : (4 : ℝ≥0∞) * c ≤ 8 * c := mul_le_mul' (by norm_num) le_rfl
    have hd : (2 : ℝ≥0∞) * d ≤ 8 * d := mul_le_mul' (by norm_num) le_rfl
    calc 2 * (2 * (2 * (a + b) + c) + d) = 8 * (a + b) + 4 * c + 2 * d := by ring
      _ ≤ 8 * (a + b) + 8 * c + 8 * d := by gcongr
      _ = _ := by ring
  exact h _ _ _ _

variable {a : Fin 4 → Wiener 𝔹 1}

/-- `K` carries the mass of weight `q` to that of weight `z + 1`, for compatible weights. -/
theorem mass_linearPart_le {z q : ℤ} (h : ∀ m n, wt (m + n) ^ z ≤ wt m ^ (1 : ℤ) * wt n ^ q)
    (ξ : Wiener 𝔹 1) :
    mass (z + 1) (coef (linearPart a ξ)) ≤ 2 * (∑ i, ‖a i‖ₑ) * mass q (coef ξ) := by
  have h' : ∀ m n, wt (m + n) ^ z ≤ wt m ^ q * wt n ^ (1 : ℤ) := fun m n => by
    rw [add_comm m n, mul_comm]
    exact h n m
  rw [coef_linearPart]
  refine (mass_sum_le _ _ _).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (mass_smul_le (C := 1) (z := z) (fun n => ?_) _).trans ?_
  · rw [one_mul, zpow_add_one₀ (wt_ne_zero n), mul_assoc]
    exact mul_le_of_le_one_right zero_le (wt_mul_nnnorm_invDivSymbol_le i n)
  · rw [ENNReal.coe_one, one_mul, enorm_eq_mass, Nat.cast_one]
    refine (mass_sub_le _ _ _).trans ((add_le_add (mass_conv_le h _ _) (mass_conv_le h' _ _)).trans
      (le_of_eq ?_))
    ring

/-- `K` carries `L²_1` to `L²_2`. -/
theorem sqMass_two_linearPart_le (ξ : Wiener 𝔹 1) :
    sqMass 2 (coef (linearPart a ξ)) ≤ 32 * (∑ i, ‖a i‖ₑ ^ 2) * sqMass 1 (coef ξ) := by
  rw [coef_linearPart]
  refine (sqMass_sum_fin_four_le 2 _).trans ?_
  rw [show (32 : ℝ≥0∞) = 8 * 4 by norm_num, mul_assoc 8, mul_assoc 8]
  gcongr
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (sqMass_smul_le (C := 1) (k := 1) (fun n => ?_) _).trans ?_
  · rw [one_mul, pow_one, pow_two, mul_assoc]
    exact mul_le_of_le_one_right zero_le (wt_mul_nnnorm_invDivSymbol_le i n)
  · rw [ENNReal.coe_one, one_pow, one_mul, enorm_eq_mass]
    refine (sqMass_sub_le _ _ _).trans ((mul_le_mul' le_rfl
      (add_le_add (sqMass_conv_le 1 _ _) (sqMass_conv_le' 1 _ _))).trans (le_of_eq ?_))
    ring

/-- The mass of a scalar multiple by a scalar of modulus at most one. -/
theorem mass_const_smul_le (z : ℤ) {θ : ℂ} (hθ : ‖θ‖ ≤ 1) (f : (Fin 4 → ℤ) → 𝔹) :
    mass z (θ • f) ≤ mass z f := by
  refine ENNReal.tsum_le_tsum fun n => mul_le_mul' le_rfl ?_
  rw [Pi.smul_apply, enorm_smul]
  refine mul_le_of_le_one_left zero_le ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 hθ

/-- The sum of squares of a scalar multiple by a scalar of modulus at most one. -/
theorem sqMass_const_smul_le (k : ℕ) {θ : ℂ} (hθ : ‖θ‖ ≤ 1) (f : (Fin 4 → ℤ) → 𝔹) :
    sqMass k (θ • f) ≤ sqMass k f := by
  refine ENNReal.tsum_le_tsum fun n => pow_le_pow_left' (mul_le_mul' le_rfl ?_) 2
  rw [Pi.smul_apply, enorm_smul]
  refine mul_le_of_le_one_left zero_le ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 hθ

/-- The square root bound for extended nonnegative numbers. -/
theorem le_add_one_of_sq_le {x y : ℝ≥0∞} (h : x ^ 2 ≤ y) : x ≤ y + 1 := by
  rcases le_total x 1 with h1 | h1
  · exact h1.trans le_add_self
  · exact ((le_mul_of_one_le_left zero_le h1).trans_eq (sq x).symm).trans (h.trans le_self_add)

/-- The a priori bound at norm at most one, before scaling. -/
theorem exists_norm_le_of_norm_add_smul_le_one (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : Fin 4 → Wiener 𝔹 1, (∀ i, ‖a i‖ ≤ M) →
      (∀ ξ, 4 * sqMass 1 (coef (linearPart a ξ)) ≤ sqMass 1 (coef ξ)) →
      ∀ θ : ℂ, ‖θ‖ ≤ 1 → ∀ ξ, ‖ξ + θ • linearPart a ξ‖ ≤ 1 → ‖ξ‖ ≤ C := by
  set m : ℝ≥0∞ := ENNReal.ofReal M with hm
  set S : ℝ≥0∞ := ∑' n : Fin 4 → ℤ, (↑(wt n ^ (2 * ((-1 : ℤ) - 2))) : ℝ≥0∞) with hS
  set Q : ℝ≥0∞ := 1 + (S * (32 * (4 * m ^ 2) * 4) + 1) with hQ
  set B : ℝ≥0∞ := 1 + 2 * (4 * m) * (1 + 2 * (4 * m) * Q) with hB
  have hSt : S ≠ ⊤ := tsum_wt_zpow_ne_top (by norm_num)
  have hQt : Q ≠ ⊤ := by finiteness
  have hBt : B ≠ ⊤ := by finiteness
  refine ⟨B.toReal + 1, by positivity, fun a ha hK θ hθ ξ hg => ?_⟩
  set g := ξ + θ • linearPart a ξ with hgdef
  have hge : ‖g‖ₑ ≤ 1 := by rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.2 hg
  have hξ : coef ξ = coef g - θ • coef (linearPart a ξ) := by
    rw [hgdef, coef_add, coef_smul, add_sub_cancel_right]
  have ham : ∀ i, ‖a i‖ₑ ≤ m := fun i => by
    rw [hm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (ha i)
  have hsum : ∑ i, ‖a i‖ₑ ≤ 4 * m := by
    calc ∑ i, ‖a i‖ₑ ≤ ∑ _i : Fin 4, m := Finset.sum_le_sum fun i _ => ham i
      _ = 4 * m := by simp
  have hsum2 : ∑ i, ‖a i‖ₑ ^ 2 ≤ 4 * m ^ 2 := by
    calc ∑ i, ‖a i‖ₑ ^ 2 ≤ ∑ _i : Fin 4, m ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left' (ham i) 2
      _ = 4 * m ^ 2 := by simp
  have hmass : ∀ z : ℤ, z ≤ 1 → mass z (coef g) ≤ 1 := fun z hz => by
    refine le_trans ?_ hge
    rw [enorm_eq_mass]
    refine ENNReal.tsum_le_tsum fun n => mul_le_mul' ?_ le_rfl
    exact_mod_cast zpow_le_zpow_right₀ (one_le_wt n) hz
  -- the bound in `L²_1`
  have h1 : sqMass 1 (coef ξ) ≤ 4 := by
    have hfin : sqMass 1 (coef ξ) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.pow_ne_top (by exact_mod_cast mass_coef_ne_top ξ))
        (sqMass_le_sq_mass 1 _)
    have hgq : sqMass 1 (coef g) ≤ 1 :=
      (sqMass_le_sq_mass 1 _).trans (pow_le_one' (hmass _ le_rfl) 2)
    have hmain : sqMass 1 (coef ξ) + sqMass 1 (coef ξ) ≤ 4 + sqMass 1 (coef ξ) := by
      calc sqMass 1 (coef ξ) + sqMass 1 (coef ξ) = 2 * sqMass 1 (coef ξ) := (two_mul _).symm
        _ ≤ 2 * (2 * (sqMass 1 (coef g) + sqMass 1 (coef (linearPart a ξ)))) := by
            refine mul_le_mul' le_rfl ?_
            rw [hξ]
            exact (sqMass_sub_le 1 _ _).trans (mul_le_mul' le_rfl
              (add_le_add le_rfl (sqMass_const_smul_le 1 hθ _)))
        _ = 4 * sqMass 1 (coef g) + 4 * sqMass 1 (coef (linearPart a ξ)) := by ring
        _ ≤ 4 + sqMass 1 (coef ξ) := add_le_add (mul_le_of_le_one_right' hgq) (hK ξ)
    exact (ENNReal.add_le_add_iff_right hfin).1 hmain
  have hstep : ∀ z : ℤ, z ≤ 1 → ∀ B : ℝ≥0∞, mass z (coef (linearPart a ξ)) ≤ B →
      mass z (coef ξ) ≤ 1 + B := by
    intro z hz B hBd
    rw [hξ]
    exact (mass_sub_le z _ _).trans (add_le_add (hmass z hz) ((mass_const_smul_le z hθ _).trans hBd))
  -- the mass of weight `-1`
  have h2 : mass (-1) (coef ξ) ≤ Q := by
    refine hstep (-1) (by norm_num) _ (le_add_one_of_sq_le ?_)
    refine (sq_mass_le_mul_sqMass (-1) 2 _).trans (mul_le_mul' le_rfl ?_)
    exact (sqMass_two_linearPart_le ξ).trans (mul_le_mul' (mul_le_mul' le_rfl hsum2) h1)
  -- the mass of weight `0`
  have h3 : mass 0 (coef ξ) ≤ 1 + 2 * (4 * m) * Q := by
    refine hstep 0 zero_le_one _ ?_
    exact (mass_linearPart_le (z := -1) (q := -1) wt_inv_add_le ξ).trans
      (mul_le_mul' (mul_le_mul' le_rfl hsum) h2)
  -- the mass of weight one
  have h4 : mass 1 (coef ξ) ≤ B := by
    refine hstep 1 le_rfl _ ?_
    refine (mass_linearPart_le (z := 0) (q := 0) (fun m n => ?_) ξ).trans
      (mul_le_mul' (mul_le_mul' le_rfl hsum) h3)
    simp only [zpow_zero, zpow_one, mul_one]
    exact one_le_wt m
  refine norm_le_of_mass_le (by positivity) (le_trans h4 ?_)
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hBt]
  exact le_self_add

/-- **The a priori bound for the linearised operator.** -/
theorem exists_le_norm_add_smul_linearPart (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : Fin 4 → Wiener 𝔹 1, (∀ i, ‖a i‖ ≤ M) →
      (∀ ξ, 4 * sqMass 1 (coef (linearPart a ξ)) ≤ sqMass 1 (coef ξ)) →
      ∀ θ : ℂ, ‖θ‖ ≤ 1 → ∀ ξ, ‖ξ‖ ≤ C * ‖ξ + θ • linearPart a ξ‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_le_of_norm_add_smul_le_one (𝔹 := 𝔹) M
  refine ⟨C, hC, fun a ha hK θ hθ ξ => le_of_forall_pos_le_add fun ε hε => ?_⟩
  set g := ξ + θ • linearPart a ξ with hg
  set r : ℝ := ‖g‖ + ε / C with hr
  have hr0 : 0 < r := by positivity
  have hrC : ‖((r⁻¹ : ℝ) : ℂ)‖ = r⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hle := h a ha hK θ hθ (((r⁻¹ : ℝ) : ℂ) • ξ) ?_
  · rw [norm_smul, hrC, inv_mul_le_iff₀ hr0] at hle
    calc ‖ξ‖ ≤ r * C := hle
      _ = C * ‖g‖ + ε := by rw [hr]; field_simp
  · rw [map_smul, smul_comm θ, ← smul_add, ← hg, norm_smul, hrC, inv_mul_le_one₀ hr0]
    exact le_add_of_nonneg_right (by positivity)

variable (𝔤 : Submodule ℝ 𝔹)

/-- The functions of weight one and mean zero with values in a real subspace. -/
def fibre : Submodule ℝ (Wiener 𝔹 1) where
  carrier := {ξ | (∀ x, eval x ξ ∈ 𝔤) ∧ coef ξ 0 = 0}
  add_mem' := fun {f g} hf hg =>
    ⟨fun x => by rw [map_add]; exact 𝔤.add_mem (hf.1 x) (hg.1 x),
      by simp [coef_add, hf.2, hg.2]⟩
  zero_mem' := ⟨fun x => by simp, by simp⟩
  smul_mem' := fun c f hf =>
    ⟨fun x => by rw [← Complex.coe_smul, map_smul, Complex.coe_smul]; exact 𝔤.smul_mem c (hf.1 x),
      by rw [← Complex.coe_smul, coef_smul, Pi.smul_apply, hf.2, smul_zero]⟩

theorem mem_fibre {𝔤 : Submodule ℝ 𝔹} {ξ : Wiener 𝔹 1} :
    ξ ∈ fibre 𝔤 ↔ (∀ x, eval x ξ ∈ 𝔤) ∧ coef ξ 0 = 0 :=
  Iff.rfl

/-- The zeroth coefficient as a continuous linear map. -/
def coefZero : Wiener 𝔹 1 →L[ℂ] 𝔹 :=
  LinearMap.mkContinuous
    { toFun := fun f => coef f 0
      map_add' := fun f g => by simp
      map_smul' := fun c f => by simp } 1 fun f => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
    rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg f), ofReal_norm, ofReal_norm, enorm_eq_mass]
    refine le_trans ?_ (ENNReal.le_tsum 0)
    exact le_mul_of_one_le_left zero_le (by simp [wt])

variable [FiniteDimensional ℂ 𝔹]

/-- The space `fibre 𝔤` is closed. -/
theorem isClosed_fibre : IsClosed (fibre 𝔤 : Set (Wiener 𝔹 1)) := by
  have : FiniteDimensional ℝ 𝔹 := Module.Finite.trans ℂ 𝔹
  have h : (fibre 𝔤 : Set (Wiener 𝔹 1)) =
      (⋂ x, (fun f : Wiener 𝔹 1 => eval x f) ⁻¹' (𝔤 : Set 𝔹)) ∩ {f | coefZero f = 0} := by
    ext f
    simp only [SetLike.mem_coe, mem_fibre, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    rfl
  rw [h]
  exact (isClosed_iInter fun x => (Submodule.closed_of_finiteDimensional 𝔤).preimage
    (eval x).continuous).inter (isClosed_eq coefZero.continuous continuous_const)

/-- The conjugation symmetry of the symbol of the inverse divergence. -/
theorem invDivSymbol_neg (i : Fin 4) (n : Fin 4 → ℤ) :
    invDivSymbol i (-n) = starRingEnd ℂ (invDivSymbol i n) := by
  simp only [invDivSymbol, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Pi.neg_apply,
    Int.cast_neg, neg_sq, neg_div]
  push_cast
  ring

/-- `Δ⁻¹ d⋆` of a form with values in a real subspace has values in it, and mean zero. -/
theorem invDiv_mem_fibre {F : Fin 4 → Wiener 𝔹 0} (hF : ∀ i x, eval x (F i) ∈ 𝔤) :
    invDiv F ∈ fibre 𝔤 := by
  refine ⟨fun x => ?_, coef_invDiv_zero F⟩
  simp only [invDiv, sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    map_sum]
  exact 𝔤.sum_mem fun i _ => eval_multiplier_mem _ (invDivSymbol_neg i) (hF i) x

variable {G : Submonoid 𝔹}

/-- **Solvability of the linearised equation with a uniform bound.** -/
theorem exists_solve_linearPart (hG : GaugeGroup G 𝔤) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : Fin 4 → Wiener 𝔹 1, (∀ i, ‖a i‖ ≤ M) → (∀ i x, eval x (a i) ∈ 𝔤) →
      (∀ ξ, 4 * sqMass 1 (coef (linearPart a ξ)) ≤ sqMass 1 (coef ξ)) →
      ∃ S : fibre 𝔤 →L[ℝ] fibre 𝔤, (∀ y : fibre 𝔤,
        (S y : Wiener 𝔹 1) + linearPart a (S y : Wiener 𝔹 1) = (y : Wiener 𝔹 1)) ∧
        ∀ y, ‖S y‖ ≤ C * ‖y‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_le_norm_add_smul_linearPart (𝔹 := 𝔹) M
  refine ⟨C, hC, fun a ha hag hK => ?_⟩
  have : CompleteSpace (fibre 𝔤) := (isClosed_fibre 𝔤).completeSpace_coe
  have hmem : ∀ ξ : fibre 𝔤, linearPart a (ξ : Wiener 𝔹 1) ∈ fibre 𝔤 := fun ξ => by
    rw [linearPart_apply]
    refine invDiv_mem_fibre 𝔤 fun i x => ?_
    rw [eval_incl, map_sub, eval_mul, eval_mul]
    exact hG.bracket_mem ((mem_fibre.1 ξ.2).1 x) (hag i x)
  let K : fibre 𝔤 →L[ℝ] fibre 𝔤 :=
    (((linearPart a).restrictScalars ℝ).comp (fibre 𝔤).subtypeL).codRestrict _ hmem
  obtain ⟨S, hS, hSn⟩ := K.exists_rightInverse_of_forall_le_norm_add_smul hC (fun θ hθ x => by
    have h := hbound a ha hK (θ : ℂ) (by
      rw [Complex.norm_real, Real.norm_of_nonneg hθ.1]; exact hθ.2) (x : Wiener 𝔹 1)
    rw [Complex.coe_smul] at h
    exact h)
  exact ⟨S, fun y => congrArg Subtype.val (hS y), hSn⟩

end Gauge.Uhlenbeck.Wiener
