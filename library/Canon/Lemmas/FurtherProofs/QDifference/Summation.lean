import Canon.Lemmas.FurtherProofs.QDifference.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Tame sequences and first-order equations

A sequence over an ultrametric field is tame if it approaches the product of a monomial
`θ ^ (x * m ^ 2) * τ ^ m` and a nonzero exponential sequence.  The sums of a tame sequence are tame,
so the solutions of inhomogeneous linear equations of first order are tame as well.

## Main definitions

* `FurtherProofs.QDifference.growth`, `FurtherProofs.QDifference.growthRatio`: the monomials and
  their quotients.
* `FurtherProofs.QDifference.IsTame`: tame sequences.

## Main results

* `FurtherProofs.QDifference.IsTame.of_sub`
* `FurtherProofs.QDifference.isTame_of_firstOrder`
-/

open Polynomial Filter Topology Finset

namespace FurtherProofs.QDifference

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

section Comparison

/-- If the differences of a sequence are small compared with a sequence `ρ` of decreasing norm,
then the sequence differs from a constant by a sequence that is small compared with `ρ`. -/
theorem exists_tendsto_sub_div [CompleteSpace K] {ρ u : ℕ → K} (h0 : ∀ m, ρ m ≠ 0)
    (hρ : ∀ᶠ m in atTop, ‖ρ (m + 1)‖ ≤ ‖ρ m‖)
    (hu : Tendsto (fun m => (u (m + 1) - u m) / ρ m) atTop (𝓝 0)) :
    ∃ c, Tendsto (fun m => (u m - c) / ρ m) atTop (𝓝 0) := by
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hρ
  have hmono : ∀ m k, m₀ ≤ m → m ≤ k → ‖ρ k‖ ≤ ‖ρ m‖ := fun m k hm hk =>
    Nat.le_induction (P := fun k _ => ‖ρ k‖ ≤ ‖ρ m‖) le_rfl
      (fun k hk ih => (hm₀ k (by omega)).trans ih) k hk
  have hbd : ∀ ε > 0, ∃ m₁, ∀ m k, m₁ ≤ m → m ≤ k → ‖u k - u m‖ ≤ ε * ‖ρ m‖ := by
    intro ε hε
    obtain ⟨m₁, hm₁⟩ := eventually_atTop.1
      ((tendsto_zero_iff_norm_tendsto_zero.1 hu).eventually_le_const hε)
    refine ⟨max m₀ m₁, fun m k hm hk => ?_⟩
    induction k, hk using Nat.le_induction with
    | base => simpa using mul_nonneg hε.le (norm_nonneg _)
    | succ k hk ih =>
      rw [← sub_add_sub_cancel (u (k + 1)) (u k) (u m)]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
      have h1 := hm₁ k (by omega)
      rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (h0 k))] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hmono m k (by omega) hk) hε.le)
  have hc : CauchySeq u := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    have hpos : 0 < ‖ρ m₀‖ := norm_pos_iff.2 (h0 m₀)
    obtain ⟨m₁, hm₁⟩ := hbd (ε / 2 / ‖ρ m₀‖) (by positivity)
    refine ⟨max m₀ m₁, fun k hk => ?_⟩
    rw [dist_eq_norm]
    refine (hm₁ _ k (le_max_right _ _) hk).trans_lt ?_
    calc ε / 2 / ‖ρ m₀‖ * ‖ρ (max m₀ m₁)‖ ≤ ε / 2 / ‖ρ m₀‖ * ‖ρ m₀‖ := by
          gcongr
          exact hmono _ _ le_rfl (le_max_left _ _)
      _ < ε := by
          rw [div_mul_cancel₀ _ hpos.ne']
          linarith
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨c, tendsto_zero_iff_norm_tendsto_zero.2 ?_⟩
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨m₁, hm₁⟩ := hbd (ε / 2) (by positivity)
  refine ⟨m₁, fun m hm => ?_⟩
  have h1 : ‖c - u m‖ ≤ ε / 2 * ‖ρ m‖ :=
    le_of_tendsto (hc.sub_const (u m)).norm (eventually_atTop.2 ⟨m, fun k hk => hm₁ m k hm hk⟩)
  rw [dist_zero_right, norm_norm, norm_div, norm_sub_rev]
  refine ((div_le_iff₀ (norm_pos_iff.2 (h0 m))).2 h1).trans_lt (by linarith)

/-- If the differences of a sequence are small compared with a sequence `ρ` whose norm increases to
infinity, then so is the sequence itself. -/
theorem tendsto_succ_div {ρ u : ℕ → K} (h0 : ∀ m, ρ m ≠ 0)
    (hρ : ∀ᶠ m in atTop, ‖ρ m‖ ≤ ‖ρ (m + 1)‖) (hρ' : Tendsto (fun m => (ρ m)⁻¹) atTop (𝓝 0))
    (hu : Tendsto (fun m => (u (m + 1) - u m) / ρ m) atTop (𝓝 0)) :
    Tendsto (fun m => u (m + 1) / ρ m) atTop (𝓝 0) := by
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hρ
  refine tendsto_zero_iff_norm_tendsto_zero.2 (Metric.tendsto_atTop.2 fun ε hε => ?_)
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.1
    ((tendsto_zero_iff_norm_tendsto_zero.1 hu).eventually_le_const (half_pos hε))
  set k := max m₀ m₁ with hk
  have hlim : Tendsto (fun m => ‖u k * (ρ m)⁻¹‖) atTop (𝓝 0) := by
    simpa using (hρ'.const_mul (u k)).norm
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.1 (hlim.eventually_le_const (half_pos hε))
  have hbd : ∀ m, k ≤ m → ‖u (m + 1) - u k‖ ≤ ε / 2 * ‖ρ m‖ := by
    intro m hm
    have h1 : ∀ m, k ≤ m → ‖u (m + 1) - u m‖ ≤ ε / 2 * ‖ρ m‖ := fun m hm => by
      have := hm₁ m (by omega)
      rwa [norm_div, div_le_iff₀ (norm_pos_iff.2 (h0 m))] at this
    induction m, hm using Nat.le_induction with
    | base => exact h1 k le_rfl
    | succ m hm ih =>
      rw [← sub_add_sub_cancel (u (m + 1 + 1)) (u (m + 1)) (u k)]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1 _ (by omega)) (ih.trans ?_))
      exact mul_le_mul_of_nonneg_left (hm₀ m (by omega)) (half_pos hε).le
  refine ⟨max k m₂, fun m hm => ?_⟩
  have h2 := hm₂ m (by omega)
  rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_le_iff₀ (norm_pos_iff.2 (h0 m))] at h2
  rw [dist_zero_right, norm_norm, norm_div]
  refine lt_of_le_of_lt ((div_le_iff₀ (norm_pos_iff.2 (h0 m))).2 ?_) (half_lt_self hε)
  rw [← sub_add_cancel (u (m + 1)) (u k)]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hbd m (by omega)) h2)

end Comparison

/-- The sequence `θ ^ (x * m ^ 2) * τ ^ m`. -/
def growth (θ τ : Kˣ) (x : ℤ) (m : ℕ) : K :=
  ((θ ^ (x * (m : ℤ) ^ 2) * τ ^ m : Kˣ) : K)

/-- The quotient of two successive members of `growth θ τ x`. -/
def growthRatio (θ τ : Kˣ) (x : ℤ) (m : ℕ) : K :=
  ((θ ^ (x * (2 * (m : ℤ) + 1)) * τ : Kˣ) : K)

section Growth

omit [IsUltrametricDist K]

variable {θ τ : Kˣ} {x : ℤ} {m : ℕ}

/-- No member of `growth θ τ x` vanishes. -/
theorem growth_ne_zero : growth θ τ x m ≠ 0 := Units.ne_zero _

/-- No member of `growthRatio θ τ x` vanishes. -/
theorem growthRatio_ne_zero : growthRatio θ τ x m ≠ 0 := Units.ne_zero _

/-- The sequence `growthRatio θ τ x` consists of the quotients of `growth θ τ x`. -/
theorem growth_succ : growth θ τ x (m + 1) = growth θ τ x m * growthRatio θ τ x m := by
  rw [growth, growth, growthRatio, ← Units.val_mul]
  congr 1
  rw [pow_succ τ, show x * ((m + 1 : ℕ) : ℤ) ^ 2 = x * (m : ℤ) ^ 2 + x * (2 * (m : ℤ) + 1) by
    push_cast; ring, zpow_add]
  exact mul_mul_mul_comm _ _ _ _

/-- Products of monomials. -/
theorem growth_mul (τ' : Kˣ) (x' : ℤ) :
    growth θ τ x m * growth θ τ' x' m = growth θ (τ * τ') (x + x') m := by
  rw [growth, growth, growth, ← Units.val_mul]
  congr 1
  rw [add_mul, zpow_add, mul_pow]
  exact mul_mul_mul_comm _ _ _ _

/-- The monomial one. -/
theorem growth_one_zero : growth θ 1 0 m = 1 := by
  simp [growth]

/-- The ratio of the growth tends to zero if the quadratic term is positive. -/
theorem tendsto_growthRatio (hθ : ‖(θ : K)‖ < 1) (hx : 0 < x) :
    Tendsto (growthRatio θ τ x) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  have h1 : ∀ m : ℕ, ‖growthRatio θ τ x m‖ ≤ ‖(θ : K)‖ ^ m * ‖(τ : K)‖ := by
    intro m
    rw [growthRatio, Units.val_mul, norm_mul, Units.val_zpow_eq_zpow_val, norm_zpow]
    gcongr
    rw [← zpow_natCast]
    refine zpow_le_zpow_right_of_le_one₀ (norm_pos_iff.2 θ.ne_zero) hθ.le ?_
    nlinarith
  refine squeeze_zero (fun _ => norm_nonneg _) h1 ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hθ).mul_const ‖(τ : K)‖

/-- The inverse quotients are those of the inverse monomials. -/
theorem growthRatio_inv : (growthRatio θ τ x m)⁻¹ = growthRatio θ τ⁻¹ (-x) m := by
  rw [growthRatio, growthRatio, ← Units.val_inv_eq_inv_val, mul_inv, neg_mul, zpow_neg]

end Growth

/-- A sequence is tame if, after division by a sequence `θ ^ (x * m ^ 2) * τ ^ m`, it approaches a
nonzero exponential sequence. -/
def IsTame (θ : Kˣ) (Γ : Subgroup Kˣ) (y : ℕ → K) : Prop :=
  ∃ x : ℤ, ∃ τ ∈ Γ, ∃ E, IsExponential Γ E ∧ E ≠ 0 ∧
    Tendsto (fun m => y m / growth θ τ x m - E m) atTop (𝓝 0)

variable {θ : Kˣ} {Γ : Subgroup Kˣ} {u : ℕ → K}

/-- A bounded factor does not disturb convergence to zero. -/
theorem IsExponential.tendsto_mul {E : ℕ → K} (hE : IsExponential Γ E) {ε : ℕ → K}
    (hε : Tendsto ε atTop (𝓝 0)) (j : ℕ → ℕ) :
    Tendsto (fun m => ε m * E (j m)) atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := hE.exists_norm_le
  refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_)
    (g := fun m => ‖ε m‖ * ‖E k‖) ?_)
  · rw [norm_mul]
    gcongr
    exact hk _
  · simpa using hε.norm.mul_const ‖E k‖

/-- A sequence that tends to a nonzero constant is tame. -/
theorem isTame_of_tendsto {c : K} (hc : c ≠ 0) (hu : Tendsto u atTop (𝓝 c)) : IsTame θ Γ u := by
  refine ⟨0, 1, one_mem _, fun _ => c, isExponential_const c, fun h => hc (congrFun h 0), ?_⟩
  simpa [growth_one_zero] using hu.sub_const c

omit [IsUltrametricDist K] in
/-- Tameness depends only on the late members of a sequence. -/
theorem IsTame.congr {v : ℕ → K} (hu : IsTame θ Γ u) (h : u =ᶠ[atTop] v) : IsTame θ Γ v := by
  obtain ⟨x, τ, hτ, E, hE, hE0, hu⟩ := hu
  exact ⟨x, τ, hτ, E, hE, hE0, hu.congr' (h.mono fun m hm => by rw [hm])⟩

/-- The product of a tame sequence with a sequence of the growth `θ ^ (x * m ^ 2) * τ ^ m` is
tame. -/
theorem IsTame.mul (hu : IsTame θ Γ u) {x : ℤ} {τ : Kˣ} (hτ : τ ∈ Γ) {a : ℕ → K} {c : K}
    (hc : c ≠ 0) (ha : Tendsto (fun m => a m / growth θ τ x m) atTop (𝓝 c)) :
    IsTame θ Γ fun m => a m * u m := by
  obtain ⟨x', τ', hτ', E, hE, hE0, hu⟩ := hu
  refine ⟨x + x', τ * τ', mul_mem hτ hτ', _, hE.const_mul c, fun h => hE0 (funext fun n =>
    (mul_eq_zero.1 (congrFun h n)).resolve_left hc), ?_⟩
  have h1 := (ha.mul hu).add (hE.tendsto_mul (tendsto_sub_nhds_zero_iff.2 ha) id)
  rw [mul_zero, add_zero] at h1
  refine h1.congr fun m => ?_
  have h2 := growth_ne_zero (θ := θ) (τ := τ) (x := x) (m := m)
  have h3 := growth_ne_zero (θ := θ) (τ := τ') (x := x') (m := m)
  rw [← growth_mul, id]
  field_simp
  ring

variable [CompleteSpace K]

/-- Summation in the decaying case. -/
theorem isTame_of_decay {x : ℤ} {τ : Kˣ} (hτ : τ ∈ Γ) {E : ℕ → K}
    (hE : IsExponential Γ E) (hE0 : E ≠ 0) {a : K} (ha : ‖a‖ < 1)
    (hr : Tendsto (growthRatio θ τ x) atTop (𝓝 a))
    (hu : Tendsto (fun m => (u (m + 1) - u m) / growth θ τ x m - E m) atTop (𝓝 0)) :
    IsTame θ Γ u := by
  obtain ⟨F, hF, hFE⟩ := hE.exists_aeval_eq (Q := C a * X - 1) fun μ hμ h => by
    rw [eval_sub, eval_mul, eval_C, eval_X, eval_one, sub_eq_zero] at h
    have := congrArg norm h
    rw [norm_mul, hμ, mul_one, norm_one] at this
    exact ha.ne this
  have hF' : ∀ n, a * F (n + 1) - F n = E n := fun n => by
    rw [← hFE, map_sub, map_mul, aeval_C, aeval_X, map_one, LinearMap.sub_apply,
      Module.End.mul_apply, Module.algebraMap_end_apply, Pi.sub_apply, Pi.smul_apply,
      Module.End.one_apply, smul_eq_mul]
    rfl
  obtain ⟨b, hab, hb⟩ := exists_between ha
  have hb' := hr.norm.eventually_le_const hab
  have hdec : ∀ᶠ m in atTop, ‖growth θ τ x (m + 1)‖ ≤ b * ‖growth θ τ x m‖ := by
    filter_upwards [hb'] with m hm
    rw [growth_succ, norm_mul, mul_comm]
    gcongr
  have hlim : Tendsto (growth θ τ x) atTop (𝓝 0) :=
    (summable_of_ratio_norm_eventually_le hb hdec).tendsto_atTop_zero
  obtain ⟨c, hc⟩ := exists_tendsto_sub_div (ρ := growth θ τ x)
    (u := fun m => u m - growth θ τ x m * F m) (fun _ => growth_ne_zero) (by
      filter_upwards [hdec] with m hm
      exact hm.trans (mul_le_of_le_one_left (norm_nonneg _) hb.le)) (by
      have h1 := hu.sub (hF.tendsto_mul (tendsto_sub_nhds_zero_iff.2 hr) (· + 1))
      rw [sub_zero] at h1
      refine h1.congr fun m => ?_
      have := growth_ne_zero (θ := θ) (τ := τ) (x := x) (m := m)
      rw [growth_succ, ← hF']
      field_simp
      ring)
  rcases eq_or_ne c 0 with rfl | hc0
  · refine ⟨x, τ, hτ, F, hF, ?_, hc.congr fun m => ?_⟩
    · rintro rfl
      exact hE0 (funext fun n => by simpa using (hF' n).symm)
    · have := growth_ne_zero (θ := θ) (τ := τ) (x := x) (m := m)
      field_simp
      ring
  · refine isTame_of_tendsto hc0 (tendsto_sub_nhds_zero_iff.1 ?_)
    have h1 := (hlim.mul hc).add (hF.tendsto_mul hlim id)
    rw [mul_zero, add_zero] at h1
    refine h1.congr fun m => ?_
    have := growth_ne_zero (θ := θ) (τ := τ) (x := x) (m := m)
    simp only [id]
    field_simp
    ring

/-- Summation in the growing case. -/
theorem isTame_of_growth (hθΓ : θ ∈ Γ) {x : ℤ} {τ : Kˣ} (hτ : τ ∈ Γ) {E : ℕ → K}
    (hE : IsExponential Γ E) (hE0 : E ≠ 0) {a : K} (ha : ‖a‖ < 1)
    (hr : Tendsto (fun m => (growthRatio θ τ x m)⁻¹) atTop (𝓝 a))
    (hu : Tendsto (fun m => (u (m + 1) - u m) / growth θ τ x m - E m) atTop (𝓝 0)) :
    IsTame θ Γ u := by
  obtain ⟨F, hF, hFE⟩ := hE.exists_aeval_eq (Q := X - C a) fun μ hμ h => by
    rw [eval_sub, eval_C, eval_X, sub_eq_zero] at h
    rw [h] at hμ
    exact ha.ne hμ
  have hF' : ∀ n, F (n + 1) - a * F n = E n := fun n => by
    rw [← hFE, aeval_shift_X_sub_C]
  obtain ⟨b, hab, hb⟩ := exists_between ha
  have hb' := hr.norm.eventually_le_const hab
  have hinc : ∀ᶠ m in atTop, ‖(growth θ τ x (m + 1))⁻¹‖ ≤ b * ‖(growth θ τ x m)⁻¹‖ := by
    filter_upwards [hb'] with m hm
    rw [growth_succ, mul_inv, norm_mul, mul_comm]
    gcongr
  have hlim : Tendsto (fun m => (growth θ τ x m)⁻¹) atTop (𝓝 0) :=
    (summable_of_ratio_norm_eventually_le hb hinc).tendsto_atTop_zero
  have h1 := tendsto_succ_div (ρ := growth θ τ x)
    (u := fun m => u m - growth θ τ x (m - 1) * F m) (fun _ => growth_ne_zero) (by
      filter_upwards [hinc] with m hm
      have h2 := hm.trans (mul_le_of_le_one_left (norm_nonneg _) hb.le)
      rwa [norm_inv, norm_inv, inv_le_inv₀ (norm_pos_iff.2 growth_ne_zero)
        (norm_pos_iff.2 growth_ne_zero)] at h2) hlim (by
      have h1 := hu.add (hF.tendsto_mul (tendsto_sub_nhds_zero_iff.2
        (hr.comp (tendsto_sub_atTop_nat 1))) id)
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
      have h2 := growth_ne_zero (θ := θ) (τ := τ) (x := x) (m := j)
      have h3 := growthRatio_ne_zero (θ := θ) (τ := τ) (x := x) (m := j)
      simp only [Function.comp_apply, id, Nat.add_sub_cancel, ← hF', growth_succ]
      field_simp
      ring)
  refine ⟨x, θ ^ (-(2 * x)) * τ, mul_mem (zpow_mem hθΓ _) hτ,
    fun n => ((θ ^ x * τ⁻¹ : Kˣ) : K) * F n, hF.const_mul _, fun h => hE0 (funext fun n => ?_),
    (tendsto_add_atTop_iff_nat 1).1 ?_⟩
  · have h2 : F = 0 := funext fun n => (mul_eq_zero.1 (congrFun h n)).resolve_left (Units.ne_zero _)
    rw [← hF', h2]
    simp
  · have h2 := h1.const_mul ((θ ^ x * τ⁻¹ : Kˣ) : K)
    rw [mul_zero] at h2
    refine h2.congr fun m => ?_
    have h3 : growth θ τ x m = growth θ (θ ^ (-(2 * x)) * τ) x (m + 1) *
        ((θ ^ x * τ⁻¹ : Kˣ) : K) := by
      rw [growth, growth, ← Units.val_mul]
      congr 1
      rw [mul_pow, ← zpow_natCast (θ ^ (-(2 * x))), ← zpow_mul, pow_succ τ, ← mul_assoc,
        eq_mul_inv_iff_mul_eq, show x * (m : ℤ) ^ 2 =
          x * ((m + 1 : ℕ) : ℤ) ^ 2 + -(2 * x) * ((m + 1 : ℕ) : ℤ) + x by push_cast; ring,
        zpow_add, zpow_add]
      generalize θ ^ (x * ((m + 1 : ℕ) : ℤ) ^ 2) = a, θ ^ (-(2 * x) * ((m + 1 : ℕ) : ℤ)) = b
      ac_rfl
    have h4 := growth_ne_zero (θ := θ) (τ := θ ^ (-(2 * x)) * τ) (x := x) (m := m + 1)
    have h5 := Units.ne_zero (θ ^ x * τ⁻¹)
    simp only [Nat.add_sub_cancel]
    rw [h3]
    field_simp

/-- Summation in the neutral case. -/
theorem isTame_of_neutral {τ : Kˣ} (hτ : τ ∈ Γ) (hτ1 : ‖(τ : K)‖ = 1) {E : ℕ → K}
    (hE : IsExponential Γ E) (hE0 : E ≠ 0)
    (hu : Tendsto (fun m => (u (m + 1) - u m) / growth θ τ 0 m - E m) atTop (𝓝 0)) :
    IsTame θ Γ u := by
  obtain ⟨F, hF, hFE⟩ := (hE.pow_mul hτ1 hτ).exists_sub_eq
  obtain ⟨c, hc⟩ := exists_tendsto_sub_div (ρ := fun _ => (1 : K)) (u := fun m => u m - F m)
    (fun _ => one_ne_zero) (Eventually.of_forall fun _ => le_rfl) (by
      refine tendsto_zero_iff_norm_tendsto_zero.2
        ((tendsto_zero_iff_norm_tendsto_zero.1 hu).congr fun m => ?_)
      have h1 : growth θ τ 0 m = (τ : K) ^ m := by simp [growth]
      have h2 : (τ : K) ^ m ≠ 0 := pow_ne_zero _ τ.ne_zero
      have h3 : (u (m + 1) - F (m + 1) - (u m - F m)) / 1 =
          (τ : K) ^ m * ((u (m + 1) - u m) / growth θ τ 0 m - E m) := by
        rw [h1]
        field_simp
        linear_combination - hFE m
      rw [h3, norm_mul, norm_pow, hτ1, one_pow, one_mul])
  refine ⟨0, 1, one_mem _, _, hF c, fun h => hE0 (funext fun n => ?_), hc.congr fun m => ?_⟩
  · have h1 := hFE n
    have h2 : ∀ n, F n = - c := fun n => eq_neg_of_add_eq_zero_left (congrFun h n)
    rw [h2, h2, sub_self] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero _ τ.ne_zero)
  · rw [growth_one_zero]
    ring

/-- **Summation of tame sequences.**  A sequence whose differences are tame is tame. -/
theorem IsTame.of_sub (hθ : ‖(θ : K)‖ < 1) (hθΓ : θ ∈ Γ)
    (hh : IsTame θ Γ fun m => u (m + 1) - u m) : IsTame θ Γ u := by
  obtain ⟨x, τ, hτ, E, hE, hE0, hu⟩ := hh
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine isTame_of_growth hθΓ hτ hE hE0 (a := 0) (by simp) ?_ hu
    simpa only [growthRatio_inv] using tendsto_growthRatio hθ (neg_pos.2 hx)
  · rcases lt_trichotomy ‖(τ : K)‖ 1 with h1 | h1 | h1
    · refine isTame_of_decay hτ hE hE0 h1 (tendsto_const_nhds.congr fun m => ?_) hu
      simp [growthRatio]
    · exact isTame_of_neutral hτ h1 hE hE0 hu
    · refine isTame_of_growth hθΓ hτ hE hE0 (a := (τ : K)⁻¹) ?_ ?_ hu
      · rw [norm_inv]
        exact inv_lt_one_of_one_lt₀ h1
      · simp [growthRatio]
  · exact isTame_of_decay hτ hE hE0 (by simp) (tendsto_growthRatio hθ hx) hu

/-- A homogeneous equation of first order has a solution without zeros, whose growth is known. -/
theorem exists_homogeneous {x : ℤ} {τ : Kˣ} {B : ℕ → K}
    (hB : Tendsto (fun m => B m / growthRatio θ τ x m) atTop (𝓝 1)) :
    ∃ a : ℕ → K, (∀ m, a m ≠ 0) ∧ (∀ᶠ m in atTop, a (m + 1) = B m * a m) ∧
      ∃ c, c ≠ 0 ∧ Tendsto (fun m => a m / growth θ τ x m) atTop (𝓝 c) := by
  have h1 : ∀ᶠ m in atTop, ‖B m / growthRatio θ τ x m - 1‖ ≤ 1 / 2 :=
    (tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_sub_nhds_zero_iff.2 hB)).eventually_le_const
      (by norm_num)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 h1
  have hB1 : ∀ m, m₀ ≤ m → ‖B m / growthRatio θ τ x m‖ = 1 := fun m hm => by
    have h2 := hm₀ m hm
    have h3 : ‖B m / growthRatio θ τ x m - 1‖ ≠ ‖(1 : K)‖ := by
      rw [norm_one]
      linarith
    rw [← sub_add_cancel (B m / growthRatio θ τ x m) 1,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h3, norm_one, max_eq_right (by linarith)]
  set a : ℕ → K := fun m => ∏ j ∈ range m, if m₀ ≤ j then B j else 1 with ha
  have ha0 : ∀ m, a m ≠ 0 := fun m => prod_ne_zero_iff.2 fun j _ => by
    split_ifs with h
    · intro h2
      have := hB1 j h
      rw [h2] at this
      simp at this
    · exact one_ne_zero
  have hsucc : ∀ m, m₀ ≤ m → a (m + 1) = B m * a m := fun m hm => by
    rw [ha]
    simp only [prod_range_succ, if_pos hm]
    ring
  refine ⟨a, ha0, eventually_atTop.2 ⟨m₀, hsucc⟩, ?_⟩
  set b : ℕ → K := fun m => a m / growth θ τ x m with hb
  have hbsucc : ∀ m, m₀ ≤ m → b (m + 1) = b m * (B m / growthRatio θ τ x m) := fun m hm => by
    rw [hb]
    simp only [hsucc m hm, growth_succ]
    have := growth_ne_zero (θ := θ) (τ := τ) (x := x) (m := m)
    have := growthRatio_ne_zero (θ := θ) (τ := τ) (x := x) (m := m)
    field_simp
  have hbnorm : ∀ m, m₀ ≤ m → ‖b m‖ = ‖b m₀‖ := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => rw [hbsucc m hm, norm_mul, hB1 m hm, mul_one, ih]
  have hb0 : b m₀ ≠ 0 := div_ne_zero (ha0 _) growth_ne_zero
  obtain ⟨c, hc⟩ := exists_tendsto_sub_div (ρ := fun _ => (1 : K)) (u := b)
    (fun _ => one_ne_zero) (Eventually.of_forall fun _ => le_rfl) (by
      have h2 := (tendsto_zero_iff_norm_tendsto_zero.1
        (tendsto_sub_nhds_zero_iff.2 hB)).const_mul ‖b m₀‖
      rw [mul_zero] at h2
      refine tendsto_zero_iff_norm_tendsto_zero.2 (h2.congr' ?_)
      filter_upwards [eventually_ge_atTop m₀] with m hm
      rw [← hbnorm m hm, ← norm_mul, hbsucc m hm, div_one]
      congr 1
      ring)
  simp only [div_one] at hc
  have hc' : Tendsto b atTop (𝓝 c) := tendsto_sub_nhds_zero_iff.1 hc
  refine ⟨c, fun h => hb0 ?_, hc'⟩
  have h3 : ‖b m₀‖ = ‖c‖ := tendsto_nhds_unique (tendsto_const_nhds.congr'
    (eventually_atTop.2 ⟨m₀, fun m hm => (hbnorm m hm).symm⟩)) hc'.norm
  rwa [h, norm_zero, norm_eq_zero] at h3

/-- **First-order equations.**  If `y (m + 1) = B m * y m + g m`, where `B` has the growth of a
monomial and `g` is tame or zero, then `y` is tame or zero. -/
theorem isTame_of_firstOrder (hθ : ‖(θ : K)‖ < 1) (hθΓ : θ ∈ Γ) {x : ℤ} {τ : Kˣ} (hτ : τ ∈ Γ)
    {B g y : ℕ → K} (hB : Tendsto (fun m => B m / growthRatio θ τ x m) atTop (𝓝 1))
    (hg : (∀ᶠ m in atTop, g m = 0) ∨ IsTame θ Γ g)
    (hy : ∀ᶠ m in atTop, y (m + 1) = B m * y m + g m) :
    (∀ᶠ m in atTop, y m = 0) ∨ IsTame θ Γ y := by
  obtain ⟨a, ha0, ha, c, hc0, hc⟩ := exists_homogeneous hB
  set u : ℕ → K := fun m => y m / a m with hu
  have hdiff : ∀ᶠ m in atTop, (a (m + 1))⁻¹ * g m = u (m + 1) - u m := by
    filter_upwards [ha, hy] with m h1 h2
    have h3 := ha0 (m + 1)
    have h4 := ha0 m
    rw [h1] at h3
    simp only [hu, h1, h2]
    have h5 := left_ne_zero_of_mul h3
    field_simp
    ring
  have hya : y = fun m => a m * u m := funext fun m => (mul_div_cancel₀ _ (ha0 m)).symm
  rcases hg with hg | hg
  · obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hdiff.and hg)
    have h1 : ∀ m, m₀ ≤ m → u m = u m₀ := fun m hm => by
      induction m, hm using Nat.le_induction with
      | base => rfl
      | succ m hm ih =>
        have := hm₀ m hm
        rw [this.2, mul_zero] at this
        rw [← ih, ← sub_eq_zero, ← this.1]
    rcases eq_or_ne (u m₀) 0 with h0 | h0
    · refine Or.inl (eventually_atTop.2 ⟨m₀, fun m hm => ?_⟩)
      rw [hya]
      simp only [h1 m hm, h0, mul_zero]
    · rw [hya]
      exact Or.inr ((isTame_of_tendsto h0 (tendsto_const_nhds.congr'
        (eventually_atTop.2 ⟨m₀, fun m hm => (h1 m hm).symm⟩))).mul hτ hc0 hc)
  · rw [hya]
    refine Or.inr (IsTame.mul (IsTame.of_sub hθ hθΓ ((hg.mul (x := -x) (τ := τ⁻¹ * θ ^ (-(2 * x)))
      (a := fun m => (a (m + 1))⁻¹) (c := c⁻¹ * ((θ ^ (-x) * τ⁻¹ : Kˣ) : K))
      (mul_mem (inv_mem hτ) (zpow_mem hθΓ _)) (mul_ne_zero (inv_ne_zero hc0) (Units.ne_zero _))
      ?_).congr hdiff)) hτ hc0 hc)
    have h1 := (((tendsto_add_atTop_iff_nat 1).2 hc).inv₀ hc0).mul_const
      ((θ ^ (-x) * τ⁻¹ : Kˣ) : K)
    refine h1.congr fun m => ?_
    have h2 : growth θ τ x (m + 1) * ((θ ^ (-x) * τ⁻¹ : Kˣ) : K) *
        growth θ (τ⁻¹ * θ ^ (-(2 * x))) (-x) m = 1 := by
      rw [growth, growth, ← Units.val_mul, ← Units.val_mul, Units.val_eq_one, mul_pow,
        ← zpow_natCast (θ ^ (-(2 * x))), ← zpow_mul, pow_succ τ,
        show -x * (m : ℤ) ^ 2 = -(x * ((m + 1 : ℕ) : ℤ) ^ 2) + x + -(-(2 * x) * (m : ℤ)) by
          push_cast; ring, zpow_add, zpow_add, zpow_neg, zpow_neg _ (-(2 * x) * (m : ℤ)), zpow_neg]
      generalize θ ^ (x * ((m + 1 : ℕ) : ℤ) ^ 2) = a, θ ^ (-(2 * x) * (m : ℤ)) = b, θ ^ x = d
      rw [inv_pow]
      generalize τ ^ m = e
      calc a * (e * τ) * (d⁻¹ * τ⁻¹) * (a⁻¹ * d * b⁻¹ * (e⁻¹ * b)) =
          a * a⁻¹ * (e * e⁻¹) * (τ * τ⁻¹) * (d⁻¹ * d) * (b⁻¹ * b) := by ac_rfl
        _ = 1 := by simp
    have h3 := growth_ne_zero (θ := θ) (τ := τ) (x := x) (m := m + 1)
    have h4 := growth_ne_zero (θ := θ) (τ := τ⁻¹ * θ ^ (-(2 * x))) (x := -x) (m := m)
    have h5 := ha0 (m + 1)
    rw [inv_div, div_mul_eq_mul_div, div_eq_div_iff h5 h4, h2, inv_mul_cancel₀ h5]

end FurtherProofs.QDifference
