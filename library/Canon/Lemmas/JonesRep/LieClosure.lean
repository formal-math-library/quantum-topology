import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Lie algebra of a closed set of matrices stable under multiplication

For a set `H` in a real Banach algebra, `lieSet H` is the set of the `X` with
`exp (t • X) ∈ H` for all real `t`. If `H` is closed and stable under multiplication, then
`lieSet H` is closed, a real subspace (`lieSet_smul_mem`, `lieSet_add_mem`), stable under
conjugation by the invertible elements of `H` (`lieSet_conj_mem`) and under the bracket
`X * Y - Y * X` (`lieSet_bracket_mem`).

The sum rests on the Lie product formula `tendsto_exp_mul_exp_pow`:
`(exp (X / k) * exp (Y / k)) ^ k` tends to `exp (X + Y)`. It is proved here from the
derivative of the exponential at `0` and the estimate `norm_one_add_pow_sub_le` for the
difference of two `k`-th powers; the algebra need not have `‖1‖ = 1`.
-/

namespace JonesRep

open NormedSpace Filter Topology

variable {𝔸 : Type*} [NormedRing 𝔸]

/-- In a normed ring the norm of `(1 + u) ^ i` is at most `‖1‖ * (1 + ‖u‖) ^ i`; here
`‖1‖ = 1` is not assumed. -/
theorem norm_one_add_pow_le {u : 𝔸} {ε : ℝ} (hu : ‖u‖ ≤ ε) (i : ℕ) :
    ‖(1 + u) ^ i‖ ≤ ‖(1 : 𝔸)‖ * (1 + ε) ^ i := by
  have hε : 0 ≤ ε := (norm_nonneg u).trans hu
  induction i with
  | zero => simp
  | succ i ih =>
    have h : (1 + u) ^ (i + 1) = (1 + u) ^ i + (1 + u) ^ i * u := by
      rw [pow_succ, mul_add, mul_one]
    rw [h]
    calc ‖(1 + u) ^ i + (1 + u) ^ i * u‖
        ≤ ‖(1 + u) ^ i‖ + ‖(1 + u) ^ i‖ * ‖u‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ ‖(1 + u) ^ i‖ * (1 + ε) := by nlinarith [norm_nonneg ((1 + u) ^ i)]
      _ ≤ ‖(1 : 𝔸)‖ * (1 + ε) ^ i * (1 + ε) := by gcongr
      _ = ‖(1 : 𝔸)‖ * (1 + ε) ^ (i + 1) := by ring

/-- For `u`, `v` of norm at most `ε` in a normed ring, the `k`-th powers of `1 + u` and `1 + v`
differ by at most `k * (‖1‖ * (1 + ε) ^ k * ‖u - v‖)`. -/
theorem norm_one_add_pow_sub_le {u v : 𝔸} {ε : ℝ} (hu : ‖u‖ ≤ ε) (hv : ‖v‖ ≤ ε) (k : ℕ) :
    ‖(1 + u) ^ k - (1 + v) ^ k‖ ≤ k * (‖(1 : 𝔸)‖ * (1 + ε) ^ k * ‖u - v‖) := by
  have hε : 0 ≤ ε := (norm_nonneg u).trans hu
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (1 + u) ^ (k + 1) - (1 + v) ^ (k + 1) =
        (1 + u) ^ k * (u - v) + (((1 + u) ^ k - (1 + v) ^ k) +
          ((1 + u) ^ k - (1 + v) ^ k) * v) := by
      rw [pow_succ, pow_succ]; noncomm_ring
    have h2 : ‖(1 + u) ^ k * (u - v)‖ ≤ ‖(1 : 𝔸)‖ * (1 + ε) ^ k * ‖u - v‖ :=
      (norm_mul_le _ _).trans (by gcongr; exact norm_one_add_pow_le hu k)
    have h3 : ‖((1 + u) ^ k - (1 + v) ^ k) + ((1 + u) ^ k - (1 + v) ^ k) * v‖ ≤
        k * (‖(1 : 𝔸)‖ * (1 + ε) ^ k * ‖u - v‖) * (1 + ε) := by
      calc ‖((1 + u) ^ k - (1 + v) ^ k) + ((1 + u) ^ k - (1 + v) ^ k) * v‖
          ≤ ‖(1 + u) ^ k - (1 + v) ^ k‖ + ‖(1 + u) ^ k - (1 + v) ^ k‖ * ‖v‖ :=
            (norm_add_le _ _).trans (by gcongr; exact norm_mul_le _ _)
        _ ≤ ‖(1 + u) ^ k - (1 + v) ^ k‖ * (1 + ε) := by
            nlinarith [norm_nonneg ((1 + u) ^ k - (1 + v) ^ k)]
        _ ≤ k * (‖(1 : 𝔸)‖ * (1 + ε) ^ k * ‖u - v‖) * (1 + ε) := by gcongr
    have h4 : ‖(1 : 𝔸)‖ * (1 + ε) ^ k * ‖u - v‖ ≤ ‖(1 : 𝔸)‖ * (1 + ε) ^ (k + 1) * ‖u - v‖ := by
      gcongr
      · linarith
      · exact Nat.le_succ k
    rw [h1]
    calc ‖(1 + u) ^ k * (u - v) + (((1 + u) ^ k - (1 + v) ^ k) +
          ((1 + u) ^ k - (1 + v) ^ k) * v)‖
        ≤ ‖(1 : 𝔸)‖ * (1 + ε) ^ k * ‖u - v‖ +
          k * (‖(1 : 𝔸)‖ * (1 + ε) ^ k * ‖u - v‖) * (1 + ε) :=
          (norm_add_le _ _).trans (add_le_add h2 h3)
      _ ≤ ‖(1 : 𝔸)‖ * (1 + ε) ^ (k + 1) * ‖u - v‖ +
          k * (‖(1 : 𝔸)‖ * (1 + ε) ^ (k + 1) * ‖u - v‖) := by
          have : k * (‖(1 : 𝔸)‖ * (1 + ε) ^ k * ‖u - v‖) * (1 + ε) =
              k * (‖(1 : 𝔸)‖ * (1 + ε) ^ (k + 1) * ‖u - v‖) := by ring
          rw [this]; linarith
      _ = ((k + 1 : ℕ) : ℝ) * (‖(1 : 𝔸)‖ * (1 + ε) ^ (k + 1) * ‖u - v‖) := by
          push_cast; ring

/-- A set stable under multiplication contains the positive powers of its elements. -/
theorem pow_succ_mem_of_mul_mem {H : Set 𝔸} (hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H) {a : 𝔸}
    (ha : a ∈ H) (k : ℕ) : a ^ (k + 1) ∈ H := by
  induction k with
  | zero => simpa using ha
  | succ k ih => rw [pow_succ]; exact hmul _ ih _ ha

section Algebra

variable [NormedAlgebra ℝ 𝔸]

/-- The set of the `X` whose one-parameter group `t ↦ exp (t • X)` lies in `H`. For a closed
subgroup `H` of the units this is its Lie algebra. -/
def lieSet (H : Set 𝔸) : Set 𝔸 := {X | ∀ t : ℝ, exp (t • X) ∈ H}

variable {H : Set 𝔸} {X Y : 𝔸}

/-- The exponential of an element of `lieSet H` lies in `H`. -/
theorem exp_mem_of_mem_lieSet (hX : X ∈ lieSet H) : exp X ∈ H := by
  simpa using hX 1

/-- `lieSet H` is stable under multiplication by real scalars. -/
theorem lieSet_smul_mem (c : ℝ) (hX : X ∈ lieSet H) : c • X ∈ lieSet H := by
  intro t
  rw [smul_smul]
  exact hX _

/-- `lieSet H` is stable under negation. -/
theorem lieSet_neg_mem (hX : X ∈ lieSet H) : -X ∈ lieSet H := by
  simpa using lieSet_smul_mem (-1) hX

end Algebra

section Complete

variable [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] {H : Set 𝔸} {X Y : 𝔸}

/-- The curve `s ↦ exp (s • X)` has derivative `X` at `0`. -/
theorem hasDerivAt_exp_smul_zero (X : 𝔸) : HasDerivAt (fun s : ℝ => exp (s • X)) X 0 := by
  simpa using hasDerivAt_exp_smul_const X (0 : ℝ)

/-- The sequence `1 / k` tends to `0` through nonzero real numbers. -/
theorem tendsto_inv_nat_nhdsNE_zero :
    Tendsto (fun k : ℕ => ((k : ℝ))⁻¹) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_nhds_zero_nat, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with k hk
  have : (0 : ℝ) < k := by exact_mod_cast hk
  simp [this.ne']

/-- The Lie product formula: `(exp (X / k) * exp (Y / k)) ^ k` tends to `exp (X + Y)`. -/
theorem tendsto_exp_mul_exp_pow (X Y : 𝔸) :
    Tendsto (fun k : ℕ => (exp ((k : ℝ)⁻¹ • X) * exp ((k : ℝ)⁻¹ • Y)) ^ k) atTop
      (𝓝 (exp (X + Y))) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  set a : ℝ → 𝔸 := fun s => exp (s • X) * exp (s • Y) with ha
  set b : ℝ → 𝔸 := fun s => exp (s • (X + Y)) with hb
  have hda : HasDerivAt a (X + Y) 0 := by
    have h := (hasDerivAt_exp_smul_zero X).mul (hasDerivAt_exp_smul_zero Y)
    simp only [zero_smul, exp_zero, mul_one, one_mul] at h
    exact h
  have hdb : HasDerivAt b (X + Y) 0 := hasDerivAt_exp_smul_zero (X + Y)
  have hta : Tendsto (fun k : ℕ => (k : ℝ) • (a (k : ℝ)⁻¹ - 1)) atTop (𝓝 (X + Y)) := by
    simpa [a, Function.comp_def] using hda.tendsto_slope_zero.comp tendsto_inv_nat_nhdsNE_zero
  have htb : Tendsto (fun k : ℕ => (k : ℝ) • (b (k : ℝ)⁻¹ - 1)) atTop (𝓝 (X + Y)) := by
    simpa [b, Function.comp_def] using hdb.tendsto_slope_zero.comp tendsto_inv_nat_nhdsNE_zero
  have htd : Tendsto (fun k : ℕ => ‖(k : ℝ) • (a (k : ℝ)⁻¹ - 1) - (k : ℝ) • (b (k : ℝ)⁻¹ - 1)‖)
      atTop (𝓝 0) := by
    simpa using (hta.sub htb).norm
  set M : ℝ := ‖X + Y‖ + 1 with hM
  have hMpos : 0 < M := by positivity
  have hba : ∀ᶠ k : ℕ in atTop, ‖(k : ℝ) • (a (k : ℝ)⁻¹ - 1)‖ ≤ M :=
    (hta.norm.eventually (gt_mem_nhds (lt_add_one ‖X + Y‖))).mono fun k hk => hk.le
  have hbb : ∀ᶠ k : ℕ in atTop, ‖(k : ℝ) • (b (k : ℝ)⁻¹ - 1)‖ ≤ M :=
    (htb.norm.eventually (gt_mem_nhds (lt_add_one ‖X + Y‖))).mono fun k hk => hk.le
  have hbound : ∀ᶠ k : ℕ in atTop, ‖a (k : ℝ)⁻¹ ^ k - exp (X + Y)‖ ≤
      ‖(1 : 𝔸)‖ * Real.exp M *
        ‖(k : ℝ) • (a (k : ℝ)⁻¹ - 1) - (k : ℝ) • (b (k : ℝ)⁻¹ - 1)‖ := by
    filter_upwards [hba, hbb, eventually_ge_atTop 1] with k hka hkb hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hbk : b (k : ℝ)⁻¹ ^ k = exp (X + Y) := by
      rw [hb, ← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hk0.ne',
        one_smul]
    have hu : ‖a (k : ℝ)⁻¹ - 1‖ ≤ M / k := by
      rw [le_div_iff₀ hk0, mul_comm]
      simpa [norm_smul, abs_of_pos hk0] using hka
    have hv : ‖b (k : ℝ)⁻¹ - 1‖ ≤ M / k := by
      rw [le_div_iff₀ hk0, mul_comm]
      simpa [norm_smul, abs_of_pos hk0] using hkb
    have hexp : (1 + M / k) ^ k ≤ Real.exp M := by
      calc (1 + M / k) ^ k ≤ Real.exp (M / k) ^ k := by
            gcongr
            linarith [Real.add_one_le_exp (M / k)]
        _ = Real.exp M := by
            rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hk0.ne']
    have h := norm_one_add_pow_sub_le hu hv k
    rw [add_sub_cancel, add_sub_cancel, hbk, sub_sub_sub_cancel_right] at h
    calc ‖a (k : ℝ)⁻¹ ^ k - exp (X + Y)‖
        ≤ k * (‖(1 : 𝔸)‖ * (1 + M / k) ^ k * ‖a (k : ℝ)⁻¹ - b (k : ℝ)⁻¹‖) := h
      _ ≤ k * (‖(1 : 𝔸)‖ * Real.exp M * ‖a (k : ℝ)⁻¹ - b (k : ℝ)⁻¹‖) := by gcongr
      _ = ‖(1 : 𝔸)‖ * Real.exp M *
          ‖(k : ℝ) • (a (k : ℝ)⁻¹ - 1) - (k : ℝ) • (b (k : ℝ)⁻¹ - 1)‖ := by
          rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos hk0]
          ring
  have hlim : Tendsto (fun k : ℕ => ‖(1 : 𝔸)‖ * Real.exp M *
      ‖(k : ℝ) • (a (k : ℝ)⁻¹ - 1) - (k : ℝ) • (b (k : ℝ)⁻¹ - 1)‖) atTop (𝓝 0) := by
    simpa using htd.const_mul (‖(1 : 𝔸)‖ * Real.exp M)
  exact tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' hbound hlim)

/-- If `H` is closed, so is `lieSet H`. -/
theorem isClosed_lieSet (hcl : IsClosed H) : IsClosed (lieSet H) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have h : lieSet H = ⋂ t : ℝ, (fun X : 𝔸 => exp (t • X)) ⁻¹' H := by
    ext X
    simp [lieSet]
  rw [h]
  exact isClosed_iInter fun t => hcl.preimage (exp_continuous.comp (continuous_const_smul t))

/-- If `H` is closed and stable under multiplication, `lieSet H` is stable under addition: by
the Lie product formula `exp (t • (X + Y))` is a limit of products of elements of `H`. -/
theorem lieSet_add_mem (hcl : IsClosed H) (hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H)
    (hX : X ∈ lieSet H) (hY : Y ∈ lieSet H) : X + Y ∈ lieSet H := by
  intro t
  rw [smul_add]
  refine hcl.mem_of_tendsto (tendsto_exp_mul_exp_pow (t • X) (t • Y)) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  refine pow_succ_mem_of_mul_mem hmul (hmul _ ?_ _ ?_) j
  · rw [smul_smul]; exact hX _
  · rw [smul_smul]; exact hY _

/-- If `H` is closed and stable under multiplication, `lieSet H` is stable under subtraction. -/
theorem lieSet_sub_mem (hcl : IsClosed H) (hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H)
    (hX : X ∈ lieSet H) (hY : Y ∈ lieSet H) : X - Y ∈ lieSet H := by
  rw [sub_eq_add_neg]
  exact lieSet_add_mem hcl hmul hX (lieSet_neg_mem hY)

/-- If `H` is stable under multiplication, `lieSet H` is stable under conjugation by an element
`u` of `H` whose inverse `v` lies in `H`. -/
theorem lieSet_conj_mem (hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H) {u v : 𝔸} (hu : u ∈ H)
    (hv : v ∈ H) (huv : u * v = 1) (hvu : v * u = 1) (hX : X ∈ lieSet H) :
    u * X * v ∈ lieSet H := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  intro t
  have h : t • (u * X * v) = ((⟨u, v, huv, hvu⟩ : 𝔸ˣ) : 𝔸) * (t • X) *
      ((⟨u, v, huv, hvu⟩ : 𝔸ˣ)⁻¹ : 𝔸ˣ) := by
    simp
  rw [h, exp_units_conj]
  exact hmul _ (hmul _ hu _ (hX t)) _ hv

/-- If `H` is closed and stable under multiplication, `lieSet H` is stable under the bracket
`X * Y - Y * X`: it is the derivative at `0` of `s ↦ exp (s • X) * Y * exp (-(s • X))`, a curve
in the closed real subspace `lieSet H`. -/
theorem lieSet_bracket_mem (hcl : IsClosed H) (hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H)
    (hX : X ∈ lieSet H) (hY : Y ∈ lieSet H) : X * Y - Y * X ∈ lieSet H := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hZ : ∀ s : ℝ, exp (s • X) * Y * exp (-(s • X)) ∈ lieSet H := by
    intro s
    refine lieSet_conj_mem hmul (hX s) ?_ ?_ ?_ hY
    · have := hX (-s)
      rwa [neg_smul] at this
    · rw [← exp_add_of_commute (Commute.neg_right (Commute.refl _)), add_neg_cancel, exp_zero]
    · rw [← exp_add_of_commute (Commute.neg_left (Commute.refl _)), neg_add_cancel, exp_zero]
  have hd : HasDerivAt (fun s : ℝ => exp (s • X) * Y * exp (-(s • X))) (X * Y - Y * X) 0 := by
    have h1 := hasDerivAt_exp_smul_zero X
    have h2 : HasDerivAt (fun s : ℝ => exp (-(s • X))) (-X) 0 := by
      simpa using hasDerivAt_exp_smul_zero (-X)
    have h := (h1.mul_const Y).mul h2
    simp only [zero_smul, exp_zero, neg_zero, mul_one, one_mul] at h
    have e : X * Y + Y * -X = X * Y - Y * X := by noncomm_ring
    rw [e] at h
    exact h
  refine (isClosed_lieSet hcl).mem_of_tendsto hd.tendsto_slope_zero
    (Eventually.of_forall fun t => ?_)
  apply lieSet_smul_mem
  simp only [zero_add, zero_smul, neg_zero, exp_zero, one_mul, mul_one]
  exact lieSet_sub_mem hcl hmul (hZ t) hY

end Complete

end JonesRep
