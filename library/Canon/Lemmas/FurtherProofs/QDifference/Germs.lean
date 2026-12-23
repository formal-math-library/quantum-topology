import Mathlib.Analysis.Meromorphic.Order

/-!
# Sequences that are meromorphic functions of a power

The coefficients of a linear `q`-difference equation form a ring of sequences: those that are given,
for large `n`, by a function of `θ ^ (2 * n)` that is meromorphic at zero.  Such a sequence is
eventually zero or has the growth of a monomial.

## Main definition

* `FurtherProofs.QDifference.germs`: the ring of these sequences.

## Main results

* `FurtherProofs.QDifference.exists_analytic_factor`
* `FurtherProofs.QDifference.eventually_eq_zero_or_tendsto`
-/

open Filter Topology Finset

namespace FurtherProofs.QDifference

variable {K : Type*} [NontriviallyNormedField K] {θ : Kˣ}

/-- The powers of `θ` approach zero without reaching it. -/
theorem tendsto_pow_two_mul (hθ : ‖(θ : K)‖ < 1) :
    Tendsto (fun n : ℕ => (θ : K) ^ (2 * n)) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => pow_ne_zero _ θ.ne_zero⟩
  exact (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hθ).comp
    (tendsto_id.const_mul_atTop' two_pos)

/-- The ring of all sequences `a` such that `a n`, for large `n`, is the value at `θ ^ (2 * n)` of a
function that is meromorphic at zero. -/
def germs (θ : Kˣ) : Subring (ℕ → K) where
  carrier := {a | ∃ φ : K → K, MeromorphicAt φ 0 ∧ ∀ᶠ n in atTop, a n = φ ((θ : K) ^ (2 * n))}
  mul_mem' := by
    rintro a b ⟨φ, hφ, ha⟩ ⟨ψ, hψ, hb⟩
    exact ⟨φ * ψ, hφ.mul hψ, (ha.and hb).mono fun n h => by rw [Pi.mul_apply, h.1, h.2]; rfl⟩
  one_mem' := ⟨fun _ => 1, .const 1 0, .of_forall fun _ => rfl⟩
  add_mem' := by
    rintro a b ⟨φ, hφ, ha⟩ ⟨ψ, hψ, hb⟩
    exact ⟨φ + ψ, hφ.add hψ, (ha.and hb).mono fun n h => by rw [Pi.add_apply, h.1, h.2]; rfl⟩
  zero_mem' := ⟨fun _ => 0, .const 0 0, .of_forall fun _ => rfl⟩
  neg_mem' := by
    rintro a ⟨φ, hφ, ha⟩
    exact ⟨-φ, hφ.neg, ha.mono fun n h => by rw [Pi.neg_apply, h]; rfl⟩

/-- Membership in the ring `germs θ`. -/
theorem mem_germs {a : ℕ → K} : a ∈ germs θ ↔
    ∃ φ : K → K, MeromorphicAt φ 0 ∧ ∀ᶠ n in atTop, a n = φ ((θ : K) ^ (2 * n)) :=
  Iff.rfl

/-- The ring is closed under inverses, with the convention that the inverse of zero is zero. -/
theorem inv_mem_germs {a : ℕ → K} (ha : a ∈ germs θ) : a⁻¹ ∈ germs θ := by
  obtain ⟨φ, hφ, ha⟩ := ha
  exact ⟨φ⁻¹, hφ.inv, ha.mono fun n h => by rw [Pi.inv_apply, h]; rfl⟩

/-- Membership depends only on the late members of a sequence. -/
theorem mem_germs_congr {a b : ℕ → K} (ha : a ∈ germs θ) (h : a =ᶠ[atTop] b) : b ∈ germs θ := by
  obtain ⟨φ, hφ, ha⟩ := ha
  exact ⟨φ, hφ, (ha.and h).mono fun n h => by rw [← h.2, h.1]⟩

/-- Composition with a multiplication. -/
theorem meromorphicAt_comp_mul {φ : K → K} (hφ : MeromorphicAt φ 0) (c : K) :
    MeromorphicAt (fun z => φ (c * z)) 0 := by
  have h : MeromorphicAt φ (c * 0) := by rwa [mul_zero]
  exact h.comp_analyticAt (g := fun z => c * z) (by fun_prop)

/-- The ring is closed under shifts. -/
theorem shift_mem_germs {a : ℕ → K} (ha : a ∈ germs θ) (k : ℕ) :
    (fun n => a (n + k)) ∈ germs θ := by
  obtain ⟨φ, hφ, ha⟩ := ha
  refine ⟨_, meromorphicAt_comp_mul hφ ((θ : K) ^ (2 * k)), ?_⟩
  filter_upwards [(tendsto_add_atTop_nat k).eventually ha] with n hn
  rw [hn, ← pow_add]
  congr 2
  ring

/-- The ring is closed under the backward shift. -/
theorem unshift_mem_germs {a : ℕ → K} (ha : a ∈ germs θ) :
    (fun n => a (n - 1)) ∈ germs θ := by
  obtain ⟨φ, hφ, ha⟩ := ha
  refine ⟨_, meromorphicAt_comp_mul hφ ((θ : K) ^ 2)⁻¹, ?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 1).eventually ha, eventually_ge_atTop 1] with n hn h1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h1
  rw [hn, Nat.add_sub_cancel, mul_add, pow_add, mul_one, mul_comm (((θ : K) ^ 2)⁻¹),
    mul_inv_cancel_right₀ (pow_ne_zero _ θ.ne_zero)]

/-- Passing to a root of `θ` enlarges the ring. -/
theorem germs_le_germs {θ' : Kˣ} {e : ℕ} (he : e ≠ 0) (h : θ' ^ e = θ) : germs θ ≤ germs θ' := by
  rintro a ⟨φ, hφ, ha⟩
  have h0 : MeromorphicAt φ ((fun z : K => z ^ e) 0) := by
    simpa [he] using hφ
  refine ⟨_, h0.comp_analyticAt (g := fun z : K => z ^ e) (by fun_prop), ha.mono fun n hn => ?_⟩
  rw [hn, ← h, Function.comp_apply, Units.val_pow_eq_pow_val, ← pow_mul, ← pow_mul]
  congr 2
  ring

/-- The members of a sequence of the ring are the product of a power of `θ ^ (2 * n)` and of the
value of an analytic function, which vanishes identically or does not vanish at zero. -/
theorem exists_analytic_factor (hθ : ‖(θ : K)‖ < 1) {a : ℕ → K} (ha : a ∈ germs θ) :
    ∃ (m : ℤ) (g : K → K), AnalyticAt K g 0 ∧ (g 0 ≠ 0 ∨ g = 0) ∧
      ∀ᶠ n : ℕ in atTop, a n = ((θ : K) ^ (2 * n)) ^ m * g ((θ : K) ^ (2 * n)) := by
  obtain ⟨φ, hφ, ha⟩ := ha
  have hlim := tendsto_pow_two_mul hθ
  cases hx : meromorphicOrderAt φ 0 with
  | top =>
    refine ⟨0, 0, analyticAt_const, Or.inr rfl, ?_⟩
    filter_upwards [ha, hlim.eventually (meromorphicOrderAt_eq_top_iff.1 hx)] with n h1 h2
    rw [h1, h2, Pi.zero_apply, mul_zero]
  | coe x =>
    obtain ⟨g, hg, hg0, h⟩ := (meromorphicOrderAt_eq_int_iff hφ).1 hx
    refine ⟨x, g, hg, Or.inl hg0, ?_⟩
    filter_upwards [ha, hlim.eventually h] with n h2 h3
    rw [h2, h3, sub_zero, smul_eq_mul]

/-- A sequence of the ring is eventually zero or has the growth of a monomial. -/
theorem eventually_eq_zero_or_tendsto (hθ : ‖(θ : K)‖ < 1) {a : ℕ → K} (ha : a ∈ germs θ) :
    (∀ᶠ n in atTop, a n = 0) ∨ ∃ (x : ℤ) (β : Kˣ),
      Tendsto (fun n : ℕ => a n / ((θ ^ (2 * x * n) * β : Kˣ) : K)) atTop (𝓝 1) := by
  obtain ⟨x, g, hg, hg0 | rfl, h⟩ := exists_analytic_factor hθ ha
  · refine Or.inr ⟨x, Units.mk0 _ hg0, ?_⟩
    have h1 : Tendsto (fun n : ℕ => g ((θ : K) ^ (2 * n)) / g 0) atTop (𝓝 1) := by
      rw [← div_self hg0]
      exact (hg.continuousAt.tendsto.comp
        ((tendsto_pow_two_mul hθ).mono_right nhdsWithin_le_nhds)).div_const _
    refine h1.congr' ?_
    filter_upwards [h] with n h2
    rw [h2, Units.val_mul, Units.val_mk0, Units.val_zpow_eq_zpow_val, ← zpow_natCast, ← zpow_mul]
    have h4 : (θ : K) ^ (((2 * n : ℕ) : ℤ) * x) = (θ : K) ^ (2 * x * (n : ℤ)) := by
      congr 1
      push_cast
      ring
    rw [h4, mul_div_mul_left _ _ (zpow_ne_zero _ θ.ne_zero)]
  · exact Or.inl (h.mono fun n hn => by rw [hn, Pi.zero_apply, mul_zero])

end FurtherProofs.QDifference
