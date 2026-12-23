/-
The ends of the edge of the pairing.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Pairing

/-!
# The ends of the edge of the pairing

The edge of the pairing joins two discs, and the corners of a missing edge are two corners of one
disc that are no neighbours.

## Main results

* `FurtherNotions.CircleCap.IsPresent.not_sameCycle_opposite`: the edge joins two discs.
* `FurtherNotions.CircleCap.IsPivot.sameCycle`, `FurtherNotions.CircleCap.IsPivot.ne`: the corners of the
  missing edge.
-/

namespace FurtherNotions.CircleCap

open Equiv Perm ChainFactorization

variable {σ τ : Perm ℕ} {s b c r x y e : ℕ}

/-- The points of a finite cycle. -/
theorem exists_pow_of_sameCycle {g : Perm ℕ} {n : ℕ} (hn : (g ^ (n + 1)) x = x)
    (h : g.SameCycle x y) : ∃ m ≤ n, (g ^ m) x = y := by
  obtain ⟨i, rfl⟩ := h
  have h₀ : (0 : ℤ) < (n + 1 : ℕ) := by positivity
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg i h₀.ne')
  refine ⟨m, ?_, ?_⟩
  · have := Int.emod_lt_of_pos i h₀
    omega
  · conv_rhs => rw [← Int.emod_add_mul_ediv i (n + 1 : ℕ), hm]
    rw [zpow_add, zpow_mul, Perm.mul_apply, zpow_natCast, zpow_natCast,
      zpow_apply_eq_self_of_apply_eq_self hn]

/-- A disc that touches the circle only at one corner or at two neighbours. -/
theorem IsFirst.eq_or_eq {g : Perm ℕ} {P : ℕ → Prop} (h : IsFirst g P e r) (hr : g r = e)
    (hx : g.SameCycle e x) (hP : P x) : x = e ∨ x = r := by
  obtain ⟨n, rfl, -, h₂⟩ := h
  obtain ⟨m, hm, rfl⟩ := exists_pow_of_sameCycle (n := n + 1)
    (by rwa [pow_succ', Perm.mul_apply]) hx
  cases m with
  | zero => exact Or.inl rfl
  | succ m =>
    by_contra! hc
    exact h₂ m (by
      by_contra hmn
      obtain rfl : m = n := by omega
      exact hc.2 rfl) hP

/-- **The edge of the pairing joins two discs.** -/
theorem IsPresent.not_sameCycle_opposite (h : IsPresent σ τ s r) (ha : IsAlone σ τ s)
    (hτ : ∀ x, τ (τ x) = x) : ¬ σ.SameCycle r (τ r) := by
  have hs := ha.opposite_self
  intro hc
  cases h with
  | outer e hcol he hr hre =>
    have heS : e ∈ rim σ τ s := he.sameCycle
    have hrs : r ≠ s := by
      rintro rfl
      refine hcol ⟨hre ▸ he.prop, fun x hx hrx => ?_⟩
      rw [← sameCycle_apply_left, hre] at hrx
      rw [hre]
      exact (hr.eq_or_eq hre hrx hx).symm
    have h₁ : τ r ≠ r := fun e => hrs (ha.eq_of_opposite r hr.prop e)
    have h₂ : τ r ∈ rim σ τ s := by rwa [opposite_mem_rim_iff hτ, hre]
    rw [← sameCycle_apply_left, hre] at hc
    have h₃ := (hr.eq_or_eq hre hc h₂).resolve_right h₁
    have h₄ : (σ * τ) e = e := by rw [Perm.mul_apply, ← h₃, hτ, hre, h₃]
    have h₅ : s = e := SameCycle.eq_of_right heS h₄
    rw [← h₅, ← hτ r] at h₃
    exact hrs (by rw [← hτ r, ← hτ (τ r), h₃, hs])
  | inner hcol hr hrs h₃ hk =>
    have hσr : σ (σ r) = τ (σ s) := σ.injective (h₃.trans hr.symm)
    obtain ⟨m, hm, h₄⟩ := exists_pow_of_sameCycle (n := 2) h₃ hc
    have hrS : r ∈ rim σ τ s := hr ▸ next_mem_rim_iff.2 (next_self_mem_rim hs)
    interval_cases m
    · exact hrs (ha.eq_of_opposite r hrS h₄.symm)
    · rw [pow_one] at h₄
      have h₅ := next_mem_rim_iff.2 hrS
      rw [← h₄, hσr, opposite_mem_rim_iff hτ] at h₅
      exact hcol.1 h₅
    · rw [pow_two, Perm.mul_apply] at h₄
      have h₅ : s = τ r := σ.injective ((τ.injective (hσr.symm.trans h₄)).trans (h₄ ▸ h₃).symm)
      exact hrs (by rw [← hτ r, ← h₅, hs])

/-- The corners of the missing edge lie on one disc and are no neighbours. -/
theorem IsPivot.sameCycle (h : IsPivot σ τ s b c) : σ.SameCycle b c ∧ σ b ≠ c ∧ σ c ≠ b := by
  cases h with
  | outer hcol he hb h =>
    exact ⟨hb.sameCycle.symm, h, fun e => he.prop (e ▸ hb.prop)⟩
  | inner hcol hb hbs ho h =>
    have hbc : σ (σ c) = b := by rw [ho, hb]
    refine ⟨SameCycle.symm ?_, fun e => h (by rw [e, hbc]), fun e => h ?_⟩
    · rw [← hbc, sameCycle_apply_right, sameCycle_apply_right]
    · rw [e] at hbc
      rw [hbc, hbc, hbc]

/-- The corners of the missing edge are different if no disc is a strip. -/
theorem IsPivot.ne (h : IsPivot σ τ s b c) (hs : τ s = s) (hτ : ∀ x, τ (τ x) = x)
    (h₂ : ∀ x, ¬ σ.SameCycle x (τ x) → σ (σ x) ≠ x) : b ≠ c := by
  cases h with
  | outer hcol he hb h =>
    rintro rfl
    obtain ⟨y, hy, hyb⟩ := symm_mem_rim hτ hs he
    obtain ⟨n, hn, -, hn'⟩ := hb
    obtain ⟨m, hm, rfl⟩ := exists_pow_of_sameCycle hn
      (show σ.SameCycle b y by rw [← hyb, sameCycle_apply_left])
    cases m with
    | zero => exact h hyb
    | succ m => exact hn' m hm hy
  | inner hcol hb hbs ho h =>
    rintro rfl
    rw [← ho] at hb
    have hss : σ s ≠ σ b := fun e => hbs (σ.injective e).symm
    refine h₂ (σ b) (fun hc => ?_) (by rw [hb])
    have hτb : τ (σ b) = σ s := by rw [ho, hτ]
    rw [hτb] at hc
    obtain ⟨m, hm, h₃⟩ := exists_pow_of_sameCycle (n := 1) (by rw [pow_two, Perm.mul_apply, hb]) hc
    interval_cases m
    · exact hss h₃.symm
    · rw [pow_one, hb] at h₃
      have h₄ : s = σ b := σ.injective (by rw [hb, h₃])
      rw [← h₄, hs] at hτb
      exact hbs (by rw [h₃, ← hτb])

end FurtherNotions.CircleCap
