/-
The ribbon pairs up to Schubert equivalence and mirror image.
-/
import Canon.Lemmas.Knot.SliceRibbon.Lisca.Chain
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The base fractions of the ribbon pairs

Up to `q ↦ ± q` and `q ↦ ± q⁻¹` modulo `p`, a ribbon pair of odd `p` is `(m², q₀)` with `q₀` of
one of three shapes, `m` possibly negative: `add_dvd` and `sub_odd` are `sub_dvd` and `add_odd` at
`-m`.

## Main results

* `Knot.SliceRibbon.Lisca.IsRibbonPair.exists_baseFraction`: the three shapes.
-/

namespace Knot.SliceRibbon.Lisca

/-- The second number of a ribbon pair is at most the first. -/
theorem IsRibbonPair.le {p q : ℕ} (h : IsRibbonPair p q) : q ≤ p := by
  induction h with
  | succ hk hkm _ => nlinarith
  | pred hk hkm _ => exact (Nat.sub_le _ _).trans (by nlinarith)
  | sub_dvd _ _ hlt => exact hlt.le
  | add_dvd _ _ hlt => exact hlt.le
  | sub_odd _ _ _ hlt => exact hlt.le
  | add_odd _ _ _ hlt => exact hlt.le
  | compl _ _ => exact Nat.sub_le _ _
  | inv _ _ hlt _ _ => exact hlt.le

/-- A ribbon pair of odd `p` is, up to mirror image and Schubert equivalence, one of three base
fractions. -/
theorem IsRibbonPair.exists_baseFraction {p q : ℕ} (h : IsRibbonPair p q) (hp : Odd p) :
    ∃ m q₀ : ℤ, (p : ℤ) = m ^ 2 ∧ Odd m ∧
      ((∃ k, IsCoprime m k ∧ q₀ = m * k + 1) ∨
        (∃ n e : ℤ, 2 * m + 1 = (2 * n + 1) * (2 * e - 1) ∧ q₀ = (2 * n + 1) * (m - 1)) ∨
        ∃ n e : ℤ, Odd n ∧ m = (n + 1) * (2 * e - 1) - 1 ∧ q₀ = (2 * e - 1) * (m + 1)) ∧
      ((p : ℤ) ∣ q - q₀ ∨ (p : ℤ) ∣ q + q₀ ∨ (p : ℤ) ∣ q * q₀ - 1 ∨ (p : ℤ) ∣ q * q₀ + 1) := by
  have odd_of_sq : ∀ {m : ℕ}, Odd (m ^ 2) → Odd (m : ℤ) := fun {m} hm =>
    (Int.odd_coe_nat m).2 ((Nat.odd_pow_iff two_ne_zero).1 hm)
  induction h with
  | @succ m k hk hkm hc =>
    exact ⟨m, (m * k + 1 : ℕ), by push_cast; ring, odd_of_sq hp,
      .inl ⟨k, Nat.isCoprime_iff_coprime.2 hc, by push_cast; ring⟩, .inl (by simp)⟩
  | @pred m k hk hkm hc =>
    refine ⟨m, m * (-(k : ℤ)) + 1, by push_cast; ring, odd_of_sq hp,
      .inl ⟨-k, (Nat.isCoprime_iff_coprime.2 hc).neg_right, rfl⟩, .inr (.inl ?_)⟩
    rw [Nat.cast_sub (by nlinarith)]
    exact ⟨0, by push_cast; ring⟩
  | @sub_dvd m d hd hdm hlt =>
    obtain ⟨c, hc⟩ := hdm
    obtain ⟨⟨n, hn⟩, ⟨e, he⟩⟩ := Nat.odd_mul.1 (hc ▸ odd_two_mul_add_one m)
    subst hn he
    refine ⟨m, (((2 * n + 1) * (m - 1) : ℕ) : ℤ), by push_cast; ring, odd_of_sq hp,
      .inr (.inl ⟨n, e + 1, ?_, ?_⟩), .inl (by simp)⟩
    · have := congrArg (Nat.cast : ℕ → ℤ) hc
      push_cast at this
      linear_combination this
    · have : 1 ≤ m := by
        rcases m with _ | m
        · simp at hp
        · omega
      push_cast [Nat.cast_sub this]
      ring
  | @add_dvd m d hd hdm hlt =>
    have hm : 1 ≤ m := by
      rcases m with _ | m
      · simp at hp
      · omega
    obtain ⟨c, hc⟩ := hdm
    obtain ⟨⟨n, hn⟩, ⟨e, he⟩⟩ := Nat.odd_mul.1 (hc ▸ (show Odd (2 * m - 1) from ⟨m - 1, by omega⟩))
    subst hn he
    refine ⟨-m, -(((2 * n + 1) * (m + 1) : ℕ) : ℤ), by push_cast; ring, (odd_of_sq hp).neg,
      .inr (.inl ⟨n, -e, ?_, ?_⟩), .inr (.inl (by simp))⟩
    · have := congrArg (Nat.cast : ℕ → ℤ) hc
      push_cast [Nat.cast_sub (show 1 ≤ 2 * m by omega)] at this
      linear_combination -this
    · push_cast; ring
  | @sub_odd m d hd ho hdm hlt =>
    have hm : 1 ≤ m := by
      rcases m with _ | m
      · simp at hp
      · omega
    obtain ⟨e, he⟩ := ho
    subst he
    obtain ⟨c, hc⟩ := hdm
    have hce : Even c := (Nat.even_mul.1 (hc ▸
      (show Even (m - 1) from Nat.Odd.sub_odd ((Nat.odd_pow_iff two_ne_zero).1 hp) odd_one))
      ).resolve_left (by simp [parity_simps])
    refine ⟨-m, -(((2 * e + 1) * (m - 1) : ℕ) : ℤ), by push_cast; ring, (odd_of_sq hp).neg,
      .inr (.inr ⟨-c - 1, e + 1, ?_, ?_, ?_⟩), .inr (.inl (by simp))⟩
    · simp [hce, parity_simps]
    · have := congrArg (Nat.cast : ℕ → ℤ) hc
      push_cast [Nat.cast_sub hm] at this
      linear_combination -this
    · push_cast [Nat.cast_sub hm]
      ring
  | @add_odd m d hd ho hdm hlt =>
    obtain ⟨e, he⟩ := ho
    subst he
    obtain ⟨c, hc⟩ := hdm
    have hce : Even c := (Nat.even_mul.1 (hc ▸
      (show Even (m + 1) from ((Nat.odd_pow_iff two_ne_zero).1 hp).add_odd odd_one))
      ).resolve_left (by simp [parity_simps])
    refine ⟨m, (((2 * e + 1) * (m + 1) : ℕ) : ℤ), by push_cast; ring, odd_of_sq hp,
      .inr (.inr ⟨c - 1, e + 1, ?_, ?_, ?_⟩), .inl (by simp)⟩
    · simp [hce, parity_simps]
    · have := congrArg (Nat.cast : ℕ → ℤ) hc
      push_cast at this
      linear_combination this
    · push_cast; ring
  | @compl p q h ih =>
    obtain ⟨m, q₀, hm, ho, hb, hc⟩ := ih hp
    refine ⟨m, q₀, hm, ho, hb, ?_⟩
    rw [Nat.cast_sub h.le]
    rcases hc with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩
    · exact .inr (.inl ⟨1 - c, by linear_combination -hc⟩)
    · exact .inl ⟨1 - c, by linear_combination -hc⟩
    · exact .inr (.inr (.inr ⟨q₀ - c, by linear_combination -hc⟩))
    · exact .inr (.inr (.inl ⟨q₀ - c, by linear_combination -hc⟩))
  | @inv p q q' h h0 hlt hmod ih =>
    obtain ⟨m, q₀, hm, ho, hb, hc⟩ := ih hp
    refine ⟨m, q₀, hm, ho, hb, ?_⟩
    obtain ⟨d, hd⟩ : (p : ℤ) ∣ 1 - q * q' := by
      have := Int.natCast_modEq_iff.2 hmod
      push_cast at this
      exact Int.modEq_iff_dvd.1 this
    rcases hc with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩
    · exact .inr (.inr (.inl ⟨-d - c * q', by linear_combination -hd - (q' : ℤ) * hc⟩))
    · exact .inr (.inr (.inr ⟨d + c * q', by linear_combination hd + (q' : ℤ) * hc⟩))
    · exact .inl ⟨-(c * q') - q₀ * d, by linear_combination -(q₀ : ℤ) * hd - (q' : ℤ) * hc⟩
    · exact .inr (.inl ⟨c * q' + q₀ * d, by linear_combination (q₀ : ℤ) * hd + (q' : ℤ) * hc⟩)

end Knot.SliceRibbon.Lisca
