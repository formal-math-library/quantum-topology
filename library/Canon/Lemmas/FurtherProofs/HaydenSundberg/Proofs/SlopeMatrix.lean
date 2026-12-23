import Mathlib.Algebra.Group.Action.Prod
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.Order.Units
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Automorphisms of a lattice that preserve many slopes

An automorphism of `ℤ × ℤ` that carries infinitely many of the slopes `(1, t n)`, with
`|t n| → ∞`, to slopes of the same form is triangular. It is a sign if it preserves these slopes,
and the exchange of the slopes `(1, t n)` and `(1, g - t n)` if it exchanges them; slopes with
different rates of growth are not exchanged.
-/

open Filter

namespace FurtherProofs.HaydenSundberg

/-- An automorphism of the lattice `ℤ × ℤ` that carries infinitely many of the slopes `(1, t n)`,
where `|t n| → ∞`, to slopes `(1, u n)`, up to sign, is triangular. -/
theorem exists_eq_of_frequently_map_slope {A : (ℤ × ℤ) ≃+ (ℤ × ℤ)} {t u : ℕ → ℤ}
    (ht : Tendsto (fun n => |t n|) atTop atTop)
    (h : ∃ᶠ n in atTop, A (1, t n) = (1, u n) ∨ A (1, t n) = -(1, u n)) :
    ∃ (e f : ℤˣ) (c : ℤ), (∀ d, A d = (e * d.1, c * d.1 + f * d.2)) ∧
      ∃ᶠ n in atTop, c + f * t n = e * u n := by
  obtain ⟨a, c, ha⟩ : ∃ a c, A (1, 0) = (a, c) := ⟨_, _, rfl⟩
  obtain ⟨b, f, hb⟩ : ∃ b f, A (0, 1) = (b, f) := ⟨_, _, rfl⟩
  have hA : ∀ d, A d = (a * d.1 + b * d.2, c * d.1 + f * d.2) := fun d => by
    have : d = d.1 • (1, 0) + d.2 • (0, 1) := by ext <;> simp
    rw [this, map_add, map_zsmul, map_zsmul, ha, hb]
    ext <;> simp [mul_comm]
  have hu : ∀ n, A (1, t n) = (1, u n) ∨ A (1, t n) = -(1, u n) →
      ∃ e : ℤˣ, a + b * t n = e ∧ c + f * t n = e * u n := fun n hn => by
    rw [hA] at hn
    rcases hn with hn | hn
    · exact ⟨1, by simpa using congrArg Prod.fst hn, by simpa using congrArg Prod.snd hn⟩
    · exact ⟨-1, by simpa using congrArg Prod.fst hn, by simpa using congrArg Prod.snd hn⟩
  obtain rfl : b = 0 := by
    by_contra hb0
    obtain ⟨n, hn, hlt⟩ := (h.and_eventually (ht.eventually_gt_atTop (|a| + 1))).exists
    obtain ⟨e, he, -⟩ := hu n hn
    have h1 : |b * t n| ≤ |a| + 1 := by
      rw [show b * t n = e - a by omega]
      refine (abs_sub _ _).trans ?_
      rcases Int.units_eq_one_or e with rfl | rfl <;> simp [add_comm]
    rw [abs_mul] at h1
    nlinarith [Int.one_le_abs hb0, abs_nonneg (t n)]
  obtain ⟨n, hn⟩ := h.exists
  obtain ⟨e, he, -⟩ := hu n hn
  rw [zero_mul, add_zero] at he
  obtain ⟨f', rfl⟩ : ∃ f' : ℤˣ, (f' : ℤ) = f := by
    obtain ⟨d, hd⟩ := A.surjective (0, 1)
    rw [hA] at hd
    have h1 : a * d.1 = 0 := by simpa using congrArg Prod.fst hd
    have h2 : c * d.1 + f * d.2 = 1 := congrArg Prod.snd hd
    rw [he] at h1
    rw [(mul_eq_zero.1 h1).resolve_left e.ne_zero, mul_zero, zero_add] at h2
    exact ⟨⟨f, d.2, h2, mul_comm f _ ▸ h2⟩, rfl⟩
  refine ⟨e, f', c, fun d => by rw [hA, he, zero_mul, add_zero], h.mono fun n hn => ?_⟩
  obtain ⟨e', he', h2⟩ := hu n hn
  rw [zero_mul, add_zero, he] at he'
  exact (Units.ext he').symm ▸ h2

section

variable {A : (ℤ × ℤ) ≃+ (ℤ × ℤ)} {t : ℕ → ℤ} (ht : Tendsto (fun n => |t n|) atTop atTop)

include ht

/-- An automorphism of the lattice that preserves infinitely many slopes up to sign is a sign. -/
theorem exists_eq_smul_of_frequently_map_slope
    (h : ∃ᶠ n in atTop, A (1, t n) = (1, t n) ∨ A (1, t n) = -(1, t n)) :
    ∃ e : ℤˣ, ∀ d, A d = (e : ℤ) • d := by
  obtain ⟨e, f, c, hA, hf⟩ := exists_eq_of_frequently_map_slope ht h
  obtain ⟨n, hn, hlt⟩ := (hf.and_eventually (ht.eventually_gt_atTop |c|)).exists
  have h1 : (e - f : ℤ) * t n = c := by linear_combination -hn
  have h2 : (e - f : ℤ) = 0 := by
    by_contra h0
    rw [← h1, abs_mul] at hlt
    nlinarith [Int.one_le_abs h0, abs_nonneg (t n)]
  rw [h2, zero_mul] at h1
  refine ⟨e, fun d => ?_⟩
  rw [hA, ← h1, zero_mul, zero_add, ← sub_eq_zero.1 h2]
  rfl

/-- An automorphism of the lattice that carries infinitely many slopes `(1, t n)` to the slopes
`(1, g - t n)`, up to sign, is the exchange of these slopes. -/
theorem exists_eq_of_frequently_map_slope_sub {g : ℤ}
    (h : ∃ᶠ n in atTop, A (1, t n) = (1, g - t n) ∨ A (1, t n) = -(1, g - t n)) :
    ∃ e : ℤˣ, ∀ d, A d = (e : ℤ) • (d.1, g * d.1 - d.2) := by
  obtain ⟨e, f, c, hA, hf⟩ := exists_eq_of_frequently_map_slope ht h
  obtain ⟨n, hn, hlt⟩ := (hf.and_eventually (ht.eventually_gt_atTop |e * g - c|)).exists
  have h1 : (e + f : ℤ) * t n = e * g - c := by linear_combination hn
  have h2 : (e + f : ℤ) = 0 := by
    by_contra h0
    rw [← h1, abs_mul] at hlt
    nlinarith [Int.one_le_abs h0, abs_nonneg (t n)]
  rw [h2, zero_mul] at h1
  refine ⟨e, fun d => ?_⟩
  rw [hA]
  ext
  · rfl
  · change _ = e * (g * d.1 - d.2)
    linear_combination d.2 * h2 + d.1 * h1

/-- No automorphism of the lattice carries infinitely many slopes `(1, t n)` to slopes `(1, u n)`,
up to sign, when `|t n|` and `|u n|` grow at different rates. -/
theorem false_of_frequently_map_slope {u : ℕ → ℤ}
    (hu : Tendsto (fun n => |(|t n| - |u n|)|) atTop atTop)
    (h : ∃ᶠ n in atTop, A (1, t n) = (1, u n) ∨ A (1, t n) = -(1, u n)) : False := by
  obtain ⟨e, f, c, -, hf⟩ := exists_eq_of_frequently_map_slope ht h
  obtain ⟨n, hn, hlt⟩ := (hf.and_eventually (hu.eventually_gt_atTop |c|)).exists
  have h1 : ∀ (e : ℤˣ) (x : ℤ), |e * x| = |x| := fun e x => by
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp
  have h2 := abs_abs_sub_abs_le_abs_sub (f * t n : ℤ) (e * u n)
  rw [h1, h1, ← hn, sub_add_cancel_right, abs_neg] at h2
  exact hlt.not_ge h2

end

end FurtherProofs.HaydenSundberg
