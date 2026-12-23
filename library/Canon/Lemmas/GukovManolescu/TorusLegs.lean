import Canon.Lemmas.GukovManolescu.TorusPlumbing.Legs
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Rat.Floor

/-!
# The legs of the plumbing graph of a torus knot

For `s, t ≥ 2` the legs of the plumbing graph of `T(s, t)` are the continued fractions of `-s / s'`
and `-t / t'`, where `0 < s' < s` and `0 < t' < t` solve `t s' ≡ -1` modulo `s` and `s t' ≡ -1`
modulo `t`.  A rational number below `-1` has exactly one continued fraction with entries at most
`-2`, so there is exactly one such pair of legs when `s` and `t` are coprime.

## Main results

* `Plumbing.isTorusKnotLegs_iff`: the legs by the two congruences.
* `Plumbing.existsUnique_isTorusKnotLegs`: they exist and are unique.
-/

namespace Plumbing

/-- The natural numbers with `α t + β s + 1 = s t` are the solutions of the two congruences. -/
private theorem add_one_eq_mul_iff {s t α β : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) :
    α * t + β * s + 1 = s * t ↔ α ∈ Set.Ioo 0 s ∧ β ∈ Set.Ioo 0 t ∧
      (s * β : ℤ) ≡ -1 [ZMOD t] ∧ (t * α : ℤ) ≡ -1 [ZMOD s] := by
  constructor
  · intro h
    have hz : (α : ℤ) * t + β * s + 1 = s * t := by exact_mod_cast h
    have hα : 0 < α := by
      rcases Nat.eq_zero_or_pos α with rfl | h0
      · have : s ∣ 1 := (Nat.dvd_add_right (Dvd.intro_left β rfl)).1
          (show s ∣ β * s + 1 from ⟨t, by linarith⟩)
        exact absurd (Nat.dvd_one.1 this) (by omega)
      · exact h0
    have hβ : 0 < β := by
      rcases Nat.eq_zero_or_pos β with rfl | h0
      · have : t ∣ 1 := (Nat.dvd_add_right (Dvd.intro_left α rfl)).1
          (show t ∣ α * t + 1 from ⟨s, by linarith⟩)
        exact absurd (Nat.dvd_one.1 this) (by omega)
      · exact h0
    refine ⟨⟨hα, lt_of_mul_lt_mul_right (a := t) (by omega) (Nat.zero_le _)⟩,
      ⟨hβ, lt_of_mul_lt_mul_right (a := s) (by rw [mul_comm t]; omega) (Nat.zero_le _)⟩, ?_, ?_⟩
    · exact (Int.modEq_iff_dvd.2 ⟨s - α, by linear_combination hz⟩).symm
    · exact (Int.modEq_iff_dvd.2 ⟨t - β, by linear_combination hz⟩).symm
  · rintro ⟨⟨-, hαs⟩, ⟨-, hβt⟩, h1, h2⟩
    obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.1 h1.symm
    obtain ⟨n, hn⟩ := Int.modEq_iff_dvd.1 h2.symm
    have hcop : IsCoprime (s : ℤ) t := ⟨-β, m, by linear_combination -hm⟩
    obtain ⟨c, hc⟩ := hcop.mul_dvd (z := (α : ℤ) * t + β * s + 1)
      ⟨n + β, by linear_combination hn⟩ ⟨m + α, by linear_combination hm⟩
    have h3 : (α + 1 : ℤ) * t ≤ s * t := by gcongr; exact_mod_cast hαs
    have h4 : (β + 1 : ℤ) * s ≤ t * s := by gcongr; exact_mod_cast hβt
    have h5 : (2 : ℤ) ≤ s := by exact_mod_cast hs
    have h6 : (2 : ℤ) ≤ t := by exact_mod_cast ht
    have h7 : (0 : ℤ) < s * t := by positivity
    have hc1 : c = 1 := by
      refine le_antisymm (Int.lt_add_one_iff.1 (lt_of_mul_lt_mul_left (a := (s * t : ℤ)) ?_ h7.le))
        (Order.one_le_iff_pos.2 (lt_of_mul_lt_mul_left (a := (s * t : ℤ)) ?_ h7.le))
      · rw [← hc]; linarith
      · rw [← hc, mul_zero]; positivity
    rw [hc1, mul_one] at hc
    exact_mod_cast hc

/-- **The legs of the plumbing graph of `T(s, t)`** are the continued fractions, with entries at most
`-2`, of `-s / s'` and `-t / t'`, where `0 < s' < s` and `0 < t' < t` with `s t' ≡ -1` modulo `t` and
`t s' ≡ -1` modulo `s`. -/
theorem isTorusKnotLegs_iff {s t l₁ l₂ : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t)
    {k₁ : Fin (l₁ + 1) → ℤ} {k₂ : Fin (l₂ + 1) → ℤ} :
    IsTorusKnotLegs s t k₁ k₂ ↔ (∀ i, k₁ i ≤ -2) ∧ (∀ i, k₂ i ≤ -2) ∧
      ∃ s' t' : ℕ, s' ∈ Set.Ioo 0 s ∧ t' ∈ Set.Ioo 0 t ∧
        (s * t' : ℤ) ≡ -1 [ZMOD t] ∧ (t * s' : ℤ) ≡ -1 [ZMOD s] ∧
        chainFraction (List.ofFn k₁) = -((s : ℚ) / s') ∧
        chainFraction (List.ofFn k₂) = -((t : ℚ) / t') := by
  simp only [IsTorusKnotLegs, add_one_eq_mul_iff hs ht, and_assoc]

/-- The first entry of a continued fraction with entries at most `-2` is the integral part of its
value, which is an integer only for a single entry. -/
private theorem floor_chainFraction {n : ℕ} (k : Fin (n + 1) → ℤ) (hk : ∀ i, k i ≤ -2) :
    ⌊chainFraction (List.ofFn k)⌋ = k 0 ∧ (chainFraction (List.ofFn k) = k 0 ↔ n = 0) := by
  cases n with
  | zero => simp [chainFraction, chainPair]
  | succ n =>
    have h1 := chainFraction_lt_neg_one (fun i => k i.succ) fun i => hk _
    rw [List.ofFn_succ, chainFraction_cons _ (by linarith)]
    set c := chainFraction (List.ofFn fun i => k i.succ)
    have h2 : c * c⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
    have h3 : c⁻¹ < 0 := inv_neg''.2 (by linarith)
    refine ⟨Int.floor_eq_iff.2 ⟨by linarith, by nlinarith⟩, ?_⟩
    simp only [sub_eq_self, Nat.add_eq_zero_iff, one_ne_zero, and_false, iff_false]
    exact h3.ne

/-- Continued fractions with entries at most `-2` and one value have the same entries. -/
private theorem eq_of_chainFraction_eq : ∀ {n m : ℕ} {k : Fin (n + 1) → ℤ} {l : Fin (m + 1) → ℤ},
    (∀ i, k i ≤ -2) → (∀ i, l i ≤ -2) →
      chainFraction (List.ofFn k) = chainFraction (List.ofFn l) →
        (⟨n, k⟩ : Σ n, Fin (n + 1) → ℤ) = ⟨m, l⟩ := by
  intro n
  induction n with
  | zero =>
    intro m k l hk hl h
    obtain ⟨hk1, hk2⟩ := floor_chainFraction k hk
    obtain ⟨hl1, hl2⟩ := floor_chainFraction l hl
    have h0 : k 0 = l 0 := by rw [← hk1, ← hl1, h]
    obtain rfl : m = 0 := hl2.1 (by rw [← h, ← h0, hk2.2 rfl])
    exact congrArg _ (funext fun i => by rw [Fin.fin_one_eq_zero i, h0])
  | succ n ih =>
    intro m k l hk hl h
    obtain ⟨hk1, hk2⟩ := floor_chainFraction k hk
    obtain ⟨hl1, hl2⟩ := floor_chainFraction l hl
    have h0 : k 0 = l 0 := by rw [← hk1, ← hl1, h]
    cases m with
    | zero => exact absurd (hk2.1 (by rw [h, h0, hl2.2 rfl])) (by omega)
    | succ m =>
      have h1 := chainFraction_lt_neg_one (fun i => k i.succ) fun i => hk _
      have h2 := chainFraction_lt_neg_one (fun i => l i.succ) fun i => hl _
      rw [List.ofFn_succ, List.ofFn_succ (f := l), chainFraction_cons _ (by linarith),
        chainFraction_cons _ (by linarith), h0, sub_right_inj, inv_inj] at h
      obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 (ih (fun i => hk _) (fun i => hl _) h)
      rw [← Fin.cons_self_tail k, ← Fin.cons_self_tail l, h0]
      exact congrArg (fun f : Fin (n + 1) → ℤ =>
        (⟨n + 1, Fin.cons (l 0) f⟩ : Σ n, Fin (n + 1) → ℤ)) (eq_of_heq h3)

/-- A rational number below `-1` has a continued fraction with entries at most `-2`. -/
private theorem exists_chainFraction_eq (x : ℚ) (hx : x < -1) :
    ∃ (n : ℕ) (k : Fin (n + 1) → ℤ), (∀ i, k i ≤ -2) ∧ chainFraction (List.ofFn k) = x := by
  induction hd : x.den using Nat.strong_induction_on generalizing x with
  | _ d ih =>
    have hf : ⌊x⌋ ≤ -2 := by
      have := Int.floor_lt.2 (show x < ((-1 : ℤ) : ℚ) by simpa using hx)
      omega
    rcases eq_or_lt_of_le (Int.floor_le x) with h | h
    · exact ⟨0, fun _ => ⌊x⌋, fun _ => hf, by simpa [chainFraction, chainPair] using h⟩
    · have h1 : 0 < Int.fract x := by rw [Int.fract]; linarith
      have h2 := Rat.num_lt_denom_iff.2 (Int.fract_lt_one x)
      obtain ⟨n, k, hk, hkx⟩ := ih (-(Int.fract x)⁻¹).den (by
        rw [Rat.den_neg_eq_den, Rat.den_inv_of_ne_zero h1.ne', ← hd, ← Rat.den_intFract x]
        have := Rat.num_pos.2 h1
        omega) (-(Int.fract x)⁻¹) (by
        rw [neg_lt_neg_iff, one_lt_inv₀ h1]
        exact Int.fract_lt_one x) rfl
      refine ⟨n + 1, Fin.cons ⌊x⌋ k, Fin.cases hf hk, ?_⟩
      rw [List.ofFn_cons, chainFraction_cons _ (by rw [hkx]; exact neg_ne_zero.2 (inv_ne_zero h1.ne')),
        hkx, inv_neg, inv_inv, sub_neg_eq_add, Int.floor_add_fract]

/-- **Coprime `s, t ≥ 2` have exactly one pair of legs.** -/
theorem existsUnique_isTorusKnotLegs {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) (hst : s.Coprime t) :
    ∃! k : (Σ n : ℕ, Fin (n + 1) → ℤ) × (Σ n : ℕ, Fin (n + 1) → ℤ),
      IsTorusKnotLegs s t k.1.2 k.2.2 := by
  obtain ⟨α, β, hα, hαs, -, hβ, hβt, -, he⟩ := exists_leg_numerators hs ht hst
  have hlt : ∀ {a b : ℕ}, 0 < a → a < b → -((b : ℚ) / a) < -1 := fun ha hab => by
    rw [neg_lt_neg_iff, one_lt_div (by exact_mod_cast ha)]
    exact_mod_cast hab
  obtain ⟨n, k, hk, hkx⟩ := exists_chainFraction_eq _ (hlt hα hαs)
  obtain ⟨m, l, hl, hlx⟩ := exists_chainFraction_eq _ (hlt hβ hβt)
  refine ⟨(⟨n, k⟩, ⟨m, l⟩), ⟨hk, hl, α, β, he, hkx, hlx⟩, ?_⟩
  rintro ⟨⟨n', k'⟩, ⟨m', l'⟩⟩ ⟨hk', hl', α', β', he', hkx', hlx'⟩
  dsimp only at hk' hl' hkx' hlx'
  have hcop : IsCoprime (s : ℤ) t := Nat.isCoprime_iff_coprime.2 hst
  have hz : ((α : ℤ) - α') * t = (β' - β) * s := by
    have h1 : (α : ℤ) * t + β * s + 1 = s * t := by exact_mod_cast he
    have h2 : (α' : ℤ) * t + β' * s + 1 = s * t := by exact_mod_cast he'
    linear_combination h1 - h2
  obtain ⟨⟨-, hαs'⟩, -, -⟩ := (add_one_eq_mul_iff hs ht).1 he'
  have hαα : (α : ℤ) - α' = 0 := Int.eq_zero_of_abs_lt_dvd
    (hcop.dvd_of_dvd_mul_right ⟨β' - β, by rw [hz, mul_comm]⟩) (abs_lt.2 ⟨by omega, by omega⟩)
  obtain rfl : α = α' := by omega
  obtain rfl : β = β' := by
    have : (β' - β : ℤ) * s = 0 := by rw [← hz, hαα, zero_mul]
    have := (mul_eq_zero.1 this).resolve_right (by omega)
    omega
  exact Prod.ext (eq_of_chainFraction_eq hk' hk (hkx'.trans hkx.symm))
    (eq_of_chainFraction_eq hl' hl (hlx'.trans hlx.symm))

end Plumbing
