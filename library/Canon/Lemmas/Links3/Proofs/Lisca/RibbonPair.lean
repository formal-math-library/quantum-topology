/-
The pairs of the ribbon families with an odd numerator are Lisca's fractions with an odd numerator.
-/
import Canon.Lemmas.Knot.SliceRibbon.Lisca.Chain
import Canon.Published3.Lisca.RibbonFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Zify

/-!
# The pairs of the ribbon families

The proof that slice two-bridge knots are ribbon describes Lisca's family of fractions by pairs of
natural numbers.  It does not ask that the fractions be in lowest terms with `p > q > 0`, as this
follows from the three types, except for the pairs `(1, 0)` and `(1, 1)`.  Two-bridge knots have odd
`p`, and so the pairs leave out the fractions `m² / (m k ± 1)` with an even number `m`, for the `k`
that have the greatest common divisor `2` with it.

## Main results

* `Published3.Links.LiscaRibbonPair.ribbonFamily_of_isRibbonPair`: the pairs with `p ≠ 1` belong to
  Lisca's family.
* `Published3.Links.LiscaRibbonPair.isRibbonPair_iff`: the two families agree for odd `p ≠ 1`.
* `Published3.Links.LiscaRibbonPair.isRibbonPair_one_iff`: the pairs with `p = 1`.
-/

namespace Published3.Links.LiscaRibbonPair

open Knot.SliceRibbon

/-- The members `p / q` of the family have `0 < q < p`. -/
theorem lt_of_ribbonFamily {p q : ℤ} (h : Published3.Lisca.RibbonFamily p q) : 0 < q ∧ q < p := by
  induction h with
  | initial h => exact ⟨h.1, h.2.1⟩
  | complement _ ih => omega
  | inverse _ h0 h1 => exact ⟨h0, h1⟩

/-- The family has no member with `p = 1`. -/
theorem not_ribbonFamily_one (q : ℤ) : ¬ Published3.Lisca.RibbonFamily 1 q := fun h => by
  have := lt_of_ribbonFamily h
  omega

/-- The pairs with `p = 1` are `(1, 0)` and `(1, 1)`. -/
theorem isRibbonPair_one_iff {q : ℕ} : Lisca.IsRibbonPair 1 q ↔ q = 0 ∨ q = 1 := by
  have h0 : Lisca.IsRibbonPair 1 0 := .sub_dvd (m := 1) (d := 3) (by simp) (by simp) (by simp)
  have hle : ∀ {p q}, Lisca.IsRibbonPair p q → q ≤ p := fun h => by
    cases h with
    | succ hk hkm => nlinarith
    | pred hk hkm => exact (Nat.sub_le _ _).trans (by nlinarith)
    | sub_dvd _ _ h | add_dvd _ _ h | sub_odd _ _ _ h | add_odd _ _ _ h => exact h.le
    | compl => exact Nat.sub_le _ _
    | inv _ _ h => exact h.le
  refine ⟨fun h => Nat.le_one_iff_eq_zero_or_eq_one.1 (hle h), ?_⟩
  rintro (rfl | rfl)
  exacts [h0, h0.compl]

/-- The fractions of the three types are in lowest terms. -/
theorem ribbonFamily_sq {m ε q : ℤ} (hm : 0 < m) (hε : ε = 1 ∨ ε = -1) (h0 : 0 < q)
    (h1 : q < m ^ 2) (h : (∃ k, 0 < k ∧ k < m ∧ IsCoprime m k ∧ q = m * k + ε) ∨
      (∃ d, 1 < d ∧ d ∣ 2 * m - ε ∧ q = d * (m + ε)) ∨
      ∃ d, 1 < d ∧ Odd d ∧ d ∣ m + ε ∧ q = d * (m + ε)) :
    Published3.Lisca.RibbonFamily (m ^ 2) q := by
  refine .initial ⟨h0, h1, IsCoprime.pow_left ?_, m, ε, hm, rfl, hε,
    h.imp_left fun ⟨k, hk, hkm, hc, hq⟩ => ⟨k, hk, hkm, .inl hc, hq⟩⟩
  have hs : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> rfl
  rcases h with ⟨k, -, -, -, rfl⟩ | ⟨d, -, ⟨e, he⟩, rfl⟩ | ⟨d, -, -, ⟨e, he⟩, rfl⟩
  · exact ⟨-(k * ε), ε, by linear_combination hs⟩
  · exact ⟨2 * m + ε, -e, by linear_combination (m + ε) * he + hs⟩
  · exact ⟨-m - 2 * ε, e, by linear_combination -(m + ε) * he + hs⟩

/-- A positive square other than one is the square of a number that is at least two. -/
private theorem one_lt {m n : ℕ} (h1 : m ^ 2 ≠ 1) (h : n < m ^ 2) : 1 < m :=
  Nat.one_lt_iff_ne_zero_and_ne_one.2
    ⟨fun h0 => by simp [h0] at h, fun h0 => by simp [h0] at h1⟩

/-- The pairs of the ribbon families belong to Lisca's family, apart from `(1, 0)` and `(1, 1)`. -/
theorem ribbonFamily_of_isRibbonPair {p q : ℕ} (hp : p ≠ 1) (h : Lisca.IsRibbonPair p q) :
    Published3.Lisca.RibbonFamily p q := by
  induction h with
  | @succ m k hk hkm hc =>
    push_cast
    exact ribbonFamily_sq (by omega) (.inl rfl) (by positivity) (by nlinarith)
      (.inl ⟨k, by omega, by omega, Nat.isCoprime_iff_coprime.2 hc, rfl⟩)
  | @pred m k hk hkm hc =>
    rw [Nat.cast_sub (by nlinarith)]
    push_cast
    exact ribbonFamily_sq (by omega) (.inr rfl) (by nlinarith) (by nlinarith)
      (.inl ⟨k, by omega, by omega, Nat.isCoprime_iff_coprime.2 hc, rfl⟩)
  | @sub_dvd m d hd hdm hlt =>
    have hm := one_lt hp hlt
    zify [hm.le] at hd hm hdm hlt ⊢
    exact ribbonFamily_sq (by omega) (.inr rfl) (by nlinarith) hlt (.inr (.inl ⟨d, hd, hdm, rfl⟩))
  | @add_dvd m d hd hdm hlt =>
    have hm := one_lt hp hlt
    zify [show 1 ≤ 2 * m by omega] at hd hm hdm hlt ⊢
    exact ribbonFamily_sq (by omega) (.inl rfl) (by nlinarith) hlt (.inr (.inl ⟨d, hd, hdm, rfl⟩))
  | @sub_odd m d hd ho hdm hlt =>
    have hm := one_lt hp hlt
    zify [hm.le] at hd hm hdm hlt ⊢
    exact ribbonFamily_sq (by omega) (.inr rfl) (by nlinarith) hlt
      (.inr (.inr ⟨d, hd, (Int.odd_coe_nat d).2 ho, hdm, rfl⟩))
  | @add_odd m d hd ho hdm hlt =>
    have hm := one_lt hp hlt
    zify at hd hm hdm hlt ⊢
    exact ribbonFamily_sq (by omega) (.inl rfl) (by nlinarith) hlt
      (.inr (.inr ⟨d, hd, (Int.odd_coe_nat d).2 ho, hdm, rfl⟩))
  | compl _ ih =>
    have h := ih hp
    rw [Nat.cast_sub (by have := lt_of_ribbonFamily h; omega)]
    exact h.complement
  | inv _ h0 h1 h2 ih =>
    exact (ih hp).inverse (by omega) (by omega) (by exact_mod_cast Int.natCast_modEq_iff.2 h2)

/-- For odd `p ≠ 1` the pairs of the ribbon families are the fractions of Lisca's family.  For even
`p` the family has more members, such as `100 / 39`. -/
theorem isRibbonPair_iff {p q : ℕ} (hp : p ≠ 1) (ho : Odd p) :
    Lisca.IsRibbonPair p q ↔ Published3.Lisca.RibbonFamily p q := by
  refine ⟨ribbonFamily_of_isRibbonPair hp, ?_⟩
  generalize hP : (p : ℤ) = P
  generalize hQ : (q : ℤ) = Q
  intro h
  induction h generalizing q with
  | initial h =>
    obtain ⟨h0, h1, -, m, ε, hm, rfl, hε, h⟩ := h
    subst hQ
    lift m to ℕ using hm.le
    obtain rfl : p = m ^ 2 := by exact_mod_cast hP
    have hm' := one_lt hp (by exact_mod_cast h1)
    rcases h with ⟨k, hk, hkm, hc, hq⟩ | ⟨d, hd, hdm, hq⟩ | ⟨d, hd, ho, hdm, hq⟩
    · lift k to ℕ using hk.le
      replace hc : m.Coprime k := by
        rcases hc with hc | hc
        · exact Nat.isCoprime_iff_coprime.1 hc
        · have hg : m.gcd k = 2 := by simpa using hc
          have h2 : 2 ∣ m := by
            rw [← hg]
            exact Nat.gcd_dvd_left m k
          exact absurd (dvd_pow h2 two_ne_zero) ho.not_two_dvd_nat
      rcases hε with rfl | rfl
      · obtain rfl : q = m * k + 1 := by exact_mod_cast hq
        exact .succ (by omega) (by omega) hc
      · obtain rfl : q = m * k - 1 := by omega
        exact .pred (by omega) (by omega) hc
    · lift d to ℕ using by omega
      rcases hε with rfl | rfl
      · obtain rfl : q = d * (m + 1) := by exact_mod_cast hq
        exact .add_dvd (by omega) (by zify [show 1 ≤ 2 * m by omega]; exact hdm)
          (by exact_mod_cast h1)
      · obtain rfl : q = d * (m - 1) := by zify [hm'.le]; exact hq
        exact .sub_dvd (by omega) (by zify; exact hdm) (by exact_mod_cast h1)
    · lift d to ℕ using by omega
      rw [Int.odd_coe_nat] at ho
      rcases hε with rfl | rfl
      · obtain rfl : q = d * (m + 1) := by exact_mod_cast hq
        exact .add_odd (by omega) ho (by zify; exact hdm) (by exact_mod_cast h1)
      · obtain rfl : q = d * (m - 1) := by zify [hm'.le]; exact hq
        exact .sub_odd (by omega) ho (by zify [hm'.le]; exact hdm) (by exact_mod_cast h1)
  | @complement Q h ih =>
    have hQ' := lt_of_ribbonFamily h
    lift Q to ℕ using hQ'.1.le
    obtain rfl : q = p - Q := by omega
    exact (ih rfl).compl
  | @inverse Q Q' h h0 h1 h2 ih =>
    have hQ' := lt_of_ribbonFamily h
    lift Q to ℕ using hQ'.1.le
    subst hP hQ
    exact (ih rfl).inv (by omega) (by omega) (Int.natCast_modEq_iff.1 (by exact_mod_cast h2))

end Published3.Links.LiscaRibbonPair
