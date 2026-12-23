/-
Two-variable series whose coefficients are integral series in rational powers of `q`.
-/
import Canon.Lemmas.GukovManolescu.TwoPowerIntegral
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Two-variable series in `2^{-c} q^Δ ℤ[x^{1/2}, x^{-1/2}]((q))`

A series `∑_k F_k(q) x^{k/2}` is `2^{-c} q^Δ` times a Laurent series in `q` with coefficients in
the Laurent polynomials in `x^{1/2}` exactly when each `F_k` lies in `2^{-c} q^Δ ℤ((q))`, the
exponents of all the `F_k` have one lower bound and each power of `q` stands in finitely many `F_k`.

## Main results

* `GukovManolescu.forall_isTwoPowerIntegral_iff`
-/

open HahnSeries LaurentPolynomial

namespace GukovManolescu

/-- **Two-variable series.**  The coefficients `F_k(q)` of the powers `x^{k/2}` lie in
`2^{-c} q^Δ ℤ((q))`, with one lower bound for the exponents and finitely many of them for each power
of `q`, exactly when `∑_k F_k(q) x^{k/2}` lies in `2^{-c} q^Δ ℤ[x^{1/2}, x^{-1/2}]((q))`. -/
theorem forall_isTwoPowerIntegral_iff {c : ℕ} {Δ : ℚ} {F : ℤ → HahnSeries ℚ ℚ} :
    ((∀ k, IsTwoPowerIntegral c Δ (F k)) ∧ (∃ N, ∀ k e, (F k).coeff e ≠ 0 → N ≤ e) ∧
        ∀ e, {k | (F k).coeff e ≠ 0}.Finite) ↔
      ∃ G : LaurentSeries ℤ[T;T⁻¹], ∀ k e, (∀ a : ℤ, e = Δ + a →
        (F k).coeff e = ((G.coeff a).coeff k : ℚ) / 2 ^ c) ∧
          ((∀ a : ℤ, e ≠ Δ + a) → (F k).coeff e = 0) := by
  constructor
  · rintro ⟨hF, ⟨N, hN⟩, hf⟩
    choose g hg hg' using hF
    have h0 (k a : ℤ) (h : (g k).coeff a ≠ 0) : (F k).coeff (Δ + a) ≠ 0 := by
      rw [hg]
      exact div_ne_zero (Int.cast_ne_zero.2 h) (by positivity)
    let G (a : ℤ) : ℤ[T;T⁻¹] := .ofCoeff (Finsupp.ofSupportFinite (fun k => (g k).coeff a)
      ((hf (Δ + a)).subset fun k => h0 k a))
    refine ⟨ofSuppBddBelow G ⟨⌊N - Δ⌋, fun a ha => ?_⟩, fun k e => ⟨?_, fun h => ?_⟩⟩
    · obtain ⟨k, hk⟩ : ∃ k, (g k).coeff a ≠ 0 := by
        by_contra! h
        exact ha (congrArg AddMonoidAlgebra.ofCoeff (Finsupp.ext h))
      have h1 := hN k _ (h0 k a hk)
      exact Int.floor_le_iff.2 (by linarith)
    · rintro a rfl
      exact hg k a
    · by_contra h1
      obtain ⟨a, ha⟩ := hg' k e h1
      exact h a ha
  · rintro ⟨G, hG⟩
    have h0 {k : ℤ} {e : ℚ} (h : (F k).coeff e ≠ 0) :
        ∃ a : ℤ, e = Δ + a ∧ (G.coeff a).coeff k ≠ 0 := by
      by_contra! h1
      by_cases h2 : ∃ a : ℤ, e = Δ + a
      · obtain ⟨a, ha⟩ := h2
        exact h (by rw [(hG k e).1 a ha, h1 a ha, Int.cast_zero, zero_div])
      · exact h ((hG k e).2 (not_exists.1 h2))
    refine ⟨fun k => isTwoPowerIntegral_of_forall fun e he => ?_, ⟨Δ + G.order, fun k e he => ?_⟩,
      fun e => ?_⟩
    · obtain ⟨a, ha, -⟩ := h0 he
      exact ⟨⟨a, ha⟩, (G.coeff a).coeff k, by
        rw [(hG k e).1 a ha, mul_div_cancel₀ _ (by positivity)]⟩
    · obtain ⟨a, rfl, ha⟩ := h0 he
      have h1 : G.order ≤ a := order_le_of_coeff_ne_zero fun h => ha (by rw [h]; rfl)
      exact add_le_add_right (Int.cast_le.2 h1) Δ
    · by_cases h2 : ∃ a : ℤ, e = Δ + a
      · obtain ⟨a, rfl⟩ := h2
        refine (G.coeff a).coeff.support.finite_toSet.subset fun k hk => ?_
        obtain ⟨b, hb, h3⟩ := h0 hk
        obtain rfl : a = b := by exact_mod_cast add_left_cancel hb
        exact Finsupp.mem_support_iff.2 h3
      · exact Set.finite_empty.subset fun k hk => hk ((hG k e).2 (not_exists.1 h2))

end GukovManolescu
