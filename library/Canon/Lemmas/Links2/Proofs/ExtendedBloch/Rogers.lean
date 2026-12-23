import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.ExtendedRogers

/-!
# The extended Rogers dilogarithm in two logarithms

The proofs read the extended Rogers dilogarithm as a function `shiftedValue s t` of a logarithm `a`
of `z` and a logarithm `b` of `1 - z`. Such pairs `a`, `b` are the flattenings `(z; p, q)` with `p`,
`q` of the parities of `s`, `t`, and there the function is `FiniteTypeFoundations.extendedRogers`.
-/

open Complex FiniteTypeFoundations
open scoped Real

namespace Published2.Links.ExtendedBloch

/-- **The extended Rogers dilogarithm.** For numbers with `exp a + exp b = 1` the function
`shiftedValue s t a b` of the proofs is the official extended Rogers dilogarithm of the one
flattening with the parities of `s`, `t` whose log-parameters are `a + s π i` and `-b + t π i`. -/
theorem existsUnique_shiftedValue_eq (s t : ℤ) {a b : ℂ} (h : exp a + exp b = 1) :
    ∃! F : FlattenedBloch.Flattening, Even (F.p - s) ∧ Even (F.q - t) ∧
      F.logParam 0 = a + s * π * I ∧ F.logParam 1 = -b + t * π * I ∧
        shiftedValue s t a b = extendedRogers F := by
  have hb : 1 - exp a = exp b := sub_eq_of_eq_add' h.symm
  have h1 : exp a ≠ 1 := fun e ↦ exp_ne_zero b (by rw [← hb, e, sub_self])
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (exp_log (exp_ne_zero a)).symm
  obtain ⟨l, hl⟩ := exp_eq_exp_iff_exists_int.1 (exp_log (exp_ne_zero b)).symm
  let F : FlattenedBloch.Flattening := ⟨⟨exp a, exp_ne_zero a, h1⟩, s + 2 * k, t - 2 * l⟩
  have h₀ : F.logParam 0 = a + s * π * I := by
    show log (exp a) + ((s + 2 * k : ℤ) : ℂ) * π * I = _
    push_cast
    linear_combination -hk
  have h₁ : F.logParam 1 = -b + t * π * I := by
    show -log (1 - exp a) + ((t - 2 * l : ℤ) : ℂ) * π * I = _
    rw [hb]
    push_cast
    linear_combination hl
  have e₀ : Even (F.p - s) := ⟨k, by show s + 2 * k - s = _; ring⟩
  have e₁ : Even (F.q - t) := ⟨-l, by show t - 2 * l - t = _; ring⟩
  refine ⟨F, ⟨e₀, e₁, h₀, h₁, ?_⟩, fun G hG ↦ ?_⟩
  · rw [(eq_shiftedValue F s t e₀ e₁).2, h₀, h₁, add_sub_cancel_right, neg_add, neg_neg,
      neg_add_cancel_right]
  · obtain ⟨⟨m, hm⟩, -, g₀, g₁, -⟩ := hG
    have hπ : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
    have hz : G.z.1 = exp a := by
      have hp : (G.p : ℂ) = s + (m + m) := by exact_mod_cast eq_add_of_sub_eq' hm
      rw [← exp_log G.z.2.1, exp_eq_exp_iff_exists_int]
      refine ⟨-m, ?_⟩
      have g : log G.z.1 + G.p * π * I = a + s * π * I := g₀
      rw [hp] at g
      push_cast
      linear_combination g
    have hp : G.p = F.p := by
      have g : log G.z.1 + G.p * π * I = log (exp a) + F.p * π * I := g₀.trans h₀.symm
      rw [hz] at g
      exact_mod_cast mul_right_cancel₀ hπ
        (by linear_combination g : (G.p : ℂ) * (π * I) = F.p * (π * I))
    have hq : G.q = F.q := by
      have g : -log (1 - G.z.1) + G.q * π * I = -log (1 - exp a) + F.q * π * I :=
        g₁.trans h₁.symm
      rw [hz] at g
      exact_mod_cast mul_right_cancel₀ hπ
        (by linear_combination g : (G.q : ℂ) * (π * I) = F.q * (π * I))
    obtain ⟨z, p, q⟩ := G
    obtain rfl : z = F.z := Subtype.ext hz
    obtain rfl : p = F.p := hp
    obtain rfl : q = F.q := hq
    rfl

end Published2.Links.ExtendedBloch
