/-
Integrality of a series in rational powers of `q`, read coefficient by coefficient.
-/
import Canon.GukovManolescu.QSeries

/-!
# Series in `2^{-c} q^Δ ℤ((q))`

A series lies in `2^{-c} q^Δ ℤ((q))` as soon as its exponents differ from `Δ` by integers and its
coefficients times `2 ^ c` are integers: the exponents are then bounded below, as the support of a
Hahn series is well ordered.

* `GukovManolescu.isTwoPowerIntegral_of_forall`: the criterion.

Lemma-level file: no notion of the library is defined here.
-/

namespace GukovManolescu

/-- A series whose exponents lie in `Δ + ℤ` and whose coefficients times `2 ^ c` are integers lies
in `2^{-c} q^Δ ℤ((q))`. -/
theorem isTwoPowerIntegral_of_forall {c : ℕ} {Δ : ℚ} {f : HahnSeries ℚ ℚ}
    (h : ∀ e : ℚ, f.coeff e ≠ 0 → (∃ a : ℤ, e = Δ + a) ∧ ∃ b : ℤ, (2 : ℚ) ^ c * f.coeff e = b) :
    IsTwoPowerIntegral c Δ f := by
  have h' : ∀ a : ℤ, ∃ b : ℤ, (2 : ℚ) ^ c * f.coeff (Δ + a) = b := fun a => by
    by_cases hz : f.coeff (Δ + a) = 0
    · exact ⟨0, by simp [hz]⟩
    · exact (h _ hz).2
  choose g hg using h'
  have hsub : Function.support g ⊆ {a : ℤ | Δ + a ∈ f.support} := fun a ha => by
    intro h0
    refine ha ?_
    have := hg a
    rw [h0, mul_zero] at this
    exact_mod_cast this.symm
  have hwo : Set.IsPWO {a : ℤ | Δ + a ∈ f.support} := by
    intro u
    obtain ⟨m, n, hmn, hle⟩ := f.isPWO_support fun i => ⟨Δ + ((u i : ℤ) : ℚ), (u i).2⟩
    refine ⟨m, n, hmn, ?_⟩
    have : Δ + ((u m : ℤ) : ℚ) ≤ Δ + ((u n : ℤ) : ℚ) := hle
    exact_mod_cast le_of_add_le_add_left this
  refine ⟨⟨g, hwo.mono hsub⟩, fun a => ?_, fun e he => (h e he).1⟩
  rw [eq_div_iff (by positivity), mul_comm, hg a]

end GukovManolescu
