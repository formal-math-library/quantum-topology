/-
The genus two Macdonald polynomials are a basis of the symmetric polynomials.
-/
import Canon.Lemmas.DAHA.GenusTwo.Generic
import Canon.Lemmas.DAHA.GenusTwo.MacdonaldBasis
import Canon.Lemmas.DAHA.GenusTwo.TwistRelations
import Mathlib.Tactic.NormNum

/-!
# The basis of genus two Macdonald polynomials

* `Published3.GenusTwoDAHA.exists_basis_isMacdonaldFamily`: for generic parameters the Macdonald
  polynomials of the admissible triples are a basis of the symmetric polynomials.
* `Published3.GenusTwoDAHA.exists_basis_isMacdonaldFamily_two_three`: the case `q = 16`, `t = 81`.
-/

open GenusTwoDAHA

namespace Published3.GenusTwoDAHA

/-- For generic parameters the genus two Macdonald polynomials of the admissible triples are a basis
of the symmetric polynomials. -/
theorem exists_basis_isMacdonaldFamily {K : Type*} [Field K] [CharZero K] {u w : Kˣ}
    (hg : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0) :
    ∃ (b : Module.Basis {j : Fin 3 → ℤ // IsAdmissible j} K (symmetricPolynomials K))
      (Ψ : (Fin 3 → ℤ) → RatFun K), IsMacdonaldFamily u w Ψ ∧ ∀ j, (b j : RatFun K) = Ψ j := by
  have hΨ := isMacdonaldFamily_macdonaldElement hg h₂
  have hsp : ⊤ ≤ Submodule.span K
      (Set.range fun j : {j : Fin 3 → ℤ // IsAdmissible j} => macdonaldElement u w j) := by
    rw [← span_macdonaldElement hg, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : IsAdmissible j
    · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    · rw [macdonaldElement_eq_zero u w hj]
      exact zero_mem _
  exact ⟨Module.Basis.mk (linearIndependent_macdonaldElement hg) hsp, _, hΨ, fun j => by simp⟩

/-- At `q = 16`, `t = 81` the genus two Macdonald polynomials of the admissible triples are a basis
of the symmetric polynomials. -/
theorem exists_basis_isMacdonaldFamily_two_three :
    ∃ (b : Module.Basis {j : Fin 3 → ℤ // IsAdmissible j} ℚ (symmetricPolynomials ℚ))
      (Ψ : (Fin 3 → ℤ) → RatFun ℚ),
      IsMacdonaldFamily (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 3 three_ne_zero) Ψ ∧
        ∀ j, (b j : RatFun ℚ) = Ψ j :=
  exists_basis_isMacdonaldFamily isGeneric_two_three (by norm_num [qtBracket, zpow_neg])

end Published3.GenusTwoDAHA
