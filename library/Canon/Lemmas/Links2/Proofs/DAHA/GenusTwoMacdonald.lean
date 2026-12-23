import Canon.Lemmas.DAHA.GenusTwo.MacdonaldBasis
import Canon.Lemmas.DAHA.GenusTwo.MacdonaldUnique

/-!
# The genus two Macdonald polynomials as rescaled eigenvectors

The proofs about the genus two double affine Hecke algebra write the Macdonald polynomials as
rescaled eigenvectors `GenusTwoDAHA.macdonaldElement`.  The official notion
`GenusTwoDAHA.IsMacdonaldFamily` is the recursion of Arthamonov and Shakirov.

## Main results

* `isMacdonaldFamily_iff`: for generic parameters the rescaled eigenvectors are the one official
  Macdonald family.
-/

namespace Published2.Links.GenusTwoMacdonald

open GenusTwoDAHA

/-- For generic parameters a family of rational functions is an official family of genus two
Macdonald polynomials exactly when its members are the rescaled eigenvectors.  The bracket at
`(-1, 2)`, which is no condition of genericity, is a factor of the denominators of the recursion at
labels `0`. -/
theorem isMacdonaldFamily_iff {K : Type*} [Field K] [CharZero K] {u w : Kˣ}
    (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0) {Ψ : (Fin 3 → ℤ) → RatFun K} :
    IsMacdonaldFamily u w Ψ ↔ ∀ j, Ψ j = macdonaldElement u w j :=
  ⟨fun hΨ => congrFun (hΨ.unique (isMacdonaldFamily_macdonaldElement h h₂)), fun hΨ =>
    (funext hΨ : Ψ = fun j => (macdonaldElement u w j : RatFun K)) ▸
      isMacdonaldFamily_macdonaldElement h h₂⟩

end Published2.Links.GenusTwoMacdonald
