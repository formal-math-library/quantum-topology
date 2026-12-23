import Canon.Lemmas.DAHA.GenusTwo.MacdonaldBasis
import Canon.Lemmas.DAHA.GenusTwo.MacdonaldUnique

/-!
# The recursive polynomials of the genus two spherical DAHA

The proofs about the genus two spherical DAHA use polynomials `eigenPolyNat s u x y z` in three
variables, defined by recursion on the excesses `(x, y, z)` of an admissible triple
`(y + z, x + z, x + y)`. Evaluated at the sums `x + x⁻¹` of a variable and its inverse and
multiplied by one explicit factor for each entry of the triple, they are the genus two Macdonald
polynomials of the source.

## Main results

* `isMacdonaldFamily_iff`: for generic parameters, the genus two Macdonald polynomials are these
  rescaled polynomials, and zero off the admissible triples.
-/

noncomputable section

open GenusTwoDAHA

namespace Published3.Links.GenusTwoEigenPolynomials

variable {K : Type*} [Field K] [CharZero K] {u w : Kˣ}

/-- For generic parameters, a family of rational functions indexed by triples of integers is a
family of **genus two Macdonald polynomials** if and only if it is zero off the admissible triples
and its member at the triple `(y + z, x + z, x + y)` is the recursive polynomial `eigenPolyNat` of
the excesses `(x, y, z)` in the three sums of a variable and its inverse, multiplied by the factors
of the three entries. -/
theorem isMacdonaldFamily_iff (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0) (Ψ : (Fin 3 → ℤ) → RatFun K) :
    IsMacdonaldFamily u w Ψ ↔ (∀ j, ¬ IsAdmissible j → Ψ j = 0) ∧
      ∀ x y z : ℕ, Ψ ![y + z, x + z, x + y] =
        (labelFactor u w (y + z) * labelFactor u w (x + z) * labelFactor u w (x + y)) •
          MvPolynomial.aeval (fun k : Fin 3 => (X k + (X k)⁻¹ : RatFun K))
            (eigenPolyNat ((u : K) ^ 2) ((w : K) ^ 2) x y z) := by
  have hm := isMacdonaldFamily_macdonaldElement h h₂
  have he : ∀ x y z : ℕ, (macdonaldElement u w ![y + z, x + z, x + y] : RatFun K) =
      (labelFactor u w (y + z) * labelFactor u w (x + z) * labelFactor u w (x + y)) •
        MvPolynomial.aeval (fun k : Fin 3 => (X k + (X k)⁻¹ : RatFun K))
          (eigenPolyNat ((u : K) ^ 2) ((w : K) ^ 2) x y z) := fun x y z => by
    rw [macdonaldElement_eq u w rfl rfl rfl, ← eigenPoly_natCast]
    rfl
  constructor
  · intro hΨ
    obtain rfl := hΨ.unique hm
    exact ⟨hm.1, he⟩
  · rintro ⟨h0, hΨ⟩
    convert hm using 1
    funext j
    by_cases hj : IsAdmissible j
    · obtain ⟨x, y, z, hx, hy, hz, e₀, e₁, e₂⟩ := exists_excess hj
      lift x to ℕ using hx
      lift y to ℕ using hy
      lift z to ℕ using hz
      obtain rfl : j = ![(y + z : ℤ), x + z, x + y] := funext fun i => by fin_cases i <;> simp [*]
      rw [hΨ x y z, he]
    · exact (h0 j hj).trans (hm.1 j hj).symm

end Published3.Links.GenusTwoEigenPolynomials
