import Canon.Lemmas.Links3.Proofs.DAHA.GenusTwo

/-!
# Coefficients, eigenvectors and gauge automorphisms of the genus two spherical DAHA

The proofs about the genus two spherical DAHA index the Macdonald polynomials by the excesses
`(x, y, z)` of an admissible triple `(y + z, x + z, x + y)` and multiply each of them by a factor
for every label. With the parameters `u` and `w` of the source their own parameters are `u ^ 2` and
`w ^ 2`.

## Main results

* `raiseCoeff_eq`: the coefficient that raises an excess is the Pieri coefficient that raises two
  labels, multiplied by the change of their factors.
* `isMacdonaldFamily_iff_eigenVector`: the genus two Macdonald polynomials are the eigenvectors,
  multiplied by the factors of their labels.
* `isBAutomorphism_iff`: the automorphism `b_{ij}` is the gauge automorphism.
-/

noncomputable section

open GenusTwoDAHA

namespace Published3.Links.GenusTwoDAHA

variable {K : Type*} [Field K] {u w : Kˣ}

/-- For generic parameters, the coefficient of the step that **raises an excess** is the Pieri
coefficient of the step that raises both labels `y + z` and `x + z`, multiplied by the change of the
factors of these labels. -/
theorem raiseCoeff_eq (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0) {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) : raiseCoeff ((u : K) ^ 2) ((w : K) ^ 2) x y z =
      pieriCoefficient u w 1 1 (y + z) (x + z) (x + y) *
        (labelFactor u w (y + z + 1) / labelFactor u w (y + z)) *
        (labelFactor u w (x + z + 1) / labelFactor u w (x + z)) := by
  have := labelFactor_ne_zero h (y + z)
  have := labelFactor_ne_zero h (x + z)
  have := (pieriCoefficient_rescale h h₂ hx hy hz).1
  field_simp
  linear_combination -this

/-- For generic parameters, the automorphism **`b_{ij}`** of the q-difference operators is the gauge
automorphism. -/
theorem isBAutomorphism_iff {U : K} (h : IsGeneric ((u : K) ^ 2) U) (k : Fin 3)
    (β : qDifferenceOperators K (u ^ 2) ≃ₐ[K] qDifferenceOperators K (u ^ 2)) :
    IsBAutomorphism u k β ↔ β = gaugeAutomorphism u h k :=
  ⟨fun hβ => eq_of_isBAutomorphism hβ (isBAutomorphism_gaugeAutomorphism h k),
    fun e => e ▸ isBAutomorphism_gaugeAutomorphism h k⟩

/-- For generic parameters, a family of rational functions indexed by triples of integers is the
family of **genus two Macdonald polynomials** if and only if it is zero off the admissible triples
and its member with the labels `y + z`, `x + z` and `x + y` is the eigenvector of the excesses
`(x, y, z)`, multiplied by the factors of the labels. -/
theorem isMacdonaldFamily_iff_eigenVector [CharZero K]
    (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0) (Ψ : (Fin 3 → ℤ) → RatFun K) :
    IsMacdonaldFamily u w Ψ ↔ (∀ j, ¬ IsAdmissible j → Ψ j = 0) ∧
      ∀ x y z : ℤ, 0 ≤ x → 0 ≤ y → 0 ≤ z → Ψ ![y + z, x + z, x + y] =
        (labelFactor u w (y + z) * labelFactor u w (x + z) * labelFactor u w (x + y)) •
          eigenVector u w x y z := by
  refine (isMacdonaldFamily_iff h h₂ Ψ).trans (and_congr_right fun _ => ⟨?_, fun hΨ => ?_⟩)
  · rintro ⟨G, hG, hG0, hΨ⟩ x y z hx hy hz
    rw [hΨ x y z hx hy hz, eq_of_isPieriFamily h hG (isPieriFamily_eigenVector h)
      (hG0.trans (eigenVector_zero u w).symm) hx hy hz]
  · exact ⟨eigenVector u w, isPieriFamily_eigenVector h, eigenVector_zero u w, hΨ⟩

end Published3.Links.GenusTwoDAHA
