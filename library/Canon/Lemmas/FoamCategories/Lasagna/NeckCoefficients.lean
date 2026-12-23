import Canon.Lemmas.FoamCategories.Lasagna.SphereValue

/-!
# The polynomial that decorates the cups and caps of first moves

The coefficients of neck cutting are minus those of the product of the `T - xⱼ`.  At `xⱼ = 0`, the
case of the source, they are minus those of the sum of the `X ^ a Y ^ b` with `a + b = N - 1`.

## Main results

* `Supplements.isNeckCutting_iff_coeff`
* `Supplements.IsNeckCutting.constantCoeff_eq`
-/

open FoamCat GlFoam

namespace Supplements

variable {N : ℕ} {c : ℕ → ℕ → SymPoly N ℤ}

/-- **The coefficients of neck cutting** are minus those of the product of the `T - xⱼ`. -/
theorem isNeckCutting_iff_coeff : IsNeckCutting N c ↔ ∀ i k, i + k < N →
    (c i k).1 = -(∏ j : Fin N, (Polynomial.X -
      Polynomial.C (MvPolynomial.X j : MvPolynomial (Fin N) ℤ))).coeff (i + k + 1) := by
  have root : ∀ m ≤ N, (CurlMaps.rootSym N m).1 = (∏ j : Fin N, (Polynomial.X -
      Polynomial.C (MvPolynomial.X j : MvPolynomial (Fin N) ℤ))).coeff m := fun m hm => by
    rw [Finset.prod_eq_multiset_prod]
    have h := Multiset.prod_X_sub_C_coeff
      (Finset.univ.val.map fun j : Fin N => (MvPolynomial.X j : MvPolynomial (Fin N) ℤ))
      (k := m) (by simpa using hm)
    rw [Multiset.map_map] at h
    refine Eq.trans ?_ h.symm
    simp [CurlMaps.rootSym, Vinyl.rootCoeff, MvPolynomial.esymm_eq_multiset_esymm]
  refine isNeckCutting_iff.trans
    (forall_congr' fun i => forall_congr' fun k => forall_congr' fun h => ?_)
  rw [← root _ (by omega), Subtype.ext_iff, add_right_comm]
  rfl

/-- **The source's decoration.**  At `xⱼ = 0` the coefficient of `Y ^ i X ^ k` is minus one if
`i + k = N - 1` and else zero. -/
theorem IsNeckCutting.constantCoeff_eq (hc : IsNeckCutting N c) {i k : ℕ} (h : i + k < N) :
    MvPolynomial.constantCoeff (c i k).1 = if i + k + 1 = N then -1 else 0 := by
  rw [isNeckCutting_iff_coeff.1 hc i k h, map_neg, ← Polynomial.coeff_map, Polynomial.map_prod]
  simp [Polynomial.coeff_X_pow, neg_ite]

end Supplements
