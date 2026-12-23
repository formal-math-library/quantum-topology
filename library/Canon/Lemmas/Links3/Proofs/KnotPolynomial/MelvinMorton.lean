import Canon.Lemmas.MelvinMorton.KnotSeries
import Canon.MelvinMorton.IntegralExpansion
import Canon.Other.Proofs.KnotPolynomial.MelvinMorton

/-!
# The two Melvin–Morton expansions

`Canon.KnotPolynomial` states the Melvin–Morton expansion and its integral form for any family of
invariants indexed by the colour, and `MelvinMorton` for the coloured Jones polynomials of a braid
word.  This file proves that they agree.

## Main results

In the namespace `Published3.Links.MelvinMortonExpansion`:

* `existsUnique_highestOrderPart_eq`: the coloured Jones polynomials of a braid word of a knot have
  unique Melvin–Morton coefficients, and the two highest order parts are the same series.
* `isIntegralExpansion_iff`: a series is the integral expansion of a braid word exactly when it is
  an integral expansion of the family of its coloured Jones polynomials.
-/

open scoped Manifold

namespace Published3.Links.MelvinMortonExpansion

open PowerSeries

/-- The two highest order parts of a family of power series agree: if `b n j` is the coefficient of
`k ^ j * h ^ n` in the family `J k / k`, the series of the top coefficients of `J` is the series of
the numbers `b n n`. -/
theorem familyHighestOrderPart_eq {J : ℕ → PowerSeries ℚ} {b : ℕ → ℕ → ℚ}
    (hb : Canon.KnotPolynomial.IsMelvinMortonExpansion (fun k => (k : ℚ)⁻¹ • J k) b) :
    MelvinMorton.familyHighestOrderPart J = Canon.KnotPolynomial.highestOrderPart b :=
  MelvinMorton.familyHighestOrderPart_eq_mk fun k hk n => by
    rw [← hb.2 k hk n, coeff_smul, smul_eq_mul, div_eq_inv_mul]

/-- The Melvin–Morton coefficients of a family are determined by the family. -/
theorem isMelvinMortonExpansion_unique {f : ℕ → PowerSeries ℚ} {b b' : ℕ → ℕ → ℚ}
    (hb : Canon.KnotPolynomial.IsMelvinMortonExpansion f b)
    (hb' : Canon.KnotPolynomial.IsMelvinMortonExpansion f b') : b = b' := by
  funext n j
  rcases lt_or_ge n j with h | h
  · rw [hb.1 n j h, hb'.1 n j h]
  · exact MelvinMorton.eq_of_sum_range_mul_pow_eq n _ _
      (fun k hk => (hb.2 k hk n).symm.trans (hb'.2 k hk n)) j h

/-- **Highest order part of the coloured Jones polynomial.** Let the knot `K` be a closure of the
braid of a word.  The coloured Jones polynomials of the word, divided by the colour, have exactly
one system of Melvin–Morton coefficients in the sense of `Canon.KnotPolynomial`, and the highest
order part of that system is the highest order part of the word in the sense of `MelvinMorton`. -/
theorem existsUnique_highestOrderPart_eq {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) :
    ∃! b : ℕ → ℕ → ℚ,
      Canon.KnotPolynomial.IsMelvinMortonExpansion
        (fun k => (k : ℚ)⁻¹ •
          LaurentPolynomial.expExpansion (-1 / 4) (ColoredJones.unnormalized k m w)) b ∧
      Canon.KnotPolynomial.highestOrderPart b = MelvinMorton.highestOrderPart m w := by
  have hb : Canon.KnotPolynomial.IsMelvinMortonExpansion
      (fun k => (k : ℚ)⁻¹ •
        LaurentPolynomial.expExpansion (-1 / 4) (ColoredJones.unnormalized k m w))
      (fun n j => if n < j then 0 else MelvinMorton.expansionCoeff K n j) := by
    refine ⟨fun n j hj => if_pos hj, fun k hk n => ?_⟩
    rw [coeff_smul, smul_eq_mul, ← div_eq_inv_mul,
      MelvinMorton.coeff_unnormalized_div_eq_sum_expansionCoeff h n k hk]
    exact Finset.sum_congr rfl fun j hj =>
      congrArg (· * (k : ℚ) ^ j) (if_neg (Nat.le_of_lt_succ (Finset.mem_range.1 hj)).not_gt).symm
  exact ⟨_, ⟨hb, (familyHighestOrderPart_eq hb).symm⟩,
    fun b' hb' => isMelvinMortonExpansion_unique hb'.1 hb⟩

/-! ### The integral expansion -/

/-- The two expansions of Laurent polynomials in powers of `q - 1` are the same. -/
theorem qSubOneExpansion_eq : Canon.KnotPolynomial.qSubOneExpansion = MelvinMorton.expandAtOne := by
  have h : Canon.KnotPolynomial.oneAddX = MelvinMorton.onePlusX := Units.ext rfl
  rw [Canon.KnotPolynomial.qSubOneExpansion, h, MelvinMorton.expandAtOne,
    Subsingleton.elim (Int.castRingHom _) (PowerSeries.C (R := ℤ))]

/-- The two substitutions of `q ^ N + q ^ (-N) - 2` for `α²` are the same. -/
theorem specializeAlphaSq_eq (N : ℕ) (F : PowerSeries (PowerSeries ℤ)) :
    Canon.KnotPolynomial.specializeAlphaSq N F = MelvinMorton.specialize N F := by
  ext n
  rw [Canon.KnotPolynomial.specializeAlphaSq, MelvinMorton.specialize, coeff_mk, coeff_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, qSubOneExpansion_eq]
  rfl

/-- A series is an integral expansion of a family of Laurent polynomials in the one sense exactly
when it is in the other. -/
theorem isIntegralMelvinMortonExpansion_iff {j : ℕ → LaurentPolynomial ℤ}
    {F : PowerSeries (PowerSeries ℤ)} :
    Canon.KnotPolynomial.IsIntegralMelvinMortonExpansion j F ↔
      MelvinMorton.IsFamilyExpansion j F := by
  simp only [Canon.KnotPolynomial.IsIntegralMelvinMortonExpansion, MelvinMorton.IsFamilyExpansion,
    specializeAlphaSq_eq, qSubOneExpansion_eq]

/-- **Integral Melvin–Morton expansion.** A series is the integral expansion of a braid word in the
sense of `MelvinMorton` exactly when the coloured Jones polynomials of the word are Laurent
polynomials `j N` in `q = T ^ 4` and the series is an integral expansion of the family `j` in the
sense of `Canon.KnotPolynomial`. -/
theorem isIntegralExpansion_iff {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    {F : PowerSeries (PowerSeries ℤ)} :
    MelvinMorton.IsIntegralExpansion m w F ↔
      ∃ j : ℕ → LaurentPolynomial ℤ,
        (∀ N, 1 ≤ N →
          AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) (j N) = ColoredJones.normalized N m w) ∧
        Canon.KnotPolynomial.IsIntegralMelvinMortonExpansion j F := by
  simp only [isIntegralMelvinMortonExpansion_iff]
  rfl

end Published3.Links.MelvinMortonExpansion
