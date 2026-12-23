/-
Functions vanishing where another polynomial does not, on the zero locus of few equations.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.AlgebraicRank
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.KrullBound
import Mathlib.RingTheory.Localization.FractionRing

/-!
# A density criterion on the zero locus of few equations

Let `D` be non-zero at every point in a field extension whose coordinates have rank at least
`n - c`, `c` being the number of equations in `n` variables.  Then no component of their zero
locus lies in `D = 0`, so a function that vanishes where `D` does not vanishes everywhere on it.

## Main results

* `GarsideBaxter.MooreTachikawa.eval_eq_zero_of_rank_bound`: the criterion.
-/

open MvPolynomial AlgebraicIndependent

namespace GarsideBaxter.MooreTachikawa

variable {k σ : Type} [Field k] [Finite σ]

/-- The coordinates of the general point of a component have at least the rank that the number of
equations allows. -/
theorem exists_generalPoint {S : Finset (MvPolynomial σ k)}
    {p : Ideal (MvPolynomial σ k)} (hp : p ∈ (Ideal.span (S : Set _)).minimalPrimes) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (z : σ → L),
      (∀ g, aeval z g = 0 ↔ g ∈ p) ∧
        (Nat.card σ : ℕ∞) ≤ (matroid k L).eRk (Set.range z) + S.card := by
  have := hp.isPrime
  let P := MvPolynomial σ k ⧸ p
  let L := FractionRing P
  let ι : P →ₐ[k] L := IsScalarTower.toAlgHom k P L
  let z : σ → L := fun i ↦ ι (Ideal.Quotient.mk p (X i))
  have hz : ∀ g, aeval z g = ι (Ideal.Quotient.mk p g) := fun g ↦
    (aeval_unique (ι.comp (Ideal.Quotient.mkₐ k p))).symm ▸ rfl
  refine ⟨L, inferInstance, inferInstance, z, fun g ↦ ?_, ?_⟩
  · rw [hz, map_eq_zero_iff ι (IsFractionRing.injective P L), Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨s, x, hx, hs⟩ := exists_algebraicIndependent_of_mem_minimalPrimes S hp
  have hle : (s : ℕ∞) ≤ (matroid k L).eRk (Set.range z) := by
    refine card_le_eRk (hx.map' (f := ι) (IsFractionRing.injective P L)) ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (x i)
    rw [Function.comp_apply, ← hg, ← hz, SetLike.mem_coe]
    clear hg
    induction g using MvPolynomial.induction_on with
    | C r => exact (aeval_C z r).symm ▸ IntermediateField.algebraMap_mem _ r
    | add a b ha hb => exact (map_add (aeval z) a b).symm ▸ add_mem ha hb
    | mul_X a n ha =>
      rw [map_mul, aeval_X]
      exact mul_mem ha (subset_algebraicSpan _ ⟨n, rfl⟩)
  calc (Nat.card σ : ℕ∞) ≤ (s : ℕ∞) + (S.card : ℕ∞) := by exact_mod_cast hs
    _ ≤ _ := add_le_add hle le_rfl

/-- **The criterion**: if `D` is non-zero at every point with coordinates of large rank, a function
that vanishes where `D` does not vanishes at every point of the zero locus. -/
theorem eval_eq_zero_of_rank_bound [IsAlgClosed k] (S : Finset (MvPolynomial σ k))
    (F D : MvPolynomial σ k)
    (hFD : ∀ a : σ → k, (∀ g ∈ S, eval a g = 0) → eval a D ≠ 0 → eval a F = 0)
    (hD : ∀ (L : Type) [Field L] [Algebra k L] (z : σ → L), (∀ g ∈ S, aeval z g = 0) →
      aeval z D = 0 → (matroid k L).eRk (Set.range z) + S.card < Nat.card σ)
    {a : σ → k} (ha : ∀ g ∈ S, eval a g = 0) : eval a F = 0 := by
  have := RingHom.ker_isPrime (aeval a : MvPolynomial σ k →ₐ[k] k)
  obtain ⟨p, hp, hpa⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span (S : Set _))
    (J := RingHom.ker (aeval a : MvPolynomial σ k →ₐ[k] k)) (Ideal.span_le.2 fun g hg ↦ ha g hg)
  obtain ⟨L, _, _, z, hz, hrk⟩ := exists_generalPoint hp
  have hDp : D ∉ p := fun hmem ↦ (hD L z
    (fun g hg ↦ (hz g).2 (hp.1.2 (Ideal.subset_span hg))) ((hz D).2 hmem)).not_ge hrk
  have hFDp : F * D ∈ p := by
    have := hp.isPrime
    have hrad : F * D ∈ (Ideal.span (S : Set (MvPolynomial σ k))).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := k), mem_vanishingIdeal_iff]
      intro b hb
      rw [map_mul, mul_eq_zero]
      by_cases hDb : aeval b D = 0
      · exact Or.inr hDb
      · exact Or.inl (hFD b (fun g hg ↦ hb g (Ideal.subset_span hg)) hDb)
    exact (Ideal.IsPrime.radical_le_iff hp.isPrime).2 hp.1.2 hrad
  exact hpa ((hp.isPrime.mem_or_mem hFDp).resolve_right hDp)

end GarsideBaxter.MooreTachikawa
