import Canon.Lemmas.FloerAnalysis.Flavours.DiscCounts

/-!
# From the minus differential to the levels

The coefficient of `U^n y` in `∂⁻ x`, for one basepoint, is the count by which the differential on
the levels sends `[x, i]` to `[y, i - n]`.  So if `∂⁻ ∂⁻ = 0`, then the differential of `CF^∞` on
every set of generators that the counts do not leave squares to zero.

## Main results

* `FurtherProofs.DInvariant.HeegaardFloer.MinusSquare.coeff_eq_levelCount`: the coefficient is the
  count. -/

open scoped Manifold ContDiff

open FloerAnalysis.FlavourLevels

namespace FurtherProofs.DInvariant.HeegaardFloer.MinusSquare

open _root_.HeegaardFloer

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {q : (Fin d → S) → X} {a b : Fin d → Set S} {z : S}
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  [Finite ↥(torus.model q a ∩ torus.model q b)]

/-- The coefficient of `U^n y` in the minus differential of `x` is the count of level `n`. -/
theorem coeff_eq_levelCount {x y : ↥(torus.model q a ∩ torus.model q b)}
    (hf : {n | levelCount q a b z J (x : X) (y : X) n ≠ 0}.Finite) (k : Fin 1 →₀ ℕ) :
    MvPolynomial.coeff k
        (minusDifferential.model q a b (fun _ : Fin 1 => z) J (Finsupp.single x 1) y) =
      levelCount q a b z J (x : X) (y : X) (k 0 : ℤ) := by
  classical
  have hentry : ∀ j : Fin 1 →₀ ℕ,
      (diskCount q a b J (x : X) (y : X) fun φ =>
        (∀ μ, HasClassMaslovIndex q a b φ μ → μ = 1) ∧
          ∀ (i : Fin 1) n, HasClassMultiplicity q a b z φ n ↔ n = j i) =
        levelCount q a b z J (x : X) (y : X) (j 0 : ℤ) := fun j => by
    rw [levelCount, if_neg (not_lt.2 (Int.natCast_nonneg _))]
    congr 1
    funext φ
    simp only [Fin.forall_fin_one]
  have hs : {j : Fin 1 →₀ ℕ | levelCount q a b z J (x : X) (y : X) (j 0 : ℤ) ≠ 0}.Finite :=
    hf.preimage fun j _ j' _ h => Finsupp.ext fun i => by
      rw [Subsingleton.elim i 0]
      exact_mod_cast h
  rw [FloerAnalysis.MinusDifferential.single_apply]
  simp only [hentry]
  rw [finsum_eq_sum_of_support_subset _ (s := hs.toFinset) (fun j hj => hs.mem_toFinset.2
    fun h0 => hj (by simp only [h0, map_zero]))]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · by_contra hne
    exact h (hs.mem_toFinset.2 (Ne.symm hne))

end FurtherProofs.DInvariant.HeegaardFloer.MinusSquare
