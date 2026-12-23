/-
The counts of discs by their multiplicity at the basepoint.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.DiscCounts
import Canon.Lemmas.HeegaardFloer.MinusSquareLevels

/-!
# Counts of discs at the levels

`FloerAnalysis.DiscLevels.count` counts, modulo two, the discs of index one from a generator to
another that have a given multiplicity at one basepoint.  These numbers are the coefficients of the
official differential `HeegaardFloer.minusDifferential` for that basepoint.

## Main result

* `Published2.Links.FloerAnalysis.coeff_minusDifferential_eq_count`
-/

open Set HeegaardFloer FloerAnalysis.Degeneration FloerAnalysis.DiscLevels
open scoped Manifold

namespace Published2.Links.FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β : Fin d → Circle → S} {z : S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- **The counts of discs are the coefficients of the official differential.**  Let the tori of two
families of circles have finitely many common points, and let `x` and `y` be two of them with discs
counted at finitely many multiplicities only.  Then the coefficient of `U^n y` in the official
differential `HeegaardFloer.minusDifferential` of `x`, for the one basepoint `z`, is
`FloerAnalysis.DiscLevels.count α β z J x y n`.  For negative `n`, where there is no power of `U`,
the count is zero by `FloerAnalysis.DiscLevels.count_of_neg`. -/
theorem coeff_minusDifferential_eq_count [Finite (Gen α β)] {x y : Gen α β}
    (h : {n | count α β z J x y n ≠ 0}.Finite) (n : ℕ) :
    MvPolynomial.coeff (Finsupp.single 0 n) (minusDifferential (range ∘ α) (range ∘ β)
        (fun _ : Fin 1 => z) J (Finsupp.single x 1) y) = count α β z J x y n := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ α) ∩
      torus.model SymmetricProductSpace.mk (range ∘ β)) := ‹Finite (Gen α β)›
  exact (MinusSquare.coeff_eq_levelCount (q := SymmetricProductSpace.mk) h _).trans (by simp)

end Published2.Links.FloerAnalysis
