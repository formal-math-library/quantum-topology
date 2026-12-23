import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.FoamCategories.KRSS.ColouredFinite

/-!
# Superpolynomials exist

Every knot is the closure of a braid word, the reduced coloured homology of which is finite, so
every knot has Poincaré polynomials of reduced homology coloured by the symmetric powers.

## Main results

* `FoamCat.exists_isReducedSymmetricSuperpolynomial`.
-/

noncomputable section

namespace FoamCat

open KnotsQuivers
open scoped Manifold

/-- Every knot has Poincaré polynomials of its reduced homology coloured by the symmetric
powers. -/
theorem exists_isReducedSymmetricSuperpolynomial
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ P, IsReducedSymmetricSuperpolynomial L P := by
  obtain ⟨L₁, h01, hbr⟩ := L.exists_isotopic_braided
  obtain ⟨n, β, hβ'⟩ := Braid.IsBraided.exists_isClosure (K := L₁) hbr
  have hβ := hβ'.of_isotopic h01.symm
  obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective _ β
  obtain ⟨w, rfl⟩ := Quot.mk_surjective x
  obtain ⟨S, hS, -⟩ := exists_isSymmetrizerFamily ℚ
  exact ⟨fun r => if r = 0 then 1 else ∑ᶠ x : ℤ × ℤ × ℤ,
    Module.finrank ℚ (ReducedBlockHomology (colouredComplex S r w) r x.1 x.2.1 x.2.2) •
      colouredMonomial n (Multiplicative.toAdd (Braid.BraidGroup.exponentSum n
        (Braid.BraidGroup.mk n (FreeGroup.mk w)))) r x.1 x.2.1 x.2.2,
    isReducedSymmetricSuperpolynomial_of_isClosure hS w hβ (if_pos rfl)
      fun r hr => if_neg (by omega)⟩

end FoamCat
