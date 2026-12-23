/-
The torsion coefficients of a knot complex.
-/
import Canon.Lemmas.FloerApplications.LensSpace.LSpaceKnot.Moments
import Canon.Published2.LensSpaceCorrection.Torsion

/-!
# The torsion coefficients of a knot complex

The torsion coefficients of the Euler characteristic of a knot complex are its torsion sums.
-/

open KnotFloer HeegaardFloer.IsKnotFilteredComplex Published2.LensSpaceCorrection
open scoped LaurentPolynomial

namespace Published3.Links

/-- The torsion coefficient as a sum over the exponents. -/
theorem torsionCoefficient_eq (Δ : ℤ[T;T⁻¹]) (s : ℤ) :
    torsionCoefficient Δ s = FarFloer.LensSpace.torsionCoeff Δ s := by
  classical
  have hi : Function.Injective fun j : ℕ => |s| + (j : ℤ) := fun _ _ h => by simpa using h
  have hs : (fun j : ℕ => (j : ℤ) * Δ.coeff (|s| + j)).support ⊆
      (Δ.coeff.support.preimage _ hi.injOn : Finset ℕ) := fun j hj => by
    rw [Finset.mem_coe, Finset.mem_preimage, Finsupp.mem_support_iff]
    exact right_ne_zero_of_mul hj
  rw [torsionCoefficient, finsum_eq_sum_of_support_subset _ hs, FarFloer.LensSpace.torsionCoeff,
    Finsupp.sum]
  rw [← Finset.sum_preimage (fun j : ℕ => |s| + (j : ℤ)) Δ.coeff.support hi.injOn
    (fun j => max (j - |s|) 0 * Δ.coeff j) fun j _ hj => ?_]
  · exact Finset.sum_congr rfl fun j _ => by simp
  · rw [max_eq_right, zero_mul]
    by_contra hlt
    exact hj ⟨(j - |s|).toNat, by dsimp only; omega⟩

/-- The torsion coefficients of the Euler characteristic of a knot complex are the sums over its
generators `x` of `± max 0 (A x - s)`. -/
theorem torsionCoefficient_eulerSum {G : Type*} (C : KnotComplex G) {s : ℤ} (hs : 0 ≤ s) :
    torsionCoefficient (eulerSum C.maslov C.alexander) s = PlusCone.torsionSum C s := by
  have := C.finite_generator
  have := Fintype.ofFinite G
  rw [torsionCoefficient_eq, FarFloer.LensSpace.torsionCoeff_eulerSum_of_nonneg hs]

end Published3.Links
