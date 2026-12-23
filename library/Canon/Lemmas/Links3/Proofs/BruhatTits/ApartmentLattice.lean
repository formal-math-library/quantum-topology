import Canon.Lemmas.BruhatTits.Apartment
import Canon.Published3.BruhatTits.ApartmentLattice

/-!
# The lattices of the standard apartment

`BruhatTitsB.diagLattice` is the image of the standard lattice under a diagonal matrix with powers
of the uniformiser as entries.  The official `Published3.BruhatTits.apartmentLattice` is the lattice
spanned by multiples of the vectors of a basis.  For the standard basis they are the same.

## Main result

* `Published3.Links.apartmentLattice_basisFun`: the two lattices agree.
-/

open BruhatTitsB

namespace Published3.Links

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The lattice of the standard basis with exponents `a` and `b` is the image of the standard
lattice under the diagonal matrix with entries `ϖ ^ a` and `ϖ ^ b`. -/
theorem apartmentLattice_basisFun {ϖ : R} (hϖ : Irreducible ϖ) (a b : ℤ) :
    (BruhatTits.apartmentLattice (Pi.basisFun K (Fin 2)) hϖ ![a, b]).1 = diagLattice ϖ a b := by
  rw [diagLattice, stdLattice, mapMat_span, ← Set.range_comp]
  refine congrArg (fun v : Fin 2 → Fin 2 → K => Submodule.span R (Set.range v)) ?_
  ext j i
  fin_cases j <;> fin_cases i <;> simp [Matrix.mulVec_diagonal]

end Published3.Links
