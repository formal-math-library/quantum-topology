import Canon.Bridge.Proofs.CharacterVariety.APolynomial
import Canon.Lemmas.APolynomial.Knot

/-!
# Eigenvalues of a peripheral pair and the deformation variety of a knot

`Canon.CharacterVariety.eigenvalueSet μ ℓ` is the set of the pairs of eigenvalues that two elements
`ℓ` and `μ` of a group have on a common eigenvector in a representation in `SL₂(ℂ)`.  For a meridian
and the preferred longitude in the group of a knot of the 3-sphere it is the official deformation
variety `Knot.deformationVariety` of the knot.

## Main result

* `Published2.Links.CharacterVariety.mem_deformationVariety_iff`
-/

open Metric
open scoped Manifold

namespace Published2.Links.CharacterVariety

/-- **The set of the eigenvalue pairs is the deformation variety** for the group of a knot of the
3-sphere at any base point and any peripheral pair, a meridian together with the preferred
longitude.  For other pairs of elements of a group there is no official notion: the deformation
variety belongs to a knot. -/
theorem mem_deformationVariety_iff
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {x : K.complement}
    {μ ℓ : FundamentalGroup K.complement x} (h : Knot.IsPeripheralPair K μ ℓ) (p : Fin 2 → ℂ) :
    p ∈ Knot.deformationVariety K ↔ (p 0, p 1) ∈ Canon.CharacterVariety.eigenvalueSet μ ℓ := by
  rw [Knot.deformationVariety_eq h, APolynomial.mem_eigenvalueSet_iff_other]
  have e : ![p 0, p 1] = p := by
    ext i
    fin_cases i <;> rfl
  show _ ↔ ![p 0, p 1] ∈ _
  rw [e]

end Published2.Links.CharacterVariety
