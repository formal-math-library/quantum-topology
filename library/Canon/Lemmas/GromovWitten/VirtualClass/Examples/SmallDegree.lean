/-
The virtual class of the stable maps of genus zero and degree one or two.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.BranchDegree
import Canon.Lemmas.FurtherNotions.FixedLocus.Hurwitz

/-!
# The virtual class in genus zero and degree one or two

In genus zero the space of stable maps is smooth, and its virtual class is the fundamental class.
In degree one the space is a point, so the class takes one to one.  In degree two the branch map is
a homeomorphism onto the projective plane of the divisors
(`StableMap.Moduli.isHomeomorph_branchForm`), and every map has an automorphism of order two, so the
class of a point has the value one half.

## Main results

* `GromovWitten.FixedMaps.IsVirtualClass.apply_one`: the value at one in degree one.
* `GromovWitten.FixedMaps.IsVirtualClass.apply_pointClass_of_two`: the values at the classes of the
  fixed divisors in degree two.
-/

open AlgebraicTopology StableMappingClass.Recon

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] nonzeroSeqAction

/-- The virtual class of the point of the maps of degree one is the class of a point. -/
theorem IsVirtualClass.apply_one {c : MapCohomology 0 1 →ₗ[ℂ] LaurentPolynomial ℂ}
    (h : IsVirtualClass one_pos c) : c 1 = 1 := by
  obtain ⟨s, hs⟩ := FurtherNotions.FixedLocus.factorisations_one
  simpa [pointClass, hs] using h.apply_pointClass (hr := (rfl : 0 + 2 = _)) 0

/-- The virtual class of the space of double covers is half the class of the projective plane. -/
theorem IsVirtualClass.apply_pointClass_of_two
    {c : MapCohomology 0 2 →ₗ[ℂ] LaurentPolynomial ℂ}
    (h : IsVirtualClass two_pos c) (j : Fin 3) :
    c (ComplexCohomology.pullback (homotopyQuotientMap id (branchMap two_pos rfl)
      (branchMap_smul two_pos rfl)) (pointClass j)) = LaurentPolynomial.C (1 / 2) := by
  obtain ⟨s, hs⟩ := FurtherNotions.FixedLocus.factorisations_two
  simp [h.apply_pointClass, hs]

end GromovWitten.FixedMaps
