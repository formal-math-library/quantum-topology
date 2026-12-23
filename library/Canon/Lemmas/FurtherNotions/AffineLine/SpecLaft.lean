import Canon.Lemmas.FurtherNotions.AffineLine.Convergence
import Canon.Lemmas.FurtherNotions.AffineLine.FilteredColimits

/-!
# The affine line is locally almost of finite type

The affine line is convergent and takes filtered colimits of truncated algebras to colimits, over
any ground ring. So it is locally almost of finite type, and so is the spectrum of the polynomials
in one variable, which is equivalent to it.

## Main results

* `FurtherNotions.isLocallyAlmostOfFiniteType_affineLine`: the affine line.
* `FurtherNotions.isLocallyAlmostOfFiniteType_spec_polynomials`: the spectrum of the polynomials.
-/

universe u

open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.animatedAlgebras

noncomputable section

namespace FurtherNotions

variable (k : Type u) [CommRing k]

/-- **The affine line is locally almost of finite type.** -/
theorem isLocallyAlmostOfFiniteType_affineLine : (affineLine k).IsLocallyAlmostOfFiniteType :=
  ⟨isConvergent_affineLine k, preservesFilteredColimitsOfTruncated_affineLine⟩

/-- **The spectrum of the polynomials in one variable is locally almost of finite type.** -/
theorem isLocallyAlmostOfFiniteType_spec_polynomials :
    (Spec (ofAlgebra (k := k) (MvPolynomial (Fin 1) k))).IsLocallyAlmostOfFiniteType :=
  let ⟨f, hf⟩ := exists_isEquivalence_spec_polynomials (affineLine.isPullback k)
  DerivedAlgebras.isLocallyAlmostOfFiniteType_of_isEquivalence f hf
    (isLocallyAlmostOfFiniteType_affineLine k)

end FurtherNotions
