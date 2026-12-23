/-
Hodge integrals are the numbers of the recursions.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.LowGenus
import Canon.Lemmas.StableMappingClass.Recon.Bridge.Proofs.FreeOfDeligneMumford

/-!
# The values of Hodge integrals

The classes `κ` and `ψ` generate the cohomology of the spaces of curves freely in large genus, by
the theorem of Madsen and Weiss.  With it Mumford's formula holds for the Hodge bundle, so the
Hodge integrals are the numbers of the recursions in every genus.

## Main results

* `GromovWitten.hasFreeClasses_data`: the theorem of Madsen and Weiss for the spaces of stable curves.
* `GromovWitten.hasHodgeNumbers`: the Hodge integrals are the numbers of the recursions.
-/

open StableMappingClass.Moduli StableMappingClass.Recon FurtherTheory

noncomputable section

namespace GromovWitten

/-- **The theorem of Madsen and Weiss** for the spaces of stable curves: the classes `κ` and `ψ` are
free in large genus. -/
theorem hasFreeClasses_data : HasFreeClasses DeligneMumford.data :=
  have hM := DeligneMumford.isDeligneMumford_data
  exists_isFreeUpTo_of_isDeligneMumford hM (gluingCalculus_of_isDeligneMumford hM).toPsiGluingFacts
    (forgetFacts_of_isDeligneMumford hM) (gluingBaseChange_of_isDeligneMumford hM)

/-- **The Hodge integrals are the numbers** of the recursions of Witten, Kontsevich and Mumford. -/
theorem hasHodgeNumbers (g : ℕ) : HasHodgeNumbers g :=
  hasHodgeNumbers_of_hasFreeClasses hasFreeClasses_data g

end GromovWitten
