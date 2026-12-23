import Canon.Lemmas.CobordismProgram.SpectrumRealisation.Adjunction
import Canon.Published2.Spectrum.RealisationAdjunction

/-!
# The unit and the counit of realisation and singular complex

The proofs on bordism spectra have the unit `CobordismProgram.realisationUnit` and the counit
`CobordismProgram.realisationCounit` of the adjunction between realisation and singular complex of
spectra.  They are the official ones.

## Main statements

* `Published2.Links.Spectrum.realisationUnit_eq`
* `Published2.Links.Spectrum.realisationCounit_eq`
* `Published2.Links.Spectrum.realisationCounitAt_eq`
-/

universe u

namespace Published2.Links.Spectrum

open Published2.RealisationAdjunction

/-- **The map of a spectrum to the singular complex of its realisation** in the proofs is the
official unit. -/
theorem realisationUnit_eq : CobordismProgram.realisationUnit.{u} = unit :=
  rfl

/-- **The map of the realisation of a singular complex to the spectrum** in the proofs is the
official counit. -/
theorem realisationCounit_eq : CobordismProgram.realisationCounit.{u} = counit :=
  rfl

/-- For every spectrum `X`, the map `|Sing X| ⟶ X` of the proofs is the component of the official
counit at `X`. -/
theorem realisationCounitAt_eq (X : SequentialSpectrum.{u}) :
    CobordismProgram.realisationCounitAt X = counit.app X :=
  rfl

end Published2.Links.Spectrum
