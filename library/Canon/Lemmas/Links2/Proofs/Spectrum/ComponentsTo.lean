/-
The components of the spaces of maps into a spectrum and the cohomology it represents.
-/
import Canon.Lemmas.CobordismProgram.SpectrumMaps.Components
import Canon.Published2.SpectrumClasses.Cohomology

/-!
# Components of the spaces of maps into a spectrum

## Main results

* `Published2.Links.Spectrum.componentsTo_eq`: for an Ω-spectrum `F` the functor of the proofs that
  sends a spectrum `E` to the components of the space of maps from `E` to `F` is the official
  cohomology `[-, F]`. The two differ only in where the opposite category stands.
-/

universe u

open CategoryTheory CobordismProgram

namespace Published2.Links.Spectrum

/-- The components of the spaces of maps into an Ω-spectrum are the cohomology it represents. -/
theorem componentsTo_eq (F : SSet.Spectrum.OmegaSpectrum.{u}) :
    coherentMapsSpace.componentsTo F.obj = (SpectrumClasses.cohomology F).rightOp :=
  rfl

end Published2.Links.Spectrum
