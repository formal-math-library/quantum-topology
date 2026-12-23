import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.SourceZigzag

/-!
# The Γ-space of an infinite loop space as a functor

The proofs on invertible theories use the official Γ-space `⟨m⟩ ↦ Ω^∞ (E ∧ ⟨m⟩)` of the infinite
loop space of a spectrum as a functor of the spectrum `E`.

## Main results

* `Published2.Links.InfiniteLoopSpace.gammaFunctor_obj`: on spectra it is the official Γ-space.
* `Published2.Links.InfiniteLoopSpace.gammaFunctor_map_app`: on maps of spectra it is the official
  infinite loop space functor, applied to the smash products with the finite pointed sets.
-/

open CategoryTheory HigherCat
open CobordismProgram

namespace Published2.Links.InfiniteLoopSpace

/-- The functor of the proofs sends a spectrum to the official Γ-space of its infinite loop
space. -/
theorem gammaFunctor_obj (E : SequentialSpectrum.{0}) :
    gammaFunctor.obj E = infiniteLoopGamma E := rfl

/-- The functor of the proofs sends a map `f : E ⟶ E'` of spectra to the map of Γ-spaces whose value
at `⟨m⟩` is that of the official functor `Ω^∞` at `f ∧ ⟨m⟩ : E ∧ ⟨m⟩ ⟶ E' ∧ ⟨m⟩`. -/
theorem gammaFunctor_map_app {E E' : SequentialSpectrum.{0}} (f : E ⟶ E') (m : ℕ) :
    (gammaFunctor.map f).app (show SegalGamma from m) =
      infiniteLoop.map (SequentialSpectrum.smashPairMap (Fin (m + 1)) {0} f 0) := rfl

end Published2.Links.InfiniteLoopSpace
