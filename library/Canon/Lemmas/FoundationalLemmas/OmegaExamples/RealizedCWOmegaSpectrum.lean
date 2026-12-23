import Canon.Lemmas.FoundationalLemmas.OmegaExamples.RealizationCWComplex
import Canon.Lemmas.FoundationalLemmas.OmegaExamples.RealizedOmegaSpectrum
import Canon.Topology.OmegaSpectrum.CW

/-!
# The realisation of an Ω-spectrum of simplicial sets as an Ω-spectrum of CW complexes

A spectrum of Kan complexes whose adjoint structure maps are weak equivalences realises to an
Ω-spectrum of CW complexes in the sense of `Topology.CWOmegaSpectrum`: the spaces are the
realisations of the levels.

## Main definitions

* `FoundationalLemmas.OmegaExamples.realizedOmegaSpectrum`: the realised Ω-spectrum.
-/

noncomputable section

open CategoryTheory Simplicial CobordismProgram HigherCat
open scoped Topology Topology.Homotopy

namespace FoundationalLemmas.OmegaExamples

variable (X : SSet.Spectrum.{0})

/-- The Ω-spectrum of CW complexes of a spectrum of Kan complexes with weak equivalences as
adjoint structure maps: `K_n` is the realisation of the level `n`. -/
def realizedOmegaSpectrum (hK : ∀ m, SSet.KanComplex (X.X m))
    (hX : ∀ m, IsWeakEquivalence (X.adjointStructureMap m)) : Topology.CWOmegaSpectrum.{0} where
  space n := (spectrumRealisation.obj X).space n
  t2Space _ := SSet.t2Space_toTop
  cwComplex n := realizationCWComplex (X.X n)
  base n := (spectrumRealisation.obj X).base n
  map n := toLoops (spectrumRealisation.obj X) n
  map_base n := toLoops_base (spectrumRealisation.obj X) n
  isWeakHomotopyEquiv_map n := isWeakHomotopyEquiv_toLoops X hK hX n

end FoundationalLemmas.OmegaExamples
