/-
Conjugation carries naturality maps to naturality maps.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.BasedDiffeomorphism
import Canon.Lemmas.FurtherProofs.FloerNaturality.ConjugateCounts.Proofs.ConjugateCounts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Conjugation.SingleMoves
import Canon.Lemmas.FurtherProofs.FloerNaturality.Conjugation.SmallPerturbation
import Canon.StatementNotions.ChainNaturality

/-!
# Conjugate naturality maps

Conjugation carries the maps of each kind of move to maps of moves, those of the lower circles to
those of the upper circles and conversely, and the others to their own kind.  So the map of
conjugate complexes that a naturality map gives is a naturality map.

## Main results

* `FurtherProofs.FloerNaturality.isNaturalityMap_conjugate`: conjugate naturality maps.
-/

open scoped Manifold ContDiff
open HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis StatementNotions

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour}
  {s s' : Manifold.VectorFieldClass (𝓡 3) X.carrier} (hs : SmoothEulerStructure.conj s = s')

/-- **Conjugation carries naturality maps to naturality maps.** -/
theorem isNaturalityMap_conjugate {n m : FloerVertex X f s} {φ : n.Chains →ₗ[ZMod 2] m.Chains}
    (h : IsNaturalityMap n m φ) :
    IsNaturalityMap (conjugateVertex hs n) (conjugateVertex hs m) (conjugateMap hs φ) := by
  induction h with
  | refl n => exact conjugateMap_id (n := n) hs ▸ .refl _
  | lower σ φ hφ => exact .upper _ _ (isUpperChainMap_conjugate hs σ hφ)
  | upper σ φ hφ => exact .lower _ _ (isLowerChainMap_conjugate hs σ hφ)
  | @stabilisation n m K ha hK ε J' stretched long φ hφ =>
    exact .stabilisation (n := conjugateVertex hs n) (n' := conjugateVertex hs m) K.conjugate
      (hs ▸ isAdmissibleFor_conjugateDiagram n.diagram ha) (hK.conjugate hs (conj_symm hs)) ε _
      (isStretchedStabilisation_conjugate stretched)
      (hs ▸ long.conjugate n.mem_generic.1.1) _
      (isStabilisationChainMap_conjugate hs stretched.1 hφ)
  | @diffeomorphism n m d hd h hh φ hφ =>
    exact .diffeomorphism d hd _
      (hh.conjugate (isConjugate_conjugateVertex hs n) (isConjugate_conjugateVertex hs m)) _
      (conjugateMap_sameGenerators hs h ▸ areHomotopic_conjugateMap hs hφ)
  | continuation φ hφ => exact .continuation _ (isContinuationChainMap_conjugate hs hφ)
  | @perturbation n m hp h hh φ hφ =>
    exact .perturbation (areJoinedByRegularChoices_conjugate hs hp) _
      (hh.conjugate (isConjugate_conjugateVertex hs n).1 (isConjugate_conjugateVertex hs m).1) _
      (conjugateMap_sameGenerators hs h ▸ areHomotopic_conjugateMap hs hφ)
  | symm _ ψ hψ ih => exact .symm ih _ (isHomotopyInverse_conjugateMap hs hψ)
  | trans _ _ ih ih' => exact conjugateMap_comp hs _ _ ▸ ih.trans ih'

end FurtherProofs.FloerNaturality

end
