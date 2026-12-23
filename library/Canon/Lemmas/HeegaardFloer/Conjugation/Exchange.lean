/-
The conjugation map of a Heegaard pair with a symmetry that exchanges the handlebodies.
-/
import Canon.Lemmas.StatementNotions.ChainNaturality.Exchange

/-!
# Conjugation maps of pairs with an exchange of the handlebodies

Let a diffeomorphism isotopic to the identity carry a Heegaard pair to its conjugate.  Then `η`
followed by the map back along the diffeomorphism, one elementary move, is a conjugation map, from
each `Spin^c` structure to its conjugate.

## Main results

* `HeegaardFloer.Conjugation.isChainMoveComposite_pushChains_symm`: the map back.
* `HeegaardFloer.Conjugation.isConjugationMapTo_of_exchange`: the statement above.
-/

open scoped Manifold ContDiff
open FloerAnalysis StatementNotions

noncomputable section

namespace HeegaardFloer.Conjugation

variable {X : BasedThreeManifold} {f : Flavour} {s s' : X.SpinClass} {e : BasedDiffeomorphism X X}

/-- The map back along a diffeomorphism isotopic to the identity is the composite of one move. -/
theorem isChainMoveComposite_pushChains_symm (m : FloerVertex X f s) (he : e.IsIsotopicToId) :
    IsChainMoveComposite
      (m.push e (FloerTheory.NaturalitySystem.pushesForward_of_isIsotopicToId he s)) m
      (m.pushChains (FloerTheory.NaturalitySystem.pushesForward_of_isIsotopicToId he
        s)).symm.toLinearMap :=
  have hp := FloerTheory.NaturalitySystem.pushesForward_of_isIsotopicToId he s
  have h : IsChainMoveComposite m (m.push e hp) (m.pushChains hp).toLinearMap :=
    .move (.tautological m (m.push e hp) e he ⟨_, isTransport_carriedDiagram e m.diagram m.path⟩) _
      ⟨_, isTransport_carriedDiagram e m.diagram m.path,
        ChainNaturality.areHomotopic_pushChains m hp⟩
  h.symm _ (ChainNaturality.isHomotopyInverse_pushChains m hp)

/-- **The conjugation map of a pair with an exchange.** -/
theorem isConjugationMapTo_of_exchange {n : FloerVertex X f s} {m : FloerVertex X f s'}
    (hs : SmoothEulerStructure.conj s = s')
    (hm : (⟨m.diagram, m.path⟩ : (D : AnalyticDiagram X.orientation) × D.StructurePath) =
      ⟨n.diagram, n.path⟩) (he : e.IsIsotopicToId)
    {ν : n.diagram.Surface ≃ₜ m.diagram.Surface}
    (hc : n.IsConjugate
      (m.push e (FloerTheory.NaturalitySystem.pushesForward_of_isIsotopicToId he s')) ν) :
    n.IsConjugationMapTo m (n.carryTuples m ν) := by
  refine ⟨hs, hm, m.push e _, ν, _, hc, isChainMoveComposite_pushChains_symm m he, ?_⟩
  rw [← ChainNaturality.pushChains_symm_comp_carryTuples
    (FloerTheory.NaturalitySystem.pushesForward_of_isIsotopicToId he s'), ← hc.conjugationIso_eq hs]
  exact ((ChainNaturality.isHomotopyInverse_pushChains m _).2.1.comp
    (hc.isEquivariantChainMap_conjugationIso hs (hs ▸ conj_conj_class s))).homotopic

end HeegaardFloer.Conjugation

end
