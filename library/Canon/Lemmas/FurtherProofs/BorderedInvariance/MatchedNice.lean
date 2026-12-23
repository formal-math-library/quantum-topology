/-
Type A modules of identified nice diagrams.
-/
import Canon.Lemmas.FurtherProofs.BorderedInvariance.MatchedDomains
import Canon.Lemmas.FurtherProofs.BorderedSlides.Elimination
import Canon.Lemmas.FurtherProofs.BorderedSlides.SingleChords

/-!
# Nice diagrams under matches

In a nice diagram only the curves without chords and with one chord are counted, and they are
counted by the rigid domains.  An identification of two nice diagrams that is smooth off the
punctures keeps the rigid domains, so the type A modules are homotopy equivalent, whatever the
charts at the punctures and the complex structures.

## Main results

* `FurtherProofs.BorderedInvariance.EndMatch.isHomotopyEquivalent`: the modules are equivalent.
-/

open BorderedFloer FloerTheory.BorderedPairing

namespace FurtherProofs.BorderedInvariance.EndMatch

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}
  {J : H.StructureFamily} {J' : H'.StructureFamily}

/-- **Identified nice diagrams have equivalent type A modules**, where the curves are counted by the
rigid domains. -/
theorem isHomotopyEquivalent (e : EndMatch H H') (hn : Gluing.IsNiceBordered H)
    (hn' : Gluing.IsNiceBordered H')
    (hc : ∀ ρs, (ρs = [] ∨ ∃ c ∈ properChords Z, ρs = [{c}]) → ∀ x y,
      H.curveCount J x y ρs = (rigidDomains H x y ρs).ncard)
    (hc' : ∀ ρs, (ρs = [] ∨ ∃ c ∈ properChords Z, ρs = [{c}]) → ∀ x y,
      H'.curveCount J' x y ρs = (rigidDomains H' x y ρs).ncard)
    {M M' : AInfinityModule (borderedDGA Z)} (hM : H.IsTypeAModule J M)
    (hM' : H'.IsTypeAModule J' M') : M.IsHomotopyEquivalent M' :=
  isHomotopyEquivalent_of_curveCount_eq (fun _ => d_mem_chordSubalgebra)
    (fun _ => exists_add_d_mem_chordSubalgebra) hn hn' e.generatorEquiv e.occupied_generatorEquiv
    (fun ρs hρ x y => by rw [hc ρs hρ, hc' ρs hρ, e.ncard_rigidDomains]) hM hM'

end FurtherProofs.BorderedInvariance.EndMatch
