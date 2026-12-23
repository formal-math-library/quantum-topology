/-
One placed triple with a nonzero product gives all triples of the surgery on a binding one.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.Assembly
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.Assembly
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.PlacedRecords

/-!
# From one placed triple to all triples of the two-handle

A triple of curve families placed at a side of the surgered manifold, in subordinate position and
with the binding as a dual core, is the triple of the turned around two-handle at some choice of
paths.  So when its product is not zero on the generators of the canonical structure, the same
holds for every triple of the two-handle.

## Main results

* `FurtherProofs.ContactClass.IsTurnedTriple.hasNonzeroProducts`: one placed triple decides.
-/

open Set HeegaardFloer FloerAnalysis
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1}
  {π : X.carrier → ℂ} {S : BindingSurgery X K π} {E : DualTube X S.result S.tube.1}
  {D : MultiDiagram 3} {U : Set S.result.carrier} {e : D.Surface → S.result.carrier}

/-- **One placed triple decides**: when the product of one triple in subordinate position is not
zero on the generators of the canonical structure, so is that of every triple of the two-handle. -/
theorem IsTurnedTriple.hasNonzeroProducts (hD : IsTurnedTriple E D U e)
    (hE : ∀ y, E.toBase y ∉ S.tube.1.closedTube →
      S.cobordism.bordism.outEnd y = S.cylinder (E.toBase y, 1))
    (hU : MOV.IsSide (M := (reversed S.result).toClosed) U)
    (hX : MOV.IsSide (M := (reversed X).toClosed) (E.toBase '' U))
    (hs : ∀ m, HasSubordinatePosition (D.curve 2) (D.curve 1) (D.w m) 1)
    (hK : TurnedTwoHandleTriple.IsDualCore (E.toBase '' U)ᶜ
      (fun i => E.toBase ∘ e ∘ D.curve 2 i) (range (K 0)))
    (hQ : HasNonzeroProduct D 0 1 2 (placedGenerators U e S.canonicalClass)) :
    HasNonzeroProducts S := by
  obtain ⟨D₀, D₁, rfl, hw, h⟩ := hD.exists_turnedTwoHandleTriple S.isTwoHandle hE hU hX hs hK
  obtain ⟨J₀, h⟩ := AnalyticBridge.exists_of_holdsForGenericPath h
  obtain ⟨J, ⟨σ⟩⟩ := AnalyticBridge.exists_of_holdsForGenericPath h
  obtain ⟨h', hgen, -⟩ := isTurnedTriple_triple σ (pos_of_turnedTwoHandle σ) hE
  intro D₀' J₀' D' J' σ'
  refine hasNonzeroProduct_triple_of_triple σ (pos_of_turnedTwoHandle σ) σ' _ ?_
  exact hgen _ ▸ hD.hasNonzeroProduct_of_same_side h' hU hX (fun m _ => (hw m).symm) hQ

end FurtherProofs.ContactClass

end
