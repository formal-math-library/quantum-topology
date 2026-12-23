/-
One triple for a surgery on a binding.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.Proofs.FibreGenus
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.PlacedProducts

/-!
# One triple for a surgery

For a surgery on the binding of an open book with pages of genus at least two, the claims of the
non-vanishing theorem follow from two properties: the plus group of the fibred manifold is infinite
cyclic, and one triple placed at a side, in subordinate position and with the binding as a dual
core, has a product that is not zero.  This file names the second.

## Main definitions

* `FurtherProofs.ContactClass.HasNonzeroTriple S`: there is such a triple.
-/

open Set HeegaardFloer FloerAnalysis
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {π : X.carrier → ℂ}

/-- Some triple placed at a side of the surgered manifold, in subordinate position and with the
binding as a dual core, has a product that is not zero on the canonical structure. -/
def HasNonzeroTriple [Fact (1 ≤ (3 : ℝ≥0∞))] (S : BindingSurgery X K π) : Prop :=
  ∃ (E : DualTube X S.result S.tube.1) (D : MultiDiagram 3) (U : Set S.result.carrier)
    (e : D.Surface → S.result.carrier), IsTurnedTriple E D U e ∧
    (∀ y, E.toBase y ∉ S.tube.1.closedTube →
      S.cobordism.bordism.outEnd y = S.cylinder (E.toBase y, 1)) ∧
    MOV.IsSide (M := (reversed S.result).toClosed) U ∧
    MOV.IsSide (M := (reversed X).toClosed) (E.toBase '' U) ∧
    (∀ m, HasSubordinatePosition (D.curve 2) (D.curve 1) (D.w m) 1) ∧
    TurnedTwoHandleTriple.IsDualCore (E.toBase '' U)ᶜ (fun i => E.toBase ∘ e ∘ D.curve 2 i)
      (range (K 0)) ∧
    HasNonzeroProduct D 0 1 2 (placedGenerators U e S.canonicalClass)

end FurtherProofs.ContactClass

end
