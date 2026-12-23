/-
Surgeries on framed knots one after the other as surgery steps between diagrams.
-/
import Canon.Lemmas.FloerAnalysis.Grid.DiagramDiffeomorph
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.Proofs.TwoHandleStep
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.Surgeries

/-!
# Sequences of two-handles

From a stabilisation of any diagram of a connected three-manifold, as many surgery steps as there
are two-handles lead to a diagram of the manifold at the other end.

## Main results

* `FurtherProofs.RibbonDiagrams.exists_isSurgeryChain`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace FurtherProofs.RibbonDiagrams

open FloerAnalysis

variable {M N : BordismB.ClosedOrientedManifold 3} {D : PointedDiagram} {k : ℕ}

/-- A diagram of a manifold is one of every manifold diffeomorphic to it with orientations. -/
theorem IsBasedDiagramOf.of_diffeomorphic (hD : IsBasedDiagramOf M D)
    (h : M.orientation.Diffeomorphic N.orientation) : IsBasedDiagramOf N D := by
  obtain ⟨hc, hk, H₁, H₂, ι, hι⟩ := hD
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.surjective.connectedSpace φ.continuous, hk, _, _, φ ∘ ι, hι.map_diffeomorph φ hφ⟩

/-- **From a stabilisation of any diagram of a manifold, surgery steps lead to a diagram of the
result of surgeries on framed knots**, one for each of them. -/
theorem exists_isSurgeryChain (h : IsSurgerySequence IsTwoHandleSurgery k M N)
    (hD : IsBasedDiagramOf M D) :
    ∃ r D' E, IsStabilisedLevel r D D' ∧ IsSurgeryChain k D' E ∧ IsBasedDiagramOf N E := by
  induction k generalizing M D with
  | zero => exact ⟨0, D, D, .refl D, .refl D, hD.of_diffeomorphic h⟩
  | succ k ih =>
    obtain ⟨M', ⟨hc, K, T, hT, hM'⟩, h⟩ := h
    have := hD.1
    obtain ⟨A, B, hA, hB, hAB⟩ := exists_isSurgeryStep_of_isOrientedDehnSurgery hT hM'
    exact exists_isSurgeryChain_cons hA hB hAB (fun _ hE => ih h hE) hD

end FurtherProofs.RibbonDiagrams

end
