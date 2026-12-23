/-
The step of the induction for a piece with one sheet.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Visible

/-!
# A piece that is cut along one sheet

If the map to the circle of a sheet is the exponential of a function on the piece, then the sheet
may be used for both signs of the double.  So an inductive property passes over the piece if it
passes over the children.

## Main results

* `FurtherProofs.PropertyP.IsInductive.passesOver_of_sheet`
-/

noncomputable section

open Set Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

/-- **The step with one sheet.** -/
theorem IsInductive.passesOver_of_sheet {V : ∀ (N : Type) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N], (N → ℂ) → (N → ℂ) → (N → ℂ) → Prop}
    (hV : IsInductive V) {P : PlacedPiece} (hE : P.piece.HasEdgeSutures)
    (hs : P.piece.sutures.Nonempty) {φ : P.space → ℂ} (hφ : P.piece.IsSheet φ)
    (hr : P.piece.HasReachingRim φ) {θ : P.space → ℝ} (hθ : Continuous θ)
    (hθφ : ∀ x, φ x = Complex.exp (θ x * Complex.I)) {w : ℝ} (hw : P.piece.IsAdmissibleWidth φ w)
    (hC : ∀ Q, P.piece.IsChildOfWidth φ w Q → PassesOver V ⟨P.space, Q⟩) : PassesOver V P := by
  have hC' : ∀ Q ∈ P.children φ w ∪ P.children φ w, PassesOver V Q := by
    rintro _ (⟨Q, hQ, rfl⟩ | ⟨Q, hQ, rfl⟩) <;> exact hC Q hQ
  refine ⟨hE, hs, fun S hS h => ?_⟩
  intro N _ _ _ _ _ _ o g a b E H hc
  have hD := H.hasDoubles o hc (by
      rintro Q (rfl | hQ)
      exacts [⟨hE, hs⟩, hS Q hQ]) ⟨hφ, hr⟩ ⟨hφ, hr⟩ isClosed_univ (subset_univ _)
    ⟨fun x => 2 * θ x, (continuous_const.mul hθ).continuousOn, fun x _ => by
      rw [hθφ, ← Complex.exp_add]
      push_cast
      ring_nf⟩ (B := ∅) (.inl (subset_univ _)) hw hw fun Q hQ => (hC' Q hQ).hasEdgeSutures
  rw [union_assoc] at hD
  exact hV.of_hasDoubles o H.toIsOddFibre hD (h.union hS hC')

end FurtherProofs.PropertyP

end
