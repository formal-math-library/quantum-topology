/-
Every pants decomposition of a punctured surface has seam curves.
-/
import Canon.Lemmas.FurtherTheory.SeamSystem.Seams
import Canon.Teichmuller.TwistCoordinate

/-!
# Seam systems

Every pants decomposition of a punctured surface has seam curves, which cross each curve of the
decomposition and cut every pair of pants into two hexagons.  This is
`FurtherTheory.SeamSystem.exists_seams` for the notion `Teichmuller.IsPantsSystem`.

## Main results

* `FurtherTheory.exists_seamSystem`
-/

open Set Topology

noncomputable section

namespace FurtherTheory

/-- **Seam systems.**  Every pants decomposition of a punctured surface has seam curves through
the first points of its curves. -/
theorem exists_seamSystem {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    {ι : S → Sbar} {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n) {κ : Type*} [Finite κ]
    {c : κ → C(Circle, S)} (hc : Teichmuller.IsPantsSystem c) :
    ∃ A : Set S, Teichmuller.FurtherTheory.IsSeamSystem c A ∧ ∀ i, c i 1 ∈ A :=
  SeamSystem.exists_seams hS hc.1 hc.2.1 hc.2.2.1

end FurtherTheory
