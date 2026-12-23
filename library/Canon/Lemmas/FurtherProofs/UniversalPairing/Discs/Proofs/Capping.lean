/-
A cut along a disc is a capping.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.DiscCut
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Proofs.Capping

/-!
# Cuts along discs as cappings

A manifold cut along a properly embedded disc and completed by two boundary points is a capping of
it.

## Main results

* `UniversalPairing.IsDiscCut.isCapping`.
-/

open Set Function Topology BordismB KneserMilnor
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

variable {S S' : ClosedOrientedManifold 2} {A : SigmaManifold S} {A' : SigmaManifold S'}
  {k : Circle × ℝ → S.carrier} {d : Disc × ℝ → A.carrier}
  {i : EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2) → S'.carrier}
  {e : S.carrier → S'.carrier} {j : EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3 → A'.carrier}
  {f : A.carrier → A'.carrier}

/-- **A cut along a disc is a capping.** -/
theorem IsDiscCut.isCapping (h : IsDiscCut A A' k d i e j f) :
    IsCapping (k '' {q | q.2 = 0}) e (d '' {q | q.2 = 0}) f where
  isClosed := h.isThickDisc.isClosed_middle
  isPuncturing := by
    refine ⟨h.isCapped.isOpenEmbedding h.isThickDisc.isClosed_middle, ?_⟩
    rw [h.isCapped.image_compl, compl_compl]
    exact (toFinite {Sum.inl 0, Sum.inr 0}).image j
  boundaryMap_mem_iff := h.isThickDisc.boundaryMap_mem_iff
  apply_boundaryMap := h.apply_boundaryMap
  isLocalDiffeomorphAt := h.isCapped.isLocalDiffeomorphAt
  preservesAt := h.preservesAt

end UniversalPairing
