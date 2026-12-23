import Canon.Lemmas.HandleCalculus.Proofs.Crossing.Box
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SmallFacts.Proofs.SaddleCoordinates
import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# Boxes at linear zeros of index two

A linear chart at a zero of index two, read in pairs of complex numbers and scaled down, is a box
of the flow.  So finitely many such zeros have boxes with disjoint images.  Along the first axis
an orbit in a box tends to the centre and meets the unit circle there only once.

## Main results

* `FurtherProofs.DInvariant.HandleCalculus.Cerf.isFlowBox_precomp`: boxes in linearly changed
  coordinates. -/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.HandleCalculus.Cerf

/-! ### The squashed plane -/

/-! ### Boxes -/

/-- Pairs of complex numbers as points of four-space. -/
def boxCoords : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin
    4) := SmallFacts.saddleEquiv (LinearIsometryEquiv.refl ℝ ℂ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {φ : ℝ → M → M}

/-- A box in coordinates changed by a linear map which commutes with the flow of boxes and keeps
the box is a box. -/
theorem isFlowBox_precomp {c : ℂ × ℂ → M} (hc : IsFlowBox φ c) (L : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ))
    (hm : ∀ p ∈ boxDomain, L p ∈ (boxDomain : Set (ℂ × ℂ)))
    (hL : ∀ t p, boxFlow t (L p) = L (boxFlow t p)) : IsFlowBox φ fun p => c (L p) where
  isLocalDiffeomorphAt p hp := (L.toDiffeomorph.isLocalDiffeomorph p).comp (K := 𝓡 4) (P := M)
    (g := c) (hg := hc.isLocalDiffeomorphAt _ (hm p hp))
  injOn := hc.injOn.comp L.injective.injOn fun p hp => hm p hp
  flow_eq p hp t ht := by
    show φ t (c (L p)) = c (L (boxFlow t p))
    rw [hc.flow_eq _ (hm p hp) t (by rw [hL]; exact hm _ ht), hL]

end FurtherProofs.DInvariant.HandleCalculus.Cerf

end
