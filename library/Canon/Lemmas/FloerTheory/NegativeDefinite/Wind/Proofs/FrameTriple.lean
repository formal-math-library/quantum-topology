/-
Three families of a quadruple as a pointed triple.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerAnalysis.SURG.TriangleQuadruple

/-!
# The triple of a frame

Three different families of the quadruple of a frame of small width are attaching circles in
general position pointed by the basepoint of the frame: with the lower circles, the meridian
system and the middle family this is the Heegaard triple of the two-handle.

## Main results

* `FloerTheory.NegativeDefinite.isPointedTriple_frame`: the triple is pointed.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ} {hε : 0 < ε}
  {hε' : ε ≤ 1}

/-- **The lower circles, the meridian system and the middle family form a pointed triple.** -/
theorem isPointedTriple_frame (h : F.IsSmall Q K circ lo hi ch q hε hε')
    (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ) :
    IsPointedTriple F.lower F.meridianSystem (F.middleSystem hε hε') F.base := by
  obtain ⟨n₀, n₁, n₂, -⟩ := h.base_notMem
  have hT : ∀ i j : Fin 4, i ≠ j →
      IsTransversePair (F.families hε hε' i) (F.families hε hε' j) :=
    fun i j hij k l s u e => by
      have h0 := h.crosses i j hij k l s u e
      rw [crossingSign]
      rcases lt_or_gt_of_ne h0 with h' | h'
      · rw [sign_neg h']; decide
      · rw [sign_pos h']; decide
  refine ⟨hS, ⟨F.lower_isSmoothEmbedding, F.lower_disjoint, F.lower_isPreconnected, n₀⟩,
    ⟨F.isSmoothEmbedding_meridianSystem, F.disjoint_meridianSystem, hc 1 (by decide), n₁⟩,
    ⟨F.isSmoothEmbedding_middleSystem hε (by linarith [h.lt_half]) h.le_radius,
      F.disjoint_middleSystem hε (by linarith [h.lt_half]) h.le_radius, hc 2 (by decide), n₂⟩,
    hT 0 1 (by decide), hT 0 2 (by decide), hT 1 2 (by decide), ?_⟩
  rw [inter_assoc]
  exact h.no_triple.1

end FloerTheory.NegativeDefinite

end
