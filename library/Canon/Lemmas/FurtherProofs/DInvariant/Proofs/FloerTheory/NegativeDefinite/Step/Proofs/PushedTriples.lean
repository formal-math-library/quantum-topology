import Canon.Lemmas.FloerTheory.NegativeDefinite.Step.Proofs.FrameTriple
import Canon.Lemmas.NegativeDefiniteFilling.Winding.Frame

/-!
# The triples of the turns of a pushed frame

The frames of a pushed frame have the same curves at all turns and differ in their basepoints
alone.  So at the basepoint of each turn the triple of any other turn is a triple of a two-handle
with the first top as its top generator.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.triples_of_isPush`: the triple of one turn
  at the basepoint of another.
-/

open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Winding

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {t : ℕ} {F : TriangleFrame S t} {a m i : ℕ} {w ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}
  {Q K : Set S} {circ : S → Fin (t + 1)} {lo up : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}

/-- **The triple of one turn at the basepoint of another**: it is a pointed triple and a triple of a
two-handle, the basepoint lies off its curves, and the first top is its top generator. -/
theorem triples_of_isPush (h : IsPush F a w) (ha : 0 < a) (hm : m ≤ a) (hi : i ≤ a)
    (hs : (h.frame ha hi).IsSmall Q K circ lo up ch q hε hε') (hεw : 4 * ε ≤ w)
    (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hc : ∀ k, k ≠ 0 → IsPreconnected (circleSet ((h.frame ha hm).families hε hε' k))ᶜ) :
    IsPointedTriple (h.frame ha hm).lower (h.frame ha hm).meridianSystem
        ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a i) ∧
      pushPoint F w a i ∈ offTriple (h.frame ha hm).lower (h.frame ha hm).meridianSystem
        ((h.frame ha hm).middleSystem hε hε') ∧
      IsTwoHandleTriple (h.frame ha hm).lower (h.frame ha hm).meridianSystem
        ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a i) 1 ∧
      IsTopIntersectionPoint (range ∘ (h.frame ha hm).meridianSystem)
        (range ∘ (h.frame ha hm).middleSystem hε hε') (pushPoint F w a i)
        ((h.frame ha hm).topFirst ε) :=
  pushFrame_triples h ha hm hi hs hεw hS hc

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
