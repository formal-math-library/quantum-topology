import Canon.Lemmas.FloerAnalysis.SURG.TriangleQuadruple
import Canon.Lemmas.NegativeDefiniteFilling.Winding.Frame

/-!
# Admissible quadruples at the inner basepoints of a push

The quadruples of the frames pushed round the annulus differ in the basepoint alone.  Most turns
of the construction ask that those at the inner basepoints be admissible.

## Main definitions

* `FloerTheory.NegativeDefinite.IsAdmissibleInside`: the quadruples at the inner basepoints are
  admissible.
-/

open scoped Manifold ContDiff

open Set Function Manifold3 FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Winding

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {F : TriangleFrame S t} {a : ℕ} {w : ℝ} {h : IsPush F a w} {ha : 0 < a} {k : ℕ}
  {hk : k ≤ a} {Q K' : Set S} {circ : S → Fin (t + 1)} {lo up : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ} {hε : 0 < ε}
  {hε' : ε ≤ 1}

/-- The quadruples of the frames at the inner basepoints of a push are admissible. -/
def IsAdmissibleInside
    (hall : ∀ i (hi : i ≤ a), (h.frame ha hi).IsSmall Q K' circ lo up ch q hε hε')
    (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hc : ∀ l, l ≠ 0 → IsPreconnected (circleSet ((h.frame ha hk).families hε hε' l))ᶜ) : Prop :=
  ∀ i (_ : 0 < i) (hia : i < a),
    ((h.frame ha hia.le).quadruple (hall i hia.le) hS hc).IsAdmissible

end FloerTheory.NegativeDefinite

end
