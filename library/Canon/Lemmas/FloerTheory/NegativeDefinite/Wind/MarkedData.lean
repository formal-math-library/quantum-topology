/-
Data of the quadruples of pushed frames read at other basepoints.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleQuadruple
import Canon.Lemmas.NegativeDefiniteFilling.Winding.Frame

/-!
# Data read at another basepoint of the annulus

The quadruples of the pushed frames differ in the basepoint alone, so data of one of them in which
another basepoint is a marked point are data of the quadruple at that basepoint.

## Main definitions

* `FloerTheory.NegativeDefinite.pushData`: data read at another basepoint.
-/

open scoped Manifold ContDiff
open Set Function Manifold3 FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Winding

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {F : TriangleFrame S t} {a : ℕ} {w : ℝ} {h : IsPush F a w} {ha : 0 < a} {k i : ℕ}
  {hk : k ≤ a} {hi : i ≤ a} {Q K' : Set S} {circ : S → Fin (t + 1)} {lo up : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ} {hε : 0 < ε}
  {hε' : ε ≤ 1} {hs : (h.frame ha hk).IsSmall Q K' circ lo up ch q hε hε'}
  {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
  {hc : ∀ l, l ≠ 0 → IsPreconnected (circleSet ((h.frame ha hk).families hε hε' l))ᶜ}

/-- Data of the quadruple at one basepoint in which another is marked, as data of the quadruple
at that basepoint: the same marked points, set about the diagonal and metric. -/
def pushData (Δ : MultiAnalyticData ((h.frame ha hk).quadruple hs hS hc))
    (hsi : (h.frame ha hi).IsSmall Q K' circ lo up ch q hε hε')
    (hz : pushPoint F w a i ∈ Δ.marked) :
    MultiAnalyticData ((h.frame ha hi).quadruple hsi hS hc) :=
  ⟨Δ.marked, Δ.nearDiagonal, Δ.metric, Δ.exists_isNearlySymmetric, Δ.meetsEveryRegion,
    fun _ => hz, Δ.disjoint_closure⟩

end FloerTheory.NegativeDefinite

end
