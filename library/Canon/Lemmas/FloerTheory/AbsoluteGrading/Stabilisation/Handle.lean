/-
Three circles of the torus of a stabilisation, any two of which meet once.
-/
import Canon.Lemmas.FloerAnalysis.Stab.ModelDiagram
import Canon.Lemmas.FloerAnalysis.Stab.ModelDomains

/-!
# The circles of a handle

A triple of attaching families is stabilised on the surface sewn to the torus of two angles by
three circles of the torus, off the coordinate at the puncture, any two of which meet once and
transversally and all three nowhere.  Any two of them are the new circles of a stabilisation.  A
function on the regions of the old triple and one on those of the new circles that vanishes next to
the puncture are glued to a function on the surface.

## Main definitions

* `FloerTheory.AbsoluteGrading.IsHandleTriple δ`: the three circles.
* `FloerTheory.AbsoluteGrading.handleDomain c f h`: the glued function.

## Main results

* `FloerTheory.AbsoluteGrading.IsHandleTriple.reindex`: renumbered circles.
-/

open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FloerTheory.AbsoluteGrading

/-- Three circles of the torus off the coordinate at the puncture, with connected complements, any
two meeting once and transversally, with no common point. -/
structure IsHandleTriple (δ : Fin 3 → Circle → AngleTorus) : Prop where
  /-- They are smooth. -/
  contMDiff : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => δ i (Circle.exp θ)
  /-- They are injective. -/
  injective : ∀ i, Injective (δ i)
  /-- They are regular. -/
  velocity_ne_zero : ∀ i s, velocity (δ i) s ≠ 0
  /-- They avoid the coordinate at the puncture. -/
  notMem : ∀ i t, δ i t ∉ (torusCoordinates.coord 0).source
  /-- None separates the torus. -/
  isPreconnected_compl : ∀ i, IsPreconnected (range (δ i))ᶜ
  /-- Two of them meet in one point. -/
  meet_once : ∀ i j, i ≠ j → ∃ p, range (δ i) ∩ range (δ j) = {p}
  /-- They cross there. -/
  transverse : ∀ i j, i ≠ j → ∀ s t, δ i s = δ j t →
    (conj (velocity (δ i) s) * velocity (δ j) t).im ≠ 0
  /-- No point is on all three. -/
  triple : range (δ 0) ∩ range (δ 1) ∩ range (δ 2) = ∅

/-- Renumbered circles are again three such circles. -/
theorem IsHandleTriple.reindex {δ : Fin 3 → Circle → AngleTorus} (h : IsHandleTriple δ)
    (σ : Equiv.Perm (Fin 3)) : IsHandleTriple (δ ∘ σ) where
  contMDiff i := h.contMDiff _
  injective i := h.injective _
  velocity_ne_zero i := h.velocity_ne_zero _
  notMem i := h.notMem _
  isPreconnected_compl i := h.isPreconnected_compl _
  meet_once i j hij := h.meet_once _ _ (σ.injective.ne hij)
  transverse i j hij := h.transverse _ _ (σ.injective.ne hij)
  triple := by
    refine eq_empty_of_forall_notMem fun p hp => ?_
    have hall : ∀ i, p ∈ range (δ i) := fun i => by
      rw [← σ.apply_symm_apply i]
      rcases hp with ⟨⟨h0, h1⟩, h2⟩
      match σ.symm i with
      | 0 => exact h0
      | 1 => exact h1
      | 2 => exact h2
    exact h.triple.subset ⟨⟨hall 0, hall 1⟩, hall 2⟩

variable {D : PointedDiagram}

open Classical in
/-- A function of the old surface and one of the torus glued: the first on the old piece, the
second plus the value of the first at the point of the connected sum elsewhere. -/
def handleDomain (c : BoundaryCoordinates D.Surface 1) (f : D.Surface → ℤ)
    (h : AngleTorus → ℤ) : ModelSurface c → ℤ := fun q =>
  if q ∈ (oldPiece c).target then f ((oldPiece c).symm q)
    else f (c.point 0) + h ((newMap c).symm q)

end FloerTheory.AbsoluteGrading
