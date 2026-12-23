/-
Steps between pointed families and the official moves.
-/
import Canon.Lemmas.Links2.Proofs.AttachingCircles.Pointed

/-!
# Steps of pointed families

A step of the proofs is an isotopy or a handleslide between pointed families of circles that avoids
the basepoints.  It is an official move off the basepoints between official families.

## Main results

* `Published2.Links.AttachingCircles.isFamilyStep_iff`: the steps are the official moves.
-/

open Set FloerAnalysis Published2.AttachingCircles

namespace Published2.Links.AttachingCircles

/-- On a closed surface of genus `g` with `k` basepoints the steps between pointed families of
`g + k - 1` circles are the moves off the basepoints between sets of attaching circles. -/
theorem isFamilyStep_iff {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {g n k : ℕ} (hS : Surface.IsOfType S g 0 0) (hn : n + 1 = g + k) {w : Fin k → S}
    {γ γ' : Fin n → Circle → S} :
    INV.IsFamilyStep w γ γ' ↔ IsPointedSet w γ ∧ IsPointedSet w γ' ∧ IsMove (range w) γ γ' := by
  rw [← isPointedFamily_iff hS hn, ← isPointedFamily_iff hS hn]
  rfl

end Published2.Links.AttachingCircles
