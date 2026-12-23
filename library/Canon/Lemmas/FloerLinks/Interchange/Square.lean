/-
Four webs that two pieces in disjoint discs lead between in either order.
-/
import Canon.Lemmas.FloerLinks.Locality.Basic

/-!
# Squares of webs for two discs

A piece in one disc and a piece in another, taken in either order, lead between four webs: the
first changes only the inside of its disc, the second only that of the other.

## Main definitions

* `FloerLinks.Interchange.IsSquare`: the four webs.

## Main results

* `FloerLinks.Interchange.IsSquare.symm`: the square with the discs exchanged.
-/

open GlFoam FoamCat FloerLinks.OneLine

namespace FloerLinks.Interchange

variable {N : ℕ} {Γ Γ₁ Γ₂ Γ' : PlaneWeb} {U U' : Set (ℝ × ℝ)}

/-- Two disjoint strictly convex closed discs and four webs: from `Γ` a change inside `U` leads to
`Γ₁` and one inside `U'` from there to `Γ'`, and in the other order one passes `Γ₂`. -/
structure IsSquare (N : ℕ) (U U' : Set (ℝ × ℝ)) (Γ Γ₁ Γ₂ Γ' : PlaneWeb) : Prop where
  /-- The first disc is strictly convex. -/
  strict : StrictConvex ℝ U
  /-- The second disc is strictly convex. -/
  strict' : StrictConvex ℝ U'
  /-- The first disc is closed. -/
  closed : IsClosed U
  /-- The second disc is closed. -/
  closed' : IsClosed U'
  /-- The discs are disjoint. -/
  disjoint : Disjoint U U'
  /-- Near the rim of the first disc all four webs are arcs. -/
  arcs : ∀ A ∈ [Γ, Γ₁, Γ₂, Γ'], IsArcEnd U A
  /-- Near the rim of the second disc all four webs are arcs. -/
  arcs' : ∀ A ∈ [Γ, Γ₁, Γ₂, Γ'], IsArcEnd U' A
  /-- The first change keeps the outside of the first disc. -/
  outer : outerSegments U Γ = outerSegments U Γ₁
  /-- Taken second, it does so too. -/
  outerTop : outerSegments U Γ₂ = outerSegments U Γ'
  /-- The second change keeps the outside of the second disc. -/
  outer' : outerSegments U' Γ = outerSegments U' Γ₂
  /-- Taken second, it does so too. -/
  outerTop' : outerSegments U' Γ₁ = outerSegments U' Γ'
  /-- The colourings of all four webs can be filled. -/
  fillable : ∀ A ∈ [Γ, Γ₁, Γ₂, Γ'], ∀ γ : Fin A.numEdges → Finset (Fin N), A.IsColouring γ →
    FoamBetween.IsFillable γ

/-- The square with the discs exchanged. -/
theorem IsSquare.symm (h : IsSquare N U U' Γ Γ₁ Γ₂ Γ') : IsSquare N U' U Γ Γ₂ Γ₁ Γ' where
  strict := h.strict'
  strict' := h.strict
  closed := h.closed'
  closed' := h.closed
  disjoint := h.disjoint.symm
  arcs A hA := h.arcs' A (by simp only [List.mem_cons, List.not_mem_nil] at hA ⊢; tauto)
  arcs' A hA := h.arcs A (by simp only [List.mem_cons, List.not_mem_nil] at hA ⊢; tauto)
  outer := h.outer'
  outerTop := h.outerTop'
  outer' := h.outer
  outerTop' := h.outerTop
  fillable A hA := h.fillable A (by simp only [List.mem_cons, List.not_mem_nil] at hA ⊢; tauto)

end FloerLinks.Interchange
