/-
Two isotopies that change two diagrams alike outside a disc and follow the free arcs inside.
-/
import Canon.Lemmas.FloerLinks.TraceMatching.FreeArcs
import Canon.FoamCategories.Lasagna.MoveMaps

/-!
# Changes of the outside of a disc

Two diagrams that agree outside a disc are changed by isotopies of the plane to two that again
agree outside and have the same insides.  The changes are alike when inside every plain point stays
on its free arc, outside every plain point of the new diagrams has one point that both isotopies
bring to its free arc, and the crossings outside go to the same places.

## Main definitions

* `FloerLinks.TangleMaps.FollowsOutside`: the two changes are alike.
-/

open GlFoam FoamCat

namespace FloerLinks.TangleMaps

open TraceMatching

/-- The isotopies `ψ` of `A` to `A₂` and `ψ'` of `B` to `B₂` keep the plain points in the set on
their free arcs and are alike outside, where the first `m` crossings lie. -/
structure FollowsOutside (A B A₂ B₂ : DrawnDiagram) (U : Set (ℝ × ℝ)) (m : ℕ)
    (ψ ψ' : PlaneIsotopy) : Prop where
  /-- Inside, the first isotopy keeps plain points on their free arcs. -/
  inside : ∀ x ∈ plainSupport A, x ∈ U → JoinedIn (freeSupport A₂) (ψ.toFun 1 x) x
  /-- Inside, so does the second. -/
  inside' : ∀ x ∈ plainSupport B, x ∈ U → JoinedIn (freeSupport B₂) (ψ'.toFun 1 x) x
  /-- Outside, one point reaches the free arc of each plain point along both isotopies. -/
  outside : ∀ z ∈ plainSupport A₂, z ∉ interior U → ∃ x ∈ plainSupport A, x ∉ interior U ∧
    JoinedIn (freeSupport A₂) (ψ.toFun 1 x) z ∧ JoinedIn (freeSupport B₂) (ψ'.toFun 1 x) z
  /-- The crossings outside go to the same places. -/
  crossing : ∀ (c : Fin A.numCrossings) (c' : Fin B.numCrossings), (c : ℕ) = c' → (c : ℕ) < m →
    ψ.toFun 1 (A.tail (A.overEdge c)) = ψ'.toFun 1 (B.tail (B.overEdge c'))

end FloerLinks.TangleMaps
