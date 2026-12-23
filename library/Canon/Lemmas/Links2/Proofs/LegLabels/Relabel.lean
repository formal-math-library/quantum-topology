/-
Changing the colours of the legs of a Jacobi diagram, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.Jacobi.Matching
import Canon.Other.Proofs.FiniteType.Jacobi.MapColour
import Canon.Published2.LegLabels.Relabel

/-!
# Changing the colours of the legs

The proofs change the colours of the legs of a Jacobi diagram along a map of colours,
`Canon.FiniteType.JacobiDiagram.mapColour`.  Officially a diagram in which every component meets the
skeleton or has a leg is a `Jacobi.MixedDiagram`, and the change of its colours is
`Published2.LegLabels.relabel`.  The two agree, for every skeleton.

## Main definition and statement

* `Published2.Links.LegLabels.toMixed`: a diagram of the proofs as an official diagram.
* `Published2.Links.LegLabels.toMixed_mapColour`: the changes of colours agree.
-/

open Jacobi Canon.FiniteType
open Published2.Links.Jacobi (graph Tip toTangle)

namespace Published2.Links.LegLabels

variable {X : Skeleton} {C C' : Type}

/-- A diagram of the proofs without closed components as an official diagram on the same intervals
and circles: its univalent vertices are the points on the skeleton, in their order along it, and the
legs with their colours. -/
def toMixed (D : JacobiDiagram X C) (h : D.HasNoClosedComponent) :
    MixedDiagram (Fin X.numIntervals) (Fin X.numCircles) C (Fin D.numVertices) (Tip D) where
  toDiagram := graph D
  linked_leg := (toTangle D h).linked_leg
  place := Sum.map (fun p => p.1.swap) D.colour
  alongInterval i := List.ofFn fun p => .inl ⟨.inr i, p⟩
  alongCircle c := (List.ofFn fun p => .inl ⟨.inl c, p⟩ : List (Tip D))
  nodup_alongInterval i := List.nodup_ofFn.2 fun p q h => by simpa using h
  nodup_alongCircle c := List.nodup_ofFn.2 fun p q h => by simpa using h
  mem_alongInterval_iff i l := by
    refine List.mem_ofFn.trans ⟨?_, fun h => ?_⟩
    · rintro ⟨p, rfl⟩
      rfl
    · rcases l with ⟨x | x, p⟩ | j <;> cases h
      exact ⟨p, rfl⟩
  mem_alongCircle_iff c l := by
    refine List.mem_ofFn.trans ⟨?_, fun h => ?_⟩
    · rintro ⟨p, rfl⟩
      rfl
    · rcases l with ⟨x | x, p⟩ | j <;> cases h
      exact ⟨p, rfl⟩

/-- **The changes of colours agree**: the diagram of the proofs with its colours changed along `f`
is the official relabelling along `f`, for every map `f` of colours and every diagram without closed
components. -/
theorem toMixed_mapColour (f : C → C') (D : JacobiDiagram X C) (h : D.HasNoClosedComponent) :
    toMixed (D.mapColour f) h = Published2.LegLabels.relabel f (toMixed D h) := by
  let M := toMixed D h
  have key : ∀ q, q = Sum.map id f ∘ M.place → ∀ h₁ h₂, (⟨M.toOpenDiagram, q, M.alongInterval,
      M.alongCircle, M.nodup_alongInterval, M.nodup_alongCircle, h₁, h₂⟩ :
        MixedDiagram _ _ C' _ _) = Published2.LegLabels.relabel f M := by
    rintro _ rfl _ _
    rfl
  exact key _ (funext fun l => by rcases l with p | j <;> rfl) _ _

end Published2.Links.LegLabels
