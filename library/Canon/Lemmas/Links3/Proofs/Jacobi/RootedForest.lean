import Canon.Lemmas.Jacobi.Forest.RootedForest
import Canon.Published3.Jacobi.RootedForest

/-!
# Rooted forests

The proofs read a diagram without cycles from its legs at a site `z`. It is a rooted forest if every
other leg is met by one of these readings, and none of the legs at `z` is. This says that every
component has exactly one leg at `z`, as in the official definition.
-/

namespace Published3.Links.RootedForest

open Jacobi

variable {S : Type}

/-- Two different legs are in one component exactly if one is met by the reading from the other. -/
theorem linked_iff {V L : Type*} (D : Diagram V L) (r l : L) :
    D.Linked (Sum.inr r) (Sum.inr l) ↔ l = r ∨ D.Sees (Sum.inr r) l := by
  constructor
  · intro h
    refine (Diagram.exists_walk_of_linked_leg h).imp (fun h => Sum.inr_injective h) ?_
    rintro ⟨y, hy, hyl⟩
    exact ⟨y, hy, Diagram.eq_inr_of_vertexOf_eq hyl⟩
  · rintro (rfl | ⟨y, hy, hyl⟩)
    · exact Relation.ReflTransGen.refl
    · have h := Diagram.linked_pair_of_reflTransGen_step hy
      rwa [hyl] at h

/-- **Rooted forests** are the official ones. -/
theorem isRootedForest_iff (F : TangleDiagram S) (z : S) :
    F.IsRootedForest z ↔ IsRootedForest z F := by
  constructor
  · rintro ⟨hF, h1, h2⟩
    refine ⟨hF, fun a => ?_⟩
    obtain ⟨b, hb⟩ : ∃ b, F.graph.Linked a (Sum.inr b) := by
      rcases a with v | b
      · exact F.linked_leg v
      · exact ⟨b, Relation.ReflTransGen.refl⟩
    obtain ⟨r, hr, hrb⟩ : ∃ r ∈ F.legs z, F.graph.Linked (Sum.inr r) (Sum.inr b) := by
      rcases h2 b with hb | ⟨r, hr, hrb⟩
      · exact ⟨b, hb, Relation.ReflTransGen.refl⟩
      · exact ⟨r, hr, (linked_iff _ r b).2 (Or.inr hrb)⟩
    refine ⟨r, ⟨hr, hb.trans hrb.symm⟩, fun l ⟨hl, hal⟩ => ?_⟩
    exact ((linked_iff _ r l).1 ((hrb.trans hb.symm).trans hal)).resolve_right
      fun hs => h1 r hr l hs hl
  · rintro ⟨hF, h⟩
    refine ⟨hF, fun r hr l hl hlz => ?_, fun l => ?_⟩
    · obtain rfl := (h (Sum.inr r)).unique ⟨hr, Relation.ReflTransGen.refl⟩
        ⟨hlz, (linked_iff _ r l).2 (Or.inr hl)⟩
      obtain ⟨y, hy, hyr⟩ := hl
      exact hF (Diagram.HasCycle.of_reflTransGen_of_pair_eq _ hy hyr)
    · obtain ⟨r, ⟨hr, hlr⟩, -⟩ := h (Sum.inr l)
      rcases (linked_iff _ r l).1 hlr.symm with rfl | hs
      · exact Or.inl hr
      · exact Or.inr ⟨r, hr, hs⟩

end Published3.Links.RootedForest
