import Canon.InfinityCat.TStructure
import Canon.Lemmas.InfinityCat.CompactObjects.Components

/-!
# Objects with few maps from compact objects are closed under filtered colimits

If every object of `S` is compact, the objects receiving at most one morphism of the homotopy
category from each object of `S` are closed under small filtered colimits: two morphisms to the
colimit factor through a common stage, and there they agree. When `S` is the suspensions of
compact generators of the connective part of a t-structure, these are its coconnective objects.

## Main results

* `InfinityCat.isClosedUnderFilteredColimits_of_compact`
-/

universe w u

open CategoryTheory Simplicial SSet Opposite

namespace InfinityCat

/-- The objects with at most one homotopy class of maps from each of a class of compact objects
are closed under filtered colimits. -/
theorem isClosedUnderFilteredColimits_of_compact {C : SSet.{u}} [Quasicategory C]
    (S : Set (C _⦋0⦌)) (hS : ∀ x ∈ S, IsCardinalCompact.{w} Cardinal.aleph0 x) :
    IsClosedUnderFilteredColimits.{w} C {y | ∀ x ∈ S, Subsingleton (hoObj x ⟶ hoObj y)} := by
  intro K _ p c hK hc hp x hx
  refine ⟨fun f g => ?_⟩
  obtain ⟨k₀⟩ := SSet.IsCardinalFiltered.nonempty_vertex le_rfl hK
  obtain ⟨k, α, hα⟩ := (hS x hx).exists_coconeLeg_factor hK hc k₀ f
  obtain ⟨k', β, hβ⟩ := (hS x hx).exists_coconeLeg_factor hK hc k₀ g
  obtain ⟨d, ⟨e⟩, ⟨e'⟩⟩ := SSet.IsCardinalFiltered.exists_join le_rfl hK k k'
  have h : α ≫ edgeClass (e.map p) = β ≫ edgeClass (e'.map p) := (hp d x hx).elim _ _
  rw [← hα, ← hβ, ← edgeClass_comp_coconeLeg c e, ← edgeClass_comp_coconeLeg c e',
    ← Category.assoc, ← Category.assoc, h]

end InfinityCat
