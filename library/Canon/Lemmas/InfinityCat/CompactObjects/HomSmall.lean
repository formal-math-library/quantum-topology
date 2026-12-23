import Canon.InfinityCat.FilteredExtension
import Canon.InfinityCat.IndCompletionPredicate
import Canon.Lemmas.InfinityCat.CompactObjects.Components

/-!
# Small sets of maps out of compact objects

In an Ind-completion the maps out of a compact object form small sets as soon as the maps to the
generators do, since a map to a filtered colimit factors through one of its stages.

## Main result

* `InfinityCat.small_hom_of_isIndCompletion`
-/

universe w u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- **Smallness of maps out of a compact object.** -/
theorem small_hom_of_isIndCompletion {C₀ C : SSet.{u}} {i : C₀ ⟶ C}
    (hi : IsIndCompletion.{w} i) {x : C _⦋0⦌}
    (hx : SSet.IsCardinalCompact.{w} Cardinal.aleph0 x)
    (h : ∀ b, Small.{w} (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) x ⟶
      Truncated.HomotopyCategory.mk (i.app _ b))) (y : C _⦋0⦌) :
    Small.{w} (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) x ⟶
      Truncated.HomotopyCategory.mk y) := by
  obtain ⟨_, _, -, -, -, hgen⟩ := hi
  refine hgen (fun y => Small.{w} (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) x ⟶
    Truncated.HomotopyCategory.mk y)) h (fun K hK p c hKf hc hp => ?_) y
  have := hKf.1
  have := hK (op ⦋0⦌)
  obtain ⟨k₀⟩ := SSet.IsCardinalFiltered.nonempty_vertex le_rfl hKf
  have : ∀ k : K _⦋0⦌, Small.{w} (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) x ⟶
      Truncated.HomotopyCategory.mk (p.app _ k)) := hp
  have : Small.{w} (Σ k : K _⦋0⦌, Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) x ⟶
      Truncated.HomotopyCategory.mk (p.app _ k)) := small_sigma _
  refine small_of_surjective (f := fun a : Σ k : K _⦋0⦌,
    Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) x ⟶
      Truncated.HomotopyCategory.mk (p.app _ k) => a.2 ≫ edgeClass (coconeLeg c a.1)) fun f => ?_
  obtain ⟨k, α, hα⟩ := hx.exists_coconeLeg_factor hKf hc k₀ f
  exact ⟨⟨k, α⟩, hα⟩

end InfinityCat
