/-
A map given by two parametrisations of pieces of its source.
-/
import Mathlib.Data.Set.Function

/-!
# Maps glued from two pieces

Two parametrised pieces of a set are mapped together if their points meet in the source exactly
when they meet in the target.

## Main results

* `FurtherTheorems.StableTheory.exists_glue`: the map, which is injective on the two pieces.
-/

open Set Function

namespace FurtherTheorems.StableTheory

/-- **A map is glued from two pieces**, given by injective parametrisations of source and target
which have the same coincidences. -/
theorem exists_glue {α β X Y : Type*} [Nonempty Y] {D : Set α} {D' : Set β} {p : α → X} {q : α → Y}
    {p' : β → X} {q' : β → Y} (hp : InjOn p D) (hq : InjOn q D) (hp' : InjOn p' D')
    (hq' : InjOn q' D') (h : ∀ a ∈ D, ∀ b ∈ D', p a = p' b ↔ q a = q' b) :
    ∃ f : X → Y, (∀ a ∈ D, f (p a) = q a) ∧ (∀ b ∈ D', f (p' b) = q' b) ∧
      InjOn f (p '' D ∪ p' '' D') := by
  classical
  have hex : ∀ x, ∃ y, (∀ a ∈ D, p a = x → q a = y) ∧ ∀ b ∈ D', p' b = x → q' b = y := fun x => by
    by_cases hx : ∃ a ∈ D, p a = x
    · obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨q a, fun b hb e => congrArg q (hp hb ha e),
        fun b hb e => ((h a ha b hb).1 e.symm).symm⟩
    · by_cases hx' : ∃ b ∈ D', p' b = x
      · obtain ⟨b, hb, rfl⟩ := hx'
        exact ⟨q' b, fun a ha e => (h a ha b hb).1 e, fun a ha e => congrArg q' (hp' ha hb e)⟩
      · exact ⟨Classical.arbitrary Y, fun a ha e => absurd ⟨a, ha, e⟩ hx,
          fun b hb e => absurd ⟨b, hb, e⟩ hx'⟩
  choose f hf hf' using hex
  have h1 : ∀ a ∈ D, f (p a) = q a := fun a ha => (hf _ a ha rfl).symm
  have h2 : ∀ b ∈ D', f (p' b) = q' b := fun b hb => (hf' _ b hb rfl).symm
  refine ⟨f, h1, h2, ?_⟩
  rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) _ (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) e
  · rw [h1 a ha, h1 b hb] at e
    rw [hq ha hb e]
  · rw [h1 a ha, h2 b hb] at e
    exact (h a ha b hb).2 e
  · rw [h2 a ha, h1 b hb] at e
    exact ((h b hb a ha).2 e.symm).symm
  · rw [h2 a ha, h2 b hb] at e
    rw [hq' ha hb e]

end FurtherTheorems.StableTheory
