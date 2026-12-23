import Canon.InfinityCat.IndCompletionPredicate
import Canon.Lemmas.InfinityCat.CompactObjects.Components
import Mathlib.CategoryTheory.Retract

/-!
# Compact objects of an Ind-completion

If a functor exhibits an Ind-completion, every compact object of its target is a retract, in the
homotopy category, of one of its values: a morphism from a compact object to the colimit of a
filtered diagram factors through a member, so by generation the identity of a compact object
factors through a value.

See more: Lurie, *Higher topos theory*, Lemma 5.4.2.4.

## Main results

* `InfinityCat.IsIndCompletion.exists_retract`: compact objects are retracts of values.
-/

universe w u

open CategoryTheory SSet Simplicial
open scoped Cardinal

namespace InfinityCat

variable {C D : SSet.{u}} {f : C ⟶ D}

/-- A compact object of an Ind-completion is a retract of a value of the functor in the homotopy
category. -/
theorem IsIndCompletion.exists_retract (hf : IsIndCompletion.{w} f) {x : D _⦋0⦌}
    (hx : SSet.IsCardinalCompact.{w} ℵ₀ x) :
    ∃ a : C _⦋0⦌, Nonempty (Retract
      (Truncated.HomotopyCategory.mk (V := (truncation 2).obj D) x)
      (Truncated.HomotopyCategory.mk (f.app _ a))) := by
  obtain ⟨_, _, -, -, -, hgen⟩ := hf
  let P : D _⦋0⦌ → Prop := fun y =>
    ∀ γ : Truncated.HomotopyCategory.mk (V := (truncation 2).obj D) x ⟶
        Truncated.HomotopyCategory.mk y,
      ∃ (a : C _⦋0⦌) (α : Truncated.HomotopyCategory.mk (V := (truncation 2).obj D) x ⟶
        Truncated.HomotopyCategory.mk (f.app _ a))
        (β : Truncated.HomotopyCategory.mk (V := (truncation 2).obj D) (f.app _ a) ⟶
          Truncated.HomotopyCategory.mk y), α ≫ β = γ
  have hP : P x := hgen P (fun a γ => ⟨a, γ, 𝟙 _, Category.comp_id γ⟩) (fun K hK p c hfil hc hk γ => by
    obtain ⟨k₀⟩ := IsCardinalFiltered.nonempty_vertex le_rfl hfil
    obtain ⟨k, α, rfl⟩ := hx.exists_coconeLeg_factor hfil hc k₀ γ
    obtain ⟨a, α', β', rfl⟩ := hk k α
    exact ⟨a, α', β' ≫ edgeClass (coconeLeg c k), (Category.assoc _ _ _).symm⟩) x
  obtain ⟨a, α, β, h⟩ := hP (𝟙 _)
  exact ⟨a, ⟨⟨α, β, h⟩⟩⟩

end InfinityCat
