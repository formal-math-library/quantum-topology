/-
Regular monoids of maps.
-/
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Submonoid.Defs

/-!
# Regular monoids of maps

* `FurtherProofs.MultifusionClassification.IsRegular S`: monoids `S` of maps of a set, of which
  exactly one takes a given element to another given element.
-/

namespace FurtherProofs.MultifusionClassification

/-- A monoid of maps of a set is *regular* if exactly one of its maps takes a given element to
another given element. -/
def IsRegular {ι : Type} (S : Submonoid (Function.End ι)) : Prop := ∀ i j, ∃! σ : S, σ.1 i = j

namespace IsRegular

variable {ι : Type} {S : Submonoid (Function.End ι)} (hS : IsRegular S)

include hS

/-- Maps that agree on one element are equal. -/
theorem eq_of_apply_eq {σ τ : S} {i : ι} (h : σ.1 i = τ.1 i) : σ = τ := (hS i (τ.1 i)).unique h rfl

/-- The maps have inverses. -/
theorem exists_mul_eq_one (σ : S) : ∃ τ : S, τ * σ = 1 ∧ σ * τ = 1 := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
  · exact ⟨1, Subtype.ext (funext isEmptyElim), Subtype.ext (funext isEmptyElim)⟩
  · obtain ⟨τ, h, -⟩ := hS (σ.1 i) i
    exact ⟨τ, hS.eq_of_apply_eq (i := i) h, hS.eq_of_apply_eq (i := σ.1 i) (congrArg σ.1 h)⟩

/-- The maps are bijective. -/
theorem bijective (σ : S) : Function.Bijective σ.1 := by
  obtain ⟨τ, h, h'⟩ := hS.exists_mul_eq_one σ
  exact ⟨Function.LeftInverse.injective fun i => congrFun (congrArg Subtype.val h) i,
    Function.RightInverse.surjective fun i => congrFun (congrArg Subtype.val h') i⟩

end IsRegular

end FurtherProofs.MultifusionClassification
