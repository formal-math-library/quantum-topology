/-
The classes of a group modulo a subgroup as the elements of a type.
-/
import Mathlib.GroupTheory.Index

/-!
# Relative indices as cardinalities

## Main result

* `Subgroup.relIndex_eq_natCard`: the classes of a group modulo a subgroup correspond to the
  elements of a type.
-/

variable {G : Type*} [Group G] {A D : Subgroup G}

/-- The classes of the group `A` modulo `D` correspond to the elements of a type `Q`, if each
element of `A` belongs to one of `Q`. -/
theorem Subgroup.relIndex_eq_natCard {Q : Type*} (R : G → Q → Prop) (h₁ : ∀ x ∈ A, ∃ q, R x q)
    (h₂ : ∀ q, ∃ x ∈ A, R x q)
    (h₃ : ∀ x ∈ A, ∀ y ∈ A, ∀ q r, R x q → R y r → (x⁻¹ * y ∈ D ↔ q = r)) :
    D.relIndex A = Nat.card Q := by
  choose f hf using fun x : A => h₁ x x.2
  have h4 (x y : A) : x⁻¹ * y ∈ D.subgroupOf A ↔ f x = f y := h₃ x x.2 y y.2 _ _ (hf x) (hf y)
  refine Nat.card_congr (.ofBijective (Quotient.lift (s := QuotientGroup.leftRel _) f fun x y hxy =>
    (h4 x y).1 (QuotientGroup.leftRel_apply.1 hxy)) ⟨?_, fun q => ?_⟩)
  · rintro ⟨x⟩ ⟨y⟩ hxy
    exact QuotientGroup.eq.2 ((h4 x y).2 hxy)
  · obtain ⟨x, hx, hxq⟩ := h₂ q
    exact ⟨QuotientGroup.mk ⟨x, hx⟩, (h₃ x hx x hx _ _ (hf ⟨x, hx⟩) hxq).1 (by simp)⟩
