/-
The ends of an arc are determined by the arc.
-/
import Canon.Lemmas.Jordan.Ladder

/-!
# The ends of an arc

A point of an arc other than its ends cuts it, so two descriptions of one set as an arc have the
same ends.

## Main results

* `Jordan.IsArc.left_eq_or`: an end of one description is an end of the other.
-/

open Set

namespace Jordan

/-- If a set is an arc from `p` to `q` and an arc from `a` to `b`, then `p` is `a` or `b`. -/
theorem IsArc.left_eq_or {X : Type*} [TopologicalSpace X] [T2Space X] {A : Set X} {p q a b : X}
    (h : IsArc A p q) (h' : IsArc A a b) : p = a ∨ p = b := by
  by_contra hne
  rw [not_or] at hne
  obtain ⟨A₁, A₂, h₁, h₂, hun, hint⟩ := h'.exists_split h.left_mem hne.1 hne.2
  obtain ⟨γ, hγ, hinj, rfl, rfl, -⟩ := h
  have hpre : IsPreconnected (γ '' Ioc 0 1) :=
    isPreconnected_Ioc.image γ (hγ.mono Ioc_subset_Icc_self)
  have hmem : ∀ x ∈ γ '' Icc 0 1, x ≠ γ 0 → x ∈ γ '' Ioc 0 1 := by
    rintro _ ⟨t, ht, rfl⟩ hx
    exact ⟨t, ⟨lt_of_le_of_ne ht.1 fun e => hx (by rw [← e]), ht.2⟩, rfl⟩
  obtain ⟨y, hy, hy'⟩ := isPreconnected_closed_iff.1 hpre A₁ A₂ h₁.isClosed h₂.isClosed
    (hun ▸ image_mono Ioc_subset_Icc_self)
    ⟨a, hmem a h'.left_mem (Ne.symm hne.1), h₁.left_mem⟩
    ⟨b, hmem b h'.right_mem (Ne.symm hne.2), h₂.right_mem⟩
  rw [hint, mem_singleton_iff] at hy'
  obtain ⟨t, ht, rfl⟩ := hy
  exact ht.1.ne' (hinj (Ioc_subset_Icc_self ht) (left_mem_Icc.2 zero_le_one) hy')

/-- The right end of one description is an end of the other. -/
theorem IsArc.right_eq_or {X : Type*} [TopologicalSpace X] [T2Space X] {A : Set X} {p q a b : X}
    (h : IsArc A p q) (h' : IsArc A a b) : q = a ∨ q = b :=
  h.symm.left_eq_or h'

end Jordan
