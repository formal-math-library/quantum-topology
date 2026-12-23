/-
Bi-orderable semidirect products.
-/
import Canon.OrderedGroup.Orderable
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Order.RelClasses

/-!
# Bi-orderable semidirect products

A semidirect product `N ⋊ B` of bi-ordered groups is bi-orderable when `B` preserves the order of
`N`: compare the factors in `B` first. Bi-orderability passes to subgroups, and a bi-orderable
group is an ordered group in Mathlib's sense.
-/

namespace Group.BiOrder

/-- A bi-orderable group has a linear order for which both multiplications are monotone. -/
theorem exists_linearOrder {G : Type*} [Group G] (h : Group.BiOrderable G) :
    ∃ o : LinearOrder G, (letI := o; MulLeftMono G) ∧ (letI := o; MulRightMono G) := by
  obtain ⟨lt, hsto, hl, hr⟩ := h
  classical
  let o : LinearOrder G := linearOrderOfSTO lt
  refine ⟨o, ⟨fun a b c hbc => ?_⟩, ⟨fun a b c hbc => ?_⟩⟩
  · rcases hbc with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (hl a b c h)
  · rcases hbc with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (hr a b c h)

/-- A group that embeds into a bi-orderable group is bi-orderable. -/
theorem biOrderable_of_injective {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Injective f) (h : Group.BiOrderable H) : Group.BiOrderable G := by
  obtain ⟨lt, hsto, hl, hr⟩ := h
  refine ⟨fun a b => lt (f a) (f b), (RelEmbedding.preimage ⟨f, hf⟩ lt).isStrictTotalOrder,
    fun a b c hbc => ?_, fun a b c hbc => ?_⟩
  · simpa using hl (f a) _ _ hbc
  · simpa using hr (f a) _ _ hbc

/-- A semidirect product of bi-ordered groups is bi-orderable when the action preserves the
order. -/
theorem biOrderable_semidirectProduct {N B : Type*} [Group N] [Group B] {φ : B →* MulAut N}
    (ltN : N → N → Prop) (hN : IsStrictTotalOrder N ltN)
    (hlN : ∀ f g h : N, ltN g h → ltN (f * g) (f * h))
    (hrN : ∀ f g h : N, ltN g h → ltN (g * f) (h * f))
    (hφ : ∀ b g h, ltN g h → ltN (φ b g) (φ b h))
    (hB : Group.BiOrderable B) : Group.BiOrderable (N ⋊[φ] B) := by
  obtain ⟨ltB, hBsto, hlB, hrB⟩ := hB
  refine ⟨fun a b => ltB a.right b.right ∨ a.right = b.right ∧ ltN a.left b.left,
    { trichotomous := fun a b h1 h2 => ?_
      irrefl := fun a h => ?_
      trans := fun a b c h1 h2 => ?_ },
    fun f g h hgh => ?_, fun f g h hgh => ?_⟩
  · have hr : a.right = b.right := Std.Trichotomous.trichotomous (r := ltB) _ _
      (fun h => h1 (Or.inl h)) (fun h => h2 (Or.inl h))
    exact SemidirectProduct.ext (Std.Trichotomous.trichotomous (r := ltN) _ _
      (fun h => h1 (Or.inr ⟨hr, h⟩)) (fun h => h2 (Or.inr ⟨hr.symm, h⟩))) hr
  · rcases h with h | ⟨-, h⟩
    · exact Std.Irrefl.irrefl (r := ltB) _ h
    · exact Std.Irrefl.irrefl (r := ltN) _ h
  · rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
    · exact Or.inl (IsTrans.trans _ _ _ h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, IsTrans.trans _ _ _ h1 h2⟩
  · rcases hgh with hgh | ⟨e, hgh⟩
    · exact Or.inl (hlB _ _ _ hgh)
    · exact Or.inr ⟨by simp [e], hlN _ _ _ (hφ _ _ _ hgh)⟩
  · rcases hgh with hgh | ⟨e, hgh⟩
    · exact Or.inl (hrB _ _ _ hgh)
    · exact Or.inr ⟨by simp [e], by simpa [e] using hrN _ _ _ hgh⟩

end Group.BiOrder
