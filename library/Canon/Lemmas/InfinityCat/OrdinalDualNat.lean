import Canon.Lemmas.InfinityCat.Colimit
import Mathlib.Data.Sum.Order
import Mathlib.SetTheory.Ordinal.Family

/-!
# The small ordinals followed by the natural numbers in reverse order

In the linear order `Ordinal.{u} ⊕ₗ ℕᵒᵈ` every small family has a least upper bound, and the
chain of all small ordinals has upper bounds and no least one.  So the nerve of this order has
the colimits of the shapes with a small set of vertices and lacks a colimit of the shape of the
nerve of the small ordinals, which is sifted.

## Main results

* `InfinityCat.exists_isLUB_range_ordinal`: small families have least upper bounds.
* `InfinityCat.not_hasColimitsOfShape_nerve_ordinal`: the chain of all small ordinals has no
  colimit.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- A small family in the small ordinals followed by the natural numbers in reverse
order has a least upper bound. -/
theorem exists_isLUB_range_ordinal {ι : Type*} [Small.{u} ι]
    (f : ι → Ordinal.{u} ⊕ₗ ℕᵒᵈ) : ∃ x, IsLUB (Set.range f) x := by
  classical
  by_cases hn : ∃ n : ℕ, toLex (Sum.inr (OrderDual.toDual n)) ∈ Set.range f
  · refine ⟨_, IsGreatest.isLUB ⟨Nat.find_spec hn, ?_⟩⟩
    rintro _ ⟨i, rfl⟩
    rcases hi : ofLex (f i) with o | n
    · rw [← toLex_ofLex (f i), hi]
      exact Sum.Lex.inl_le_inr _ _
    · rw [← toLex_ofLex (f i), hi]
      exact Sum.Lex.inr_le_inr_iff.2 (Nat.find_min' hn ⟨i, by rw [← toLex_ofLex (f i), hi]; rfl⟩)
  · have hex : ∀ i, ∃ o, f i = toLex (Sum.inl o) := fun i => by
      rcases hi : ofLex (f i) with o | n
      · exact ⟨o, by rw [← toLex_ofLex (f i), hi]⟩
      · exact absurd ⟨OrderDual.ofDual n, i, by rw [← toLex_ofLex (f i), hi]; rfl⟩ hn
    choose g hg using hex
    have hlub := isLUB_csSup' (Ordinal.bddAbove_of_small (s := Set.range g))
    refine ⟨toLex (Sum.inl (sSup (Set.range g))), ?_, fun y hy => ?_⟩
    · rintro _ ⟨i, rfl⟩
      rw [hg]
      exact Sum.Lex.inl_le_inl_iff.2 (hlub.1 ⟨i, rfl⟩)
    · obtain ⟨o | n, rfl⟩ := toLex.surjective y
      · refine Sum.Lex.inl_le_inl_iff.2 (hlub.2 ?_)
        rintro _ ⟨i, rfl⟩
        exact Sum.Lex.inl_le_inl_iff.1 (hg i ▸ hy ⟨i, rfl⟩)
      · exact Sum.Lex.inl_le_inr _ _

/-- The nerve of the small ordinals followed by the natural numbers in reverse order has no
colimit of the chain of all small ordinals: each upper bound of the chain has a smaller one. -/
theorem not_hasColimitsOfShape_nerve_ordinal :
    ¬ HasColimitsOfShape (nerve Ordinal.{u}) (nerve (Ordinal.{u} ⊕ₗ ℕᵒᵈ)) := by
  intro hc
  have hmono : Monotone fun o : Ordinal.{u} => (toLex (Sum.inl o) : Ordinal.{u} ⊕ₗ ℕᵒᵈ) :=
    fun _ _ hle => Sum.Lex.inl_le_inl_iff.2 hle
  obtain ⟨y, hy⟩ := (InfinityCat.hasColimitsOfShape_nerve_iff _).1 hc (nerveMap hmono.functor)
  have hb : ∀ o : Ordinal.{u}, toLex (Sum.inl o) ≤ y := fun o => hy.1 ⟨nerveEquiv.symm o, rfl⟩
  obtain ⟨⟨o⟩ | ⟨n⟩, rfl⟩ := toLex.surjective y
  · exact (Order.lt_succ _).not_ge (Sum.Lex.inl_le_inl_iff.1 (hb (Order.succ _)))
  · have hub : toLex (Sum.inr (OrderDual.toDual (OrderDual.ofDual n + 1))) ∈ upperBounds
        (Set.range fun k => nerveEquiv ((nerveMap hmono.functor).app (op ⦋0⦌) k)) := by
      rintro _ ⟨k, rfl⟩
      exact Sum.Lex.inl_le_inr _ _
    exact Nat.not_succ_le_self (OrderDual.ofDual n)
      (OrderDual.ofDual_le_ofDual.2 (Sum.Lex.inr_le_inr_iff.1 (hy.2 hub)))

end InfinityCat
