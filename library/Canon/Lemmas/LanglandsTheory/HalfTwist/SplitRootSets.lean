import Canon.LanglandsStatement.SatakeFunctor.RootSet
import Mathlib.Data.Finite.Set

/-!
# Several sets of steps are split

An operation with more than one set of steps has two steps of which one comes first and that
form a set of steps, split into the two.

## Main results

* `LanglandsTheory.exists_isSplit_of_ne`: two different sets of steps give a split.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.FactorisationOperation

namespace LanglandsTheory

variable {ρ : FactorisationOperation.{w}}

/-- A step is not linked to itself. -/
theorem transGen_precedes_irrefl (a : Fin ρ.src.index.card) :
    ¬ Relation.TransGen (Precedes ρ) a a :=
  fun h => ρ.hom.acyclic a (Relation.TransGen.mono (fun _ _ ⟨j, hj⟩ => ⟨ρ.root, j, hj⟩) _ _ h)

/-- A non-empty set of steps has a first one. -/
theorem exists_minimal_step {S : Set (Fin ρ.src.index.card)} (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ x ∈ S, ¬ Relation.TransGen (Precedes ρ) x m := by
  have hwf : WellFounded (Relation.TransGen (Precedes ρ)) :=
    have : IsTrans _ (Relation.TransGen (Precedes ρ)) := inferInstance
    have : Std.Irrefl (Relation.TransGen (Precedes ρ)) := ⟨transGen_precedes_irrefl⟩
    Finite.wellFounded_of_trans_of_irrefl _
  exact hwf.has_min S hS

/-- Two different sets of steps give a split one. -/
theorem exists_isSplit_of_ne {D D' : RootSet ρ} (h : D ≠ D') :
    ∃ D₁ D₂ D₃ : RootSet ρ, RootSet.IsSplit D₁ D₂ D₃ := by
  obtain ⟨d, hd⟩ := D.nonempty
  obtain ⟨m, hm, hmin⟩ := exists_minimal_step ⟨d, D.subset_heckeInputs hd⟩
  have hrest : (heckeInputs ρ \ {m}).Nonempty := by
    by_contra he
    have hall : ∀ a ∈ heckeInputs ρ, a = m := fun a ha => by
      by_contra hne
      exact he ⟨a, ha, hne⟩
    have key : ∀ E : RootSet ρ, E.carrier = {m} := fun E =>
      Set.eq_singleton_iff_nonempty_unique_mem.2
        ⟨E.nonempty, fun a ha => hall a (E.subset_heckeInputs ha)⟩
    exact h (RootSet.ext ((key D).trans (key D').symm))
  obtain ⟨b, ⟨hb, hbm⟩, hbmin⟩ := exists_minimal_step hrest
  have hmem : ∀ {x c}, Relation.TransGen (Precedes ρ) x c → c ∈ heckeInputs ρ := fun hxc => by
    obtain ⟨y, -, hy⟩ := Relation.TransGen.tail'_iff.1 hxc
    exact (mem_heckeInputs_of_precedes hy).2
  have hbetween : ∀ {x y c}, x ∈ ({m, b} : Set _) → y ∈ ({m, b} : Set _) →
      Relation.TransGen (Precedes ρ) x c → Relation.TransGen (Precedes ρ) c y →
        c ∈ ({m, b} : Set _) := fun {x y c} _ hy hxc hcy => by
    rcases hy with rfl | rfl
    · exact absurd hcy (hmin c (hmem hxc))
    · exact Or.inl (by_contra fun hc => hbmin c ⟨hmem hxc, hc⟩ hcy)
  have hsingle : ∀ {a}, ∀ {x y c}, x ∈ ({a} : Set (Fin ρ.src.index.card)) → y ∈ ({a} : Set _) →
      Relation.TransGen (Precedes ρ) x c → Relation.TransGen (Precedes ρ) c y →
        c ∈ ({a} : Set _) := fun {a x y c} hx hy hxc hcy => by
    obtain rfl : x = a := hx
    obtain rfl : y = x := hy
    exact absurd (hxc.trans hcy) (transGen_precedes_irrefl _)
  refine ⟨⟨{m}, Set.singleton_subset_iff.2 hm, Set.singleton_nonempty m, hsingle⟩,
    ⟨{b}, Set.singleton_subset_iff.2 hb, Set.singleton_nonempty b, hsingle⟩,
    ⟨{m, b}, Set.insert_subset hm (Set.singleton_subset_iff.2 hb), Set.insert_nonempty _ _,
      hbetween⟩, ⟨Set.singleton_union, ?_, ?_⟩⟩
  · exact Set.disjoint_singleton.2 fun e => hbm (e ▸ rfl)
  · rintro x y (rfl : x = m) (rfl : y = b) hp
    exact hmin y hb (.single hp)

end LanglandsTheory
