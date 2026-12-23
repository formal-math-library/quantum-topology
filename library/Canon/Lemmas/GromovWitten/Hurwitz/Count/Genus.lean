/-
The genus of a transitive word of transpositions.
-/
import Canon.Lemmas.GromovWitten.Hurwitz.Count.Reached
import Canon.Lemmas.Perm.CycleCount

/-!
# The genus of a word of transpositions

A word of `r` transpositions of `m` points whose letters generate a transitive group and whose
product has `n` cycles belongs to a cover of the sphere of some genus `h`.  By the formula of
Riemann and Hurwitz `r + 2 = 2 h + m + n`.

## Main results

* `GromovWitten.exists_genus_of_word`: the formula for words with any number of orbits.
-/

open Equiv Finset

namespace GromovWitten

variable {α : Type*}

/-- The points that the letters of a word reach from one another. -/
def wordSetoid (v : List (Perm α)) : Setoid α :=
  MulAction.orbitRel (Subgroup.closure {τ | τ ∈ v}) α

/-- The letters of a word join the points that they exchange. -/
theorem wordSetoid_le {v : List (Perm α)} {s : Setoid α} (hs : ∀ τ ∈ v, ∀ x, s (τ x) x) :
    wordSetoid v ≤ s := by
  rintro _ y ⟨⟨g, hg⟩, rfl⟩
  suffices h : ∀ y, s (g y) y from h y
  induction hg using Subgroup.closure_induction with
  | mem τ hτ => exact hs τ hτ
  | one => exact s.refl
  | mul g h _ _ hg hh => exact fun y => s.trans (hg (h y)) (hh y)
  | inv g _ hg => exact fun y => by simpa using s.symm (hg (g⁻¹ y))

/-- The product of a word joins no more points than its letters. -/
theorem setoid_prod_le_wordSetoid (v : List (Perm α)) :
    Perm.SameCycle.setoid v.prod ≤ wordSetoid v := by
  rintro x y ⟨k, rfl⟩
  exact (wordSetoid v).symm ⟨⟨_, Subgroup.zpow_mem _
    (Subgroup.list_prod_mem _ fun τ hτ => Subgroup.subset_closure hτ) k⟩, rfl⟩

/-- A longer word joins more points. -/
theorem wordSetoid_le_cons (τ : Perm α) (v : List (Perm α)) : wordSetoid v ≤ wordSetoid (τ :: v) :=
  wordSetoid_le fun τ' h _ => ⟨⟨τ', Subgroup.subset_closure (List.mem_cons_of_mem _ h)⟩, rfl⟩

/-- **The formula of Riemann and Hurwitz** for a word of transpositions. -/
theorem exists_genus_of_word [Finite α] [DecidableEq α] (v : List (Perm α))
    (hv : ∀ τ ∈ v, τ.IsSwap) :
    ∃ h : ℕ, v.length + 2 * Nat.card (Quotient (wordSetoid v)) =
      2 * h + Nat.card α + Nat.card (Quotient (Perm.SameCycle.setoid v.prod)) := by
  induction v with
  | nil =>
    have h1 : wordSetoid ([] : List (Perm α)) = ⊥ :=
      le_bot_iff.1 (wordSetoid_le fun τ hτ => absurd hτ List.not_mem_nil)
    have h2 : Perm.SameCycle.setoid (1 : Perm α) = ⊥ :=
      le_bot_iff.1 fun x y h => Perm.sameCycle_one.1 h
    refine ⟨0, ?_⟩
    rw [List.prod_nil, h1, h2, Nat.card_congr (Setoid.quotientBotEquiv (α := α))]
    simp
    omega
  | cons τ v ih =>
    obtain ⟨h, ih⟩ := ih fun τ' h => hv τ' (List.mem_cons_of_mem _ h)
    obtain ⟨x, y, hxy, rfl⟩ := hv τ List.mem_cons_self
    rw [List.prod_cons, List.length_cons]
    have hle := wordSetoid_le_cons (swap x y) v
    have hxy' : wordSetoid (swap x y :: v) x y :=
      ⟨⟨swap x y, Subgroup.subset_closure List.mem_cons_self⟩, swap_apply_right x y⟩
    have hm : ∀ u w, wordSetoid (swap x y :: v) u w → wordSetoid v u w ∨
        (wordSetoid v u x ∧ wordSetoid v w y) ∨ (wordSetoid v u y ∧ wordSetoid v w x) := by
      let m : Setoid α := ⟨_, Setoid.merge_equivalence (wordSetoid v) x y⟩
      refine fun u w h => wordSetoid_le (s := m) (fun τ hτ z => ?_) h
      obtain rfl | hτ := List.mem_cons.1 hτ
      · by_cases hx : z = x
        · subst hx
          rw [swap_apply_left]
          exact .inr (.inr ⟨(wordSetoid v).refl _, (wordSetoid v).refl _⟩)
        by_cases hy : z = y
        · subst hy
          rw [swap_apply_right]
          exact .inr (.inl ⟨(wordSetoid v).refl _, (wordSetoid v).refl _⟩)
        · rw [swap_apply_of_ne_of_ne hx hy]
      · exact .inl ⟨⟨τ, Subgroup.subset_closure hτ⟩, rfl⟩
    by_cases ho : wordSetoid v x y
    · have he : wordSetoid (swap x y :: v) = wordSetoid v := by
        refine le_antisymm (fun u w h => ?_) hle
        obtain h | ⟨h1, h2⟩ | ⟨h1, h2⟩ := hm u w h
        · exact h
        · exact (wordSetoid v).trans h1 ((wordSetoid v).trans ho ((wordSetoid v).symm h2))
        · exact (wordSetoid v).trans h1 ((wordSetoid v).trans ((wordSetoid v).symm ho)
            ((wordSetoid v).symm h2))
      rw [he]
      by_cases hc : v.prod.SameCycle x y
      · have := Perm.card_cycles_swap_mul_of_sameCycle _ hc hxy
        exact ⟨h, by omega⟩
      · have := Perm.card_cycles_swap_mul_of_not_sameCycle _ hc
        exact ⟨h + 1, by omega⟩
    · have h1 := Perm.card_cycles_swap_mul_of_not_sameCycle v.prod
        fun hc => ho (setoid_prod_le_wordSetoid v hc)
      have h2 := Setoid.card_quotient_eq_add_one_of_merge _ _ x y hle hxy' ho hm
      exact ⟨h, by omega⟩

end GromovWitten
