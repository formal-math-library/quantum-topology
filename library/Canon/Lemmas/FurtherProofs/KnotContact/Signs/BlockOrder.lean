/-
Positions in a list that is followed by blocks.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Sigma.Order
import Mathlib.Data.Sum.Order

/-!
# Positions in a list that is followed by blocks

A list of `a` entries is followed by blocks with `b i` entries.  The places in it, in their order,
are the numbers below `a + ∑ i, b i`.

Role: lemma.
-/

open Finset

namespace KnotContact

variable {m : ℕ}

private theorem finSigmaFinEquiv_lt (b : Fin m → ℕ) {x y : Σₗ i, Fin (b i)} (h : x < y) :
    finSigmaFinEquiv (ofLex x) < finSigmaFinEquiv (ofLex y) := by
  let g : ℕ → ℕ := fun j => if h : j < m then b ⟨j, h⟩ else 0
  have hg : ∀ i : Fin m, ∑ j : Fin i, b (Fin.castLE i.2.le j) = ∑ j ∈ range i, g j := fun i => by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun j _ => by simp [g, j.2.trans i.2, Fin.castLE]
  rw [Fin.lt_def, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply, hg, hg]
  obtain ⟨i, j⟩ := x
  obtain ⟨i', j'⟩ := y
  rcases Sigma.Lex.lt_def.1 h with h | ⟨h, h'⟩
  · have h₁ : ∑ l ∈ range (i + 1), g l ≤ ∑ l ∈ range i', g l :=
      sum_le_sum_of_subset (range_subset_range.2 h)
    rw [sum_range_succ] at h₁
    have h₂ : g i = b i := by simp [g]
    have := j.2
    change ∑ l ∈ range i, g l + j < ∑ l ∈ range i', g l + j'
    omega
  · change i = i' at h
    subst h
    exact Nat.add_lt_add_left h' _

/-- The places in a list with `a` entries that is followed by blocks with `b i` entries. -/
def blockOrder (a : ℕ) (b : Fin m → ℕ) : Fin a ⊕ₗ (Σₗ i, Fin (b i)) ≃o Fin (a + ∑ i, b i) where
  toEquiv := ofLex.trans
    (((Equiv.refl _).sumCongr (ofLex.trans finSigmaFinEquiv)).trans finSumFinEquiv)
  map_rel_iff' := by
    refine StrictMono.le_iff_le (f := fun x => finSumFinEquiv (((Equiv.refl _).sumCongr
      (ofLex.trans finSigmaFinEquiv)) (ofLex x))) fun x y h => ?_
    cases Sum.Lex.lt_def.1 h with
    | inl h' => exact Fin.lt_def.2 h'
    | inr h' => exact Fin.lt_def.2 (Nat.add_lt_add_left (finSigmaFinEquiv_lt b h') a)
    | sep i j => exact Fin.lt_def.2 (i.2.trans_le (Nat.le_add_right _ _))

variable (a : ℕ) (b : Fin m → ℕ)

theorem blockOrder_inl (i : Fin a) : blockOrder a b (toLex (.inl i)) = Fin.castAdd _ i := rfl

theorem blockOrder_inr (x : Σ i, Fin (b i)) :
    blockOrder a b (toLex (.inr (toLex x))) = Fin.natAdd a (finSigmaFinEquiv x) := rfl

/-- The entries of the list. -/
theorem append_blockOrder_inl {α : Type*} (u : Fin a → α) (v : ∀ i, Fin (b i) → α) (i : Fin a) :
    Fin.append u (fun j => let x := finSigmaFinEquiv.symm j; v x.1 x.2)
      (blockOrder a b (toLex (.inl i))) = u i :=
  Fin.append_left _ _ i

/-- The entries of the blocks. -/
theorem append_blockOrder_inr {α : Type*} (u : Fin a → α) (v : ∀ i, Fin (b i) → α) (i : Fin m)
    (k : Fin (b i)) : Fin.append u (fun j => let x := finSigmaFinEquiv.symm j; v x.1 x.2)
      (blockOrder a b (toLex (.inr (toLex ⟨i, k⟩)))) = v i k := by
  rw [blockOrder_inr, Fin.append_right, Equiv.symm_apply_apply]

theorem eq_blockOrder (e : Fin a ⊕ₗ (Σₗ i, Fin (b i)) ≃o Fin (a + ∑ i, b i)) : e = blockOrder a b :=
  Subsingleton.elim _ _

end KnotContact
