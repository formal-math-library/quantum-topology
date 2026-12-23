/-
The differential of the grid complex without variables and that of its associated graded complex.
-/
import Canon.Lemmas.Grid.BlockedBoundary
import Canon.Published2.GridTilde
import Canon.Published3.Grid.TildeDifferential

/-!
# The associated graded complex of the grid complex without variables

`Published3.Grid.gridTilde_differential_single_apply`: the part of `tildeDifferential` that keeps
the Alexander grading is the differential of the tilde grid complex, which leaves out the rectangles
with an `X`.
-/

open Finset

namespace Published3.Grid

variable {n : ℕ}

/-- An empty rectangle without `O` joins states with the same Alexander grading exactly when it
contains no `X`. -/
theorem forall_chain_X_eq_zero_iff (G : Grid.Diagram n) (r : Grid.EmptyRectB n)
    (hO : ∀ i, r.rect.chain (i, G.O i) = 0) :
    (∀ i, r.rect.chain (i, G.X i) = 0) ↔ G.alexander r.tgt = G.alexander r.src := by
  have hA (c : G.Component) : G.alexander r.tgt c = G.alexander r.src c ↔
      ∀ i ∈ G.columns c, r.rect.chain (i, G.X i) = 0 := by
    rw [eq_comm, ← sub_eq_zero, G.alexander_src_sub_tgt r, Int.cast_eq_zero,
      ← sum_eq_zero_iff_of_nonneg fun i _ => r.rect.chain_nonneg _]
    simp only [hO, sub_zero]
  rw [funext_iff]
  simp only [hA]
  exact ⟨fun h c i _ => h i, fun h i => h _ i (G.mem_columns.2 rfl)⟩

/-- The differential of the tilde grid complex over the field with two elements is the part of
`tildeDifferential` that keeps the Alexander grading: it belongs to the associated graded complex.
The sign assignment plays no role. -/
theorem gridTilde_differential_single_apply (G : Grid.Diagram n) (S : Grid.SignAssignment n)
    (x y : Grid.State n) :
    Published2.GridTilde.differential (ZMod 2) G S (Finsupp.single x 1) y =
      if G.alexander y = G.alexander x then tildeDifferential G (Finsupp.single x 1) y else 0 := by
  have hS (r) : (((S.sign r : ℤˣ) : ℤ) : ZMod 2) = 1 := by
    obtain h | h := Int.units_eq_one_or (S.sign r) <;> rw [h] <;> decide
  rw [Published2.GridTilde.differential, tildeDifferential, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single, one_smul, one_smul, Finsupp.finsetSum_apply,
    Finsupp.finsetSum_apply]
  simp only [hS, Finsupp.single_apply]
  rw [← sum_filter, ← sum_filter]
  split_ifs with h
  · refine sum_congr (Finset.ext fun r => ?_) fun _ _ => rfl
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨h₁, -, h₂⟩, h₃⟩
      exact ⟨⟨h₁, h₂⟩, h₃⟩
    · rintro ⟨⟨rfl, h₂⟩, rfl⟩
      exact ⟨⟨rfl, (forall_chain_X_eq_zero_iff G r h₂).2 h, h₂⟩, rfl⟩
  · refine sum_eq_zero fun r hr => absurd ?_ h
    simp only [mem_filter, mem_univ, true_and] at hr
    obtain ⟨⟨rfl, h₁, h₂⟩, rfl⟩ := hr
    exact (forall_chain_X_eq_zero_iff G r h₂).1 h₁

end Published3.Grid
