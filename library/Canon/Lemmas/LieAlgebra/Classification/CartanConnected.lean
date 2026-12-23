/-
Connectedness of the Cartan matrices of the classical types.
-/
import Mathlib.LinearAlgebra.Matrix.Cartan

/-!
# The classical Cartan matrices are connected

A square matrix `M` indexed by `ι` is connected when every predicate on `ι` that holds somewhere
and passes from `i` to each `j` with `M j i ≠ 0` holds everywhere.  This is the form in which the
connectedness of the matrix of a `LieAlgebra.Basis` enters the simplicity criteria of this folder.

* `CartanMatrix.connected_of_height`: a matrix is connected when every index other than a root `o`
  has a neighbour (in both directions) of smaller height.
* `CartanMatrix.A_connected`, `CartanMatrix.B_connected`, `CartanMatrix.C_connected`: the Cartan
  matrices of types `A`, `B`, `C` are connected.
* `CartanMatrix.D_connected`: the Cartan matrix `D n` is connected for `3 ≤ n`.
-/

namespace CartanMatrix

open Matrix

/-- A matrix is connected when there are a height function on the indices and an index `o` such
that every other index `j` has a neighbour `i` of smaller height, with `M j i` and `M i j` both
nonzero. -/
theorem connected_of_height {ι R : Type*} [Zero R] (M : Matrix ι ι R) (r : ι → ℕ) (o : ι)
    (h : ∀ j, j ≠ o → ∃ i, r i < r j ∧ M j i ≠ 0 ∧ M i j ≠ 0)
    (p : ι → Prop) (i j : ι) (hi : p i) (hstep : ∀ i j, p i → M j i ≠ 0 → p j) : p j := by
  have down : ∀ (m : ℕ) (i : ι), r i ≤ m → p i → p o := by
    intro m
    induction m with
    | zero =>
      intro i hm hpi
      by_cases hio : i = o
      · exact hio ▸ hpi
      · obtain ⟨i', hlt, -, -⟩ := h i hio
        omega
    | succ m ih =>
      intro i hm hpi
      by_cases hio : i = o
      · exact hio ▸ hpi
      · obtain ⟨i', hlt, -, hne⟩ := h i hio
        exact ih i' (by omega) (hstep i i' hpi hne)
  have ho : p o := down (r i) i le_rfl hi
  have up : ∀ (m : ℕ) (j : ι), r j ≤ m → p j := by
    intro m
    induction m with
    | zero =>
      intro j hm
      by_cases hjo : j = o
      · exact hjo ▸ ho
      · obtain ⟨i', hlt, -, -⟩ := h j hjo
        omega
    | succ m ih =>
      intro j hm
      by_cases hjo : j = o
      · exact hjo ▸ ho
      · obtain ⟨i', hlt, hne, -⟩ := h j hjo
        exact hstep i' j (ih i' (by omega)) hne
  exact up (r j) j le_rfl

/-- The Cartan matrix of type `A` is connected. -/
theorem A_connected (n : ℕ) (p : Fin n → Prop) (i j : Fin n) (hi : p i)
    (hstep : ∀ i j, p i → A n j i ≠ 0 → p j) : p j := by
  refine connected_of_height (A n) (fun k => k.val) ⟨0, i.pos⟩ (fun k hk => ?_) p i j hi hstep
  have hk0 : k.val ≠ 0 := fun h0 => hk (Fin.ext h0)
  refine ⟨⟨k.val - 1, by omega⟩, by simp; omega, ?_, ?_⟩ <;>
  · simp only [A, of_apply, Fin.ext_iff]
    split_ifs <;> omega

/-- The Cartan matrix of type `B` is connected. -/
theorem B_connected (n : ℕ) (p : Fin n → Prop) (i j : Fin n) (hi : p i)
    (hstep : ∀ i j, p i → B n j i ≠ 0 → p j) : p j := by
  refine connected_of_height (B n) (fun k => k.val) ⟨0, i.pos⟩ (fun k hk => ?_) p i j hi hstep
  have hk0 : k.val ≠ 0 := fun h0 => hk (Fin.ext h0)
  refine ⟨⟨k.val - 1, by omega⟩, by simp; omega, ?_, ?_⟩ <;>
  · simp only [B, of_apply, Fin.ext_iff]
    split_ifs <;> omega

/-- The Cartan matrix of type `C` is connected. -/
theorem C_connected (n : ℕ) (p : Fin n → Prop) (i j : Fin n) (hi : p i)
    (hstep : ∀ i j, p i → C n j i ≠ 0 → p j) : p j := by
  refine connected_of_height (C n) (fun k => k.val) ⟨0, i.pos⟩ (fun k hk => ?_) p i j hi hstep
  have hk0 : k.val ≠ 0 := fun h0 => hk (Fin.ext h0)
  refine ⟨⟨k.val - 1, by omega⟩, by simp; omega, ?_, ?_⟩ <;>
  · simp only [C, of_apply, Fin.ext_iff]
    split_ifs <;> omega

/-- The Cartan matrix of type `D` is connected from rank three on. -/
theorem D_connected (n : ℕ) (hn : 3 ≤ n) (p : Fin n → Prop) (i j : Fin n) (hi : p i)
    (hstep : ∀ i j, p i → D n j i ≠ 0 → p j) : p j := by
  refine connected_of_height (D n) (fun k => k.val) ⟨0, i.pos⟩ (fun k hk => ?_) p i j hi hstep
  have hk0 : k.val ≠ 0 := fun h0 => hk (Fin.ext h0)
  by_cases hlast : k.val + 1 = n
  · refine ⟨⟨n - 3, by omega⟩, by simp; omega, ?_, ?_⟩ <;>
    · simp only [D, of_apply, Fin.ext_iff]
      split_ifs <;> omega
  · refine ⟨⟨k.val - 1, by omega⟩, by simp; omega, ?_, ?_⟩ <;>
    · simp only [D, of_apply, Fin.ext_iff]
      split_ifs <;> omega

end CartanMatrix
