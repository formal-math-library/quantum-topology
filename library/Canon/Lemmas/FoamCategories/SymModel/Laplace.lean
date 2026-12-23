/-
The Laplace expansion of a determinant along a splitting of the rows into two blocks.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm

/-!
# Laplace expansion along two blocks of rows

For a square matrix with the rows split into `a` first and `c` last ones, the determinant is the
alternating sum, over the sets `T` of `a` columns, of the product of the minor of the first rows
on `T` and that of the last rows on the other columns.

* `FoamCat.SymModel.splitColumns`, `FoamCat.SymModel.splitSign`: the column order that puts `T`
  first and its sign.
* `FoamCat.SymModel.det_eq_sum_split`: the expansion.
-/

namespace FoamCat.SymModel

open Finset Matrix Equiv

variable {a c : ℕ}

/-- The order of `a + c` columns that puts the `a` columns in `T` first, in their order, and then
the others in theirs. -/
noncomputable def splitColumns (T : {T : Finset (Fin (a + c)) // T.card = a}) :
    Fin a ⊕ Fin c ≃ Fin (a + c) :=
  finSumEquivOfFinset T.2
    (by rw [card_compl, Fintype.card_fin, T.2, Nat.add_sub_cancel_left])

/-- The sign of the order that puts `T` first. -/
noncomputable def splitSign (T : {T : Finset (Fin (a + c)) // T.card = a}) : ℤˣ :=
  Equiv.Perm.sign ((splitColumns T).trans finSumFinEquiv.symm)

/-- An increasing family in an interval keeps its distance from the upper end. -/
theorem sub_one_sub_le_of_strictMono {p q : ℕ} (f : Fin p → Fin q) (hf : StrictMono f)
    (k : Fin p) : p - 1 - (k : ℕ) ≤ q - 1 - (f k : ℕ) := by
  have h := card_le_card_of_injOn f (s := Ioi k) (t := Ioi (f k))
    (fun i hi => by simpa using hf (by simpa using hi)) hf.injective.injOn
  rw [Fin.card_Ioi, Fin.card_Ioi] at h
  exact h

/-- A choice of the columns of the first rows and an order within both blocks give an order of
all the columns. -/
noncomputable def splitPerm (p : {T : Finset (Fin (a + c)) // T.card = a} ×
    Perm (Fin a) × Perm (Fin c)) : Fin a ⊕ Fin c ≃ Fin (a + c) :=
  (Equiv.sumCongr p.2.1 p.2.2).trans (splitColumns p.1)

/-- The columns of the first rows are those of the chosen set. -/
theorem splitPerm_inl_mem (p : {T : Finset (Fin (a + c)) // T.card = a} ×
    Perm (Fin a) × Perm (Fin c)) :
    univ.image (fun i => splitPerm p (Sum.inl i)) = p.1.1 := by
  apply eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨i, -, rfl⟩ := mem_image.1 hj
    simp [splitPerm, splitColumns]
  · rw [card_image_of_injective _ fun i i' h => Sum.inl_injective ((splitPerm p).injective h),
      card_univ, Fintype.card_fin, p.1.2]

/-- Every order of the columns comes from exactly one such choice. -/
theorem splitPerm_bijective : Function.Bijective (splitPerm (a := a) (c := c)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun p p' h => ?_, ?_⟩
  · have h₁ : p.1 = p'.1 := Subtype.ext <| by
      rw [← splitPerm_inl_mem p, ← splitPerm_inl_mem p', h]
    obtain ⟨T, σ, τ⟩ := p
    obtain ⟨T', σ', τ'⟩ := p'
    cases h₁
    have h₂ : Equiv.sumCongr σ τ = Equiv.sumCongr σ' τ' := by
      ext1 i
      exact (splitColumns T).injective (Equiv.congr_fun h i)
    refine Prod.ext rfl (Prod.ext (Equiv.ext fun i => ?_) (Equiv.ext fun i => ?_))
    · exact Sum.inl_injective (Equiv.congr_fun h₂ (Sum.inl i))
    · exact Sum.inr_injective (Equiv.congr_fun h₂ (Sum.inr i))
  · rw [Fintype.card_equiv finSumFinEquiv, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_perm, Fintype.card_perm, Fintype.card_finset_len, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← Nat.mul_assoc]
    simpa [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a c)

/-- **The Laplace expansion along two blocks of rows.** -/
theorem det_eq_sum_split {R : Type*} [CommRing R]
    (M : Matrix (Fin a ⊕ Fin c) (Fin (a + c)) R) :
    det (M.submatrix id finSumFinEquiv) =
      ∑ T : {T : Finset (Fin (a + c)) // T.card = a},
        (Perm.sign ((splitColumns T).trans finSumFinEquiv.symm) : R) *
          (det (Matrix.of fun i k => M (Sum.inl i) (splitColumns T (Sum.inl k))) *
            det (Matrix.of fun i k => M (Sum.inr i) (splitColumns T (Sum.inr k)))) := by
  have e : det (M.submatrix id finSumFinEquiv) =
      ∑ σ : Fin a ⊕ Fin c ≃ Fin (a + c),
        (Perm.sign (σ.trans finSumFinEquiv.symm) : R) * ∏ i, M i (σ i) := by
    rw [← det_transpose, det_apply']
    refine Fintype.sum_equiv (Equiv.equivCongr (Equiv.refl _) finSumFinEquiv) _ _ fun σ => ?_
    have hσ : (Equiv.equivCongr (Equiv.refl _) finSumFinEquiv σ).trans finSumFinEquiv.symm
        = σ := by
      ext1 i
      simp
    rw [hσ]
    simp [Equiv.equivCongr]
  rw [e, ← (Equiv.ofBijective _ splitPerm_bijective).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun T _ => ?_
  rw [← det_transpose, det_apply', ← det_transpose (Matrix.of fun i k =>
      M (Sum.inr i) (splitColumns T (Sum.inr k))), det_apply', Finset.sum_mul_sum,
    Finset.mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  have hs : (splitPerm (T, σ, τ)).trans finSumFinEquiv.symm =
      (Equiv.sumCongr σ τ).trans ((splitColumns T).trans finSumFinEquiv.symm) := by
    rw [splitPerm, Equiv.trans_assoc]
  rw [Equiv.ofBijective_apply, hs, Perm.sign_trans, Perm.sign_sumCongr, Fintype.prod_sum_type]
  simp [splitPerm]
  ring

end FoamCat.SymModel
