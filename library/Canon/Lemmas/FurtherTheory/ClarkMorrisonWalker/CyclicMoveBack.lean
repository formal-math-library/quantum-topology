/-
The maps back from the second side of the cyclic closed third move, as matrices.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveMap

/-!
# The maps back onto the retract of the cyclic closed third move

Cancelling the small circle of the second side against the states before and after it leaves the
image of the retract of the first side, on which the slides can be undone.  This is a computation
with matrices of morphisms of any preadditive category.

## Main results

* `ClarkMorrisonWalker.CyclicClosure.exists_back`.
-/

namespace ClarkMorrisonWalker.CyclicClosure

open CategoryTheory

/-- **The maps back from the second side onto the states of the retract**: `d` has the entries of a
differential, `H` those of a contraction of the states around the small circle, and `ψ` is the
identity less their two composites; `f` has the entries of the move, isomorphisms at the slides. -/
theorem exists_back {C : Type*} [Category C] [Preadditive C] {X Y : Fin 8 → C}
    (d H ψ : ∀ i j, Y i ⟶ Y j) (f : ∀ i j, X i ⟶ Y j)
    (hd : ∀ i j, isEdge i j = false → d i j = 0)
    (hH : ∀ i j, (i, j) ≠ (1, 0) → (i, j) ≠ (2, 1) → H i j = 0)
    (hψ : ∀ i, ψ i i = 𝟙 _ - (∑ t, d i t ≫ H t i + ∑ t, H i t ≫ d t i))
    (hψ' : ∀ i j, i ≠ j → ψ i j = -(∑ t, d i t ≫ H t j + ∑ t, H i t ≫ d t j))
    (hf : ∀ i j, support.contains (i, j) = false → f i j = 0)
    [IsIso (f 3 3)] [IsIso (f 4 4)] [IsIso (f 5 6)] [IsIso (f 6 5)] [IsIso (f 7 7)]
    (hs : d 0 1 ≫ H 1 0 = 𝟙 _) (ht : H 2 1 ≫ d 1 2 = 𝟙 _) (hc : f 3 1 ≫ H 1 0 = 0)
    (hft : f 3 1 ≫ d 1 2 + f 3 3 ≫ d 3 2 = 0) (hdd : d 0 1 ≫ d 1 2 + d 0 3 ≫ d 3 2 = 0)
    (hsplit : ∀ s' : Y 0 ⟶ Y 1, s' ≫ d 1 2 = 0 → s' ≫ H 1 0 = 𝟙 _ →
      H 1 0 ≫ s' + d 1 2 ≫ H 2 1 = 𝟙 _) :
    ∃ B : ∀ j i, Y j ⟶ X i, (∀ j u, ¬ 3 ≤ u.val → B j u = 0) ∧
      (∀ j k, ∑ u, B j u ≫ f u k = ψ j k) ∧ (∀ u, 3 ≤ u.val → ∑ j, f u j ≫ B j u = 𝟙 _) ∧
        ∀ u w, 3 ≤ u.val → w ≠ u → ∑ j, f u j ≫ B j w = 0 := by
  let c := inv (f 3 3) ≫ f 3 1
  have hct : c ≫ d 1 2 = -d 3 2 := by
    rw [Category.assoc, eq_neg_of_add_eq_zero_left hft, Preadditive.comp_neg,
      IsIso.inv_hom_id_assoc]
  have hck : c ≫ H 1 0 = 0 := by rw [Category.assoc, hc, Limits.comp_zero]
  have hsplit := hsplit (d 0 1 - d 0 3 ≫ c)
    (by rw [Preadditive.sub_comp, Category.assoc, hct, Preadditive.comp_neg, sub_neg_eq_add, hdd])
    (by rw [Preadditive.sub_comp, Category.assoc, hck, Limits.comp_zero, sub_zero, hs])
  have h3 : -(d 3 2 ≫ H 2 1) = c := by
    have h := congrArg (c ≫ ·) hsplit
    simp only [Preadditive.comp_add, ← Category.assoc, hck, hct, Limits.zero_comp, zero_add,
      Category.comp_id] at h
    simpa using h
  have h1 : 𝟙 _ - (d 1 2 ≫ H 2 1 + H 1 0 ≫ d 0 1) = -(H 1 0 ≫ d 0 3 ≫ c) := by
    rw [← hsplit]
    simp only [Preadditive.comp_sub]
    abel
  have col0 : ∀ i, ψ i 0 = 0 ∧ ψ i 2 = 0 := fun i => by
    fin_cases i <;> simp [hψ, hψ', hd, hH, Fin.sum_univ_eight, isEdge, hs, ht]
  have col1 : ∀ i, ψ i 1 = ψ i 3 ≫ c := fun i => by
    fin_cases i <;> simp [hψ, hψ', hd, hH, Fin.sum_univ_eight, isEdge, h3, h1]
  let B : ∀ j i, Y j ⟶ X i := fun j i => match i with
    | 3 => ψ j 3 ≫ inv (f 3 3)
    | 4 => ψ j 4 ≫ inv (f 4 4)
    | 5 => ψ j 6 ≫ inv (f 5 6)
    | 6 => ψ j 5 ≫ inv (f 6 5)
    | 7 => ψ j 7 ≫ inv (f 7 7)
    | _ => 0
  have hB : ∀ j u, ¬ 3 ≤ u.val → B j u = 0 := fun j u hu => by
    fin_cases u <;> first | rfl | exact absurd (by decide) hu
  have row : ∀ u k : Fin 8, 3 ≤ u.val → 3 ≤ k.val →
      ∑ j, f u j ≫ ψ j k = f u k := fun u k hu hk => by
    have hfH : ∀ j t, f u j ≫ H j t = 0 := fun j t => by
      by_cases h₁ : (j, t) = (1, 0)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h₁
        by_cases h₃ : u = 3
        · exact h₃ ▸ hc
        · rw [hf u _ (by revert hu h₃ u; decide), Limits.zero_comp]
      by_cases h₂ : (j, t) = (2, 1)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h₂
        rw [hf u _ (by revert hu u; decide), Limits.zero_comp]
      · rw [hH j t h₁ h₂, Limits.comp_zero]
    have hHk : ∀ t, H t k = 0 := fun t =>
      hH t k (by revert hk t k; decide) (by revert hk t k; decide)
    rw [Finset.sum_eq_single k (fun j _ hj => ?_) (by simp)]
    · simp [hψ, hHk, Preadditive.comp_sub, Preadditive.comp_sum, reassoc_of% hfH]
    · simp [hψ' j k hj, hHk, Preadditive.comp_sum, reassoc_of% hfH]
  have tail : ∀ (u k : Fin 8) (Z : C) (g : Y k ⟶ Z), 3 ≤ u.val → 3 ≤ k.val →
      ∑ j, f u j ≫ ψ j k ≫ g = f u k ≫ g := fun u k Z g hu hk => by
    rw [← row u k hu hk, Preadditive.sum_comp]
    simp only [Category.assoc]
  refine ⟨B, hB, fun j k => ?_, fun u hu => ?_, fun u w hu hw => ?_⟩
  · fin_cases k <;> simp [Fin.sum_univ_eight, hf, support, B, col0, col1, c]
  · fin_cases u
    iterate 3 exact absurd hu (by decide)
    exacts [(tail 3 3 _ _ hu (by decide)).trans (IsIso.hom_inv_id (f 3 3)),
      (tail 4 4 _ _ hu (by decide)).trans (IsIso.hom_inv_id (f 4 4)),
      (tail 5 6 _ _ hu (by decide)).trans (IsIso.hom_inv_id (f 5 6)),
      (tail 6 5 _ _ hu (by decide)).trans (IsIso.hom_inv_id (f 6 5)),
      (tail 7 7 _ _ hu (by decide)).trans (IsIso.hom_inv_id (f 7 7))]
  · fin_cases w <;> first
      | exact Finset.sum_eq_zero fun _ _ => Limits.comp_zero
      | exact (tail u _ _ _ hu (by decide)).trans (by
          rw [hf u _ (by revert hu hw u; decide), Limits.zero_comp])

end ClarkMorrisonWalker.CyclicClosure
