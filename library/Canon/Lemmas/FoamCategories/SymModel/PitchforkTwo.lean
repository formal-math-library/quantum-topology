/-
The second pair of pitchfork relations holds in the colouring model.
-/
import Canon.Lemmas.FoamCategories.SymModel.InterchangeValue
import Canon.Lemmas.FoamCategories.SymModel.Square

/-!
# A merge slides through two splits

Towards the merge first the colouring passes with the product of the differences of the merged
facet and the facets that leave on the left; back it passes when these lie in the incoming left
one.

* `FoamCat.SymModel.stateOp_forkSplit`, `FoamCat.SymModel.stateOp_forkSplitInv`: the relations.
-/

namespace FoamCat.SymModel

open PresentedBicategory Finsupp

variable {n : ℕ} {K : Type*} [Field K] {x : Fin n → K} {L R : List ℕ}
  {CL CR : List (Finset (Fin n))} (hL : CL.map Finset.card = L)
  {a b d e : ℕ} {A B D E S T : Finset (Fin n)}
include hL

/-- **From the splits first to the merge first.** -/
theorem stateOp_forkSplit (hx : Function.Injective x) (hA : A.card = a) (hB : B.card = b)
    (hE : E.card = e) (hD : D.card = d) (hAB : Disjoint A B) (hABE : Disjoint (A ∪ B) E)
    (hED : Disjoint E D) :
    stateOp (foamLoc x)
        (placed K (mergeWord (L ++ [a, b]) e d) L (.assoc a b e) (d :: R) [] *
              whisk K [] (splitWord L a (b + e)) (squareToI K (L ++ [a]) d b e R) *
              whisk K (splitWord (L ++ [a]) b (e + d)) [] (squareToI K L d a (b + e) R) -
            placed K [] L (.interchangeInv (.split a b) [] (.merge e d)) R
              (splitWord L (a + b) e) *
              whisk K (splitWord L a b) [] (squareToI K L d (a + b) e R) *
              placed K [] L (.assoc a b (e + d)) R (mergeWord L (a + b + e) d))
        (single (pathOf [CL ++ [A, B, E ∪ D] ++ CR, CL ++ [A, B, E, D] ++ CR,
          CL ++ [A ∪ B, E, D] ++ CR, CL ++ [A ∪ B ∪ E, D] ++ CR]) 1) = 0 := by
  have hAE : Disjoint A E := hABE.mono_left Finset.subset_union_left
  have hBE : Disjoint B E := hABE.mono_left Finset.subset_union_right
  have hA_BE : Disjoint A (B ∪ E) := Finset.disjoint_union_right.2 ⟨hAB, hAE⟩
  have hABc : (A ∪ B).card = a + b := by rw [Finset.card_union_of_disjoint hAB, hA, hB]
  have hBEc : (B ∪ E).card = b + e := by rw [Finset.card_union_of_disjoint hBE, hB, hE]
  have hEDc : (E ∪ D).card = e + d := by rw [Finset.card_union_of_disjoint hED, hE, hD]
  have hLA : (CL ++ [A]).map Finset.card = L ++ [a] := by simp [hL, hA]
  simp only [map_sub, LinearMap.sub_apply, placed, stateOp_mul, LinearMap.comp_apply]
  -- the left side
  have hu₁ : Fits (mergeWord (L ++ [a, b]) e d)
      ([CL ++ [A, B, E ∪ D] ++ CR] ++ [CL ++ [A, B, E, D] ++ CR]) := by
    have h := fits_mergeWord (L := L ++ [a, b]) (CL := CL ++ [A, B]) (CR := CR) E D hE hD
    simpa [List.append_assoc] using h
  have h₁ := stateOp_assoc x (L := L) (R := d :: R) (CR := D :: CR) hL hAB hABE
  rw [hA, hB, hE] at h₁
  have e₁ := stateOp_whisk_single x (v := []) (V := []) hu₁ (fits_nil _)
    (T := [CL ++ [A, B, E, D] ++ CR, CL ++ [A ∪ B, E, D] ++ CR, CL ++ [A ∪ B ∪ E, D] ++ CR]) rfl rfl
    (T' := [CL ++ [A, B, E, D] ++ CR, CL ++ [A, B ∪ E, D] ++ CR, CL ++ [A ∪ B ∪ E, D] ++ CR])
    rfl rfl (m := pieceCell K L (.assoc a b e) (d :: R)) (by simpa [List.append_assoc] using h₁)
  simp only [List.cons_append, List.nil_append] at e₁
  rw [e₁]
  have hv₂ : Fits (splitWord L a (b + e))
      ((CL ++ [A, B ∪ E, D] ++ CR) :: [CL ++ [A ∪ B ∪ E, D] ++ CR]) := by
    have h := fits_splitWord (L := L) (CL := CL) (CR := D :: CR) A (B ∪ E) hA hBEc
    rw [← Finset.union_assoc] at h
    simpa [List.append_assoc] using h
  have h₂ := stateOp_squareToI (x := x) (R := R) (CR := CR) hLA hx hBE hED hB hE hD
  have e₂ := stateOp_whisk_smul x (u := []) (U := []) (fits_nil _) hv₂
    (T := [CL ++ [A, B, E ∪ D] ++ CR, CL ++ [A, B, E, D] ++ CR, CL ++ [A, B ∪ E, D] ++ CR]) rfl rfl
    (T' := [CL ++ [A, B, E ∪ D] ++ CR, CL ++ [A, B ∪ E ∪ D] ++ CR, CL ++ [A, B ∪ E, D] ++ CR])
    rfl rfl (m := squareToI K (L ++ [a]) d b e R) (by simpa [List.append_assoc] using h₂)
  simp only [List.cons_append, List.nil_append] at e₂
  rw [e₂]
  simp only [map_smul]
  -- the right side
  have hv₄ : Fits (splitWord L (a + b) e)
      ((CL ++ [A ∪ B, E, D] ++ CR) :: [CL ++ [A ∪ B ∪ E, D] ++ CR]) := by
    have h := fits_splitWord (L := L) (CL := CL) (CR := D :: CR) (A ∪ B) E hABc hE
    simpa [List.append_assoc] using h
  have h₄ := stateOp_interchangeInv_splitMerge x (R := R) (CR := CR) hL hAB hED
  rw [hA, hB, hE, hD] at h₄
  have e₄ := stateOp_whisk_single x (u := []) (U := []) (fits_nil _) hv₄
    (T := [CL ++ [A, B, E ∪ D] ++ CR, CL ++ [A, B, E, D] ++ CR, CL ++ [A ∪ B, E, D] ++ CR]) rfl rfl
    (T' := [CL ++ [A, B, E ∪ D] ++ CR, CL ++ [A ∪ B, E ∪ D] ++ CR, CL ++ [A ∪ B, E, D] ++ CR])
    rfl rfl h₄
  simp only [List.cons_append, List.nil_append] at e₄
  rw [e₄]
  have hu₅ : Fits (splitWord L a b)
      ([CL ++ [A, B, E ∪ D] ++ CR] ++ [CL ++ [A ∪ B, E ∪ D] ++ CR]) := by
    have h := fits_splitWord (L := L) (CL := CL) (CR := (E ∪ D) :: CR) A B hA hB
    simpa [List.append_assoc] using h
  have h₅ := stateOp_squareToI (x := x) (R := R) (CR := CR) hL hx hABE hED hABc hE hD
  have e₅ := stateOp_whisk_smul x (v := []) (V := []) hu₅ (fits_nil _)
    (T := [CL ++ [A ∪ B, E ∪ D] ++ CR, CL ++ [A ∪ B, E, D] ++ CR, CL ++ [A ∪ B ∪ E, D] ++ CR])
    rfl rfl
    (T' := [CL ++ [A ∪ B, E ∪ D] ++ CR, CL ++ [A ∪ B ∪ E ∪ D] ++ CR,
      CL ++ [A ∪ B ∪ E, D] ++ CR]) rfl rfl h₅
  simp only [List.cons_append, List.nil_append] at e₅
  rw [e₅]
  simp only [map_smul, discriminant_union_right x hAB]
  by_cases hDB : Disjoint D B
  swap
  · simp [discriminant_eq_zero x hDB]
  have hBE_D : Disjoint (B ∪ E) D := Finset.disjoint_union_left.2 ⟨hDB.symm, hED⟩
  have hu₃ : Fits (splitWord (L ++ [a]) b (e + d))
      ([CL ++ [A, B, E ∪ D] ++ CR] ++ [CL ++ [A, B ∪ E ∪ D] ++ CR]) := by
    have h := fits_splitWord (L := L ++ [a]) (CL := CL ++ [A]) (CR := CR) B (E ∪ D) hB hEDc
    rw [← Finset.union_assoc] at h
    simpa [List.append_assoc] using h
  have h₃ := stateOp_squareToI (x := x) (R := R) (CR := CR) hL hx hA_BE hBE_D hA hBEc hD
  have e₃ := stateOp_whisk_smul x (v := []) (V := []) hu₃ (fits_nil _)
    (T := [CL ++ [A, B ∪ E ∪ D] ++ CR, CL ++ [A, B ∪ E, D] ++ CR, CL ++ [A ∪ B ∪ E, D] ++ CR])
    rfl rfl
    (T' := [CL ++ [A, B ∪ E ∪ D] ++ CR, CL ++ [A ∪ (B ∪ E) ∪ D] ++ CR,
      CL ++ [A ∪ B ∪ E, D] ++ CR]) rfl rfl
    (m := squareToI K L d a (b + e) R) (by simpa [Finset.union_assoc] using h₃)
  simp only [List.cons_append, List.nil_append] at e₃
  rw [e₃, smul_smul, sub_eq_zero]
  by_cases hDA : Disjoint D A
  swap
  · simp [discriminant_eq_zero x hDA]
  have hAB_ED : Disjoint (A ∪ B) (E ∪ D) :=
    Finset.disjoint_union_right.2 ⟨hABE, Finset.disjoint_union_left.2 ⟨hDA.symm, hDB.symm⟩⟩
  have hv₆ : Fits (mergeWord L (a + b + e) d)
      ((CL ++ [A ∪ B ∪ E ∪ D] ++ CR) :: [CL ++ [A ∪ B ∪ E, D] ++ CR]) :=
    fits_mergeWord (A ∪ B ∪ E) D (by rw [Finset.card_union_of_disjoint hABE, hABc, hE]) hD
  have h₆ := stateOp_assoc x (L := L) (R := R) (CR := CR) hL hAB hAB_ED
  rw [hA, hB, hEDc] at h₆
  have e₆ := stateOp_whisk_single x (u := []) (U := []) (fits_nil _) hv₆
    (T := [CL ++ [A, B, E ∪ D] ++ CR, CL ++ [A ∪ B, E ∪ D] ++ CR,
      CL ++ [A ∪ B ∪ (E ∪ D)] ++ CR]) rfl (by simp [Finset.union_assoc])
    (T' := [CL ++ [A, B, E ∪ D] ++ CR, CL ++ [A, B ∪ (E ∪ D)] ++ CR,
      CL ++ [A ∪ B ∪ (E ∪ D)] ++ CR]) rfl (by simp [Finset.union_assoc]) h₆
  simp only [List.cons_append, List.nil_append, Finset.union_assoc] at e₆ ⊢
  rw [e₆, mul_comm (discriminant x D B)]

/-- **From the merge first to the splits first.** -/
theorem stateOp_forkSplitInv (hS : S.card = a + b + e) (hD : D.card = d) (hA : A.card = a)
    (hB : B.card = b) (hSD : Disjoint S D) (hABT : Disjoint A (B ∪ T)) (hBT : Disjoint B T)
    (hu : A ∪ (B ∪ T) = S ∪ D) :
    stateOp (foamLoc x)
        (whisk K (splitWord (L ++ [a]) b (e + d)) [] (squareToN K L d a (b + e) R) *
              whisk K [] (splitWord L a (b + e)) (squareToN K (L ++ [a]) d b e R) *
              placed K (mergeWord (L ++ [a, b]) e d) L (.coassoc a b e) (d :: R) [] -
            placed K [] L (.coassoc a b (e + d)) R (mergeWord L (a + b + e) d) *
              whisk K (splitWord L a b) [] (squareToN K L d (a + b) e R) *
              placed K [] L (.interchange (.split a b) [] (.merge e d)) R
                (splitWord L (a + b) e))
        (single (pathOf [CL ++ [A, B, T] ++ CR, CL ++ [A, B ∪ T] ++ CR, CL ++ [S ∪ D] ++ CR,
          CL ++ [S, D] ++ CR]) 1) = 0 := by
  have hAB : Disjoint A B := hABT.mono_right Finset.subset_union_left
  have hAT : Disjoint A T := hABT.mono_right Finset.subset_union_right
  have hAB_T : Disjoint (A ∪ B) T := Finset.disjoint_union_left.2 ⟨hAT, hBT⟩
  have hABc : (A ∪ B).card = a + b := by rw [Finset.card_union_of_disjoint hAB, hA, hB]
  have hTc : T.card = e + d := by
    have h := congrArg Finset.card hu
    rw [Finset.card_union_of_disjoint hABT, Finset.card_union_of_disjoint hBT,
      Finset.card_union_of_disjoint hSD, hA, hB, hS, hD] at h
    omega
  have hS' : S.card = a + (b + e) := by rw [hS, Nat.add_assoc]
  have hLA : (CL ++ [A]).map Finset.card = L ++ [a] := by simp [hL, hA]
  simp only [map_sub, LinearMap.sub_apply, placed, stateOp_mul, LinearMap.comp_apply]
  -- the right side
  have hv₄ : Fits (mergeWord L (a + b + e) d)
      ((CL ++ [S ∪ D] ++ CR) :: [CL ++ [S, D] ++ CR]) := fits_mergeWord S D hS hD
  have h₄ := stateOp_coassoc x (L := L) (R := R) (CR := CR) hL hAB hAB_T
  rw [hA, hB, hTc, (Finset.union_assoc A B T).trans hu] at h₄
  have e₄ := stateOp_whisk_single x (u := []) (U := []) (fits_nil _) hv₄
    (T := [CL ++ [A, B, T] ++ CR, CL ++ [A, B ∪ T] ++ CR, CL ++ [S ∪ D] ++ CR]) rfl rfl
    (T' := [CL ++ [A, B, T] ++ CR, CL ++ [A ∪ B, T] ++ CR, CL ++ [S ∪ D] ++ CR]) rfl rfl h₄
  simp only [List.cons_append, List.nil_append] at e₄
  rw [e₄]
  have hu₅ : Fits (splitWord L a b)
      ([CL ++ [A, B, T] ++ CR] ++ [CL ++ [A ∪ B, T] ++ CR]) := by
    have h := fits_splitWord (L := L) (CL := CL) (CR := T :: CR) A B hA hB
    simpa [List.append_assoc] using h
  have h₅ := stateOp_squareToN (x := x) (R := R) (CR := CR) hL (a := d) (e := e) hSD hAB_T
    ((Finset.union_assoc A B T).trans hu) hS hD hABc
  -- the left side
  have hu₁ : Fits (splitWord (L ++ [a]) b (e + d))
      ([CL ++ [A, B, T] ++ CR] ++ [CL ++ [A, B ∪ T] ++ CR]) := by
    have h := fits_splitWord (L := L ++ [a]) (CL := CL ++ [A]) (CR := CR) B T hB hTc
    simpa [List.append_assoc] using h
  have h₁ := stateOp_squareToN (x := x) (R := R) (CR := CR) hL (a := d) (e := b + e) hSD hABT hu
    hS' hD hA
  by_cases hABS : A ∪ B ⊆ S
  · have hAS : A ⊆ S := Finset.subset_union_left.trans hABS
    rw [if_pos hABS] at h₅
    have e₅ := stateOp_whisk_single x (v := []) (V := []) hu₅ (fits_nil _)
      (T := [CL ++ [A ∪ B, T] ++ CR, CL ++ [S ∪ D] ++ CR, CL ++ [S, D] ++ CR]) rfl rfl
      (T' := [CL ++ [A ∪ B, T] ++ CR, CL ++ [A ∪ B, S \ (A ∪ B), D] ++ CR, CL ++ [S, D] ++ CR])
      rfl rfl h₅
    simp only [List.cons_append, List.nil_append] at e₅
    rw [e₅]
    rw [if_pos hAS] at h₁
    have e₁ := stateOp_whisk_single x (v := []) (V := []) hu₁ (fits_nil _)
      (T := [CL ++ [A, B ∪ T] ++ CR, CL ++ [S ∪ D] ++ CR, CL ++ [S, D] ++ CR]) rfl rfl
      (T' := [CL ++ [A, B ∪ T] ++ CR, CL ++ [A, S \ A, D] ++ CR, CL ++ [S, D] ++ CR]) rfl rfl h₁
    simp only [List.cons_append, List.nil_append] at e₁
    rw [e₁]
    set E := S \ (A ∪ B) with hEdef
    have hABE : Disjoint (A ∪ B) E := Finset.disjoint_sdiff
    have hABE' : A ∪ B ∪ E = S := Finset.union_sdiff_of_subset hABS
    have hE : E.card = e := by
      rw [Finset.card_sdiff_of_subset hABS]
      omega
    have hBE : Disjoint B E := hABE.mono_left Finset.subset_union_right
    have hBEc : (B ∪ E).card = b + e := by rw [Finset.card_union_of_disjoint hBE, hB, hE]
    have hA_BE : Disjoint A (B ∪ E) :=
      Finset.disjoint_union_right.2 ⟨hAB, hABE.mono_left Finset.subset_union_left⟩
    have hrest : S \ A = B ∪ E :=
      sdiff_eq_of_union_eq hA_BE (by rw [← Finset.union_assoc, hABE'])
    rw [hrest]
    have hED : Disjoint E D := hSD.mono_left Finset.sdiff_subset
    obtain rfl : T = E ∪ D := by
      rw [← sdiff_eq_of_union_eq hAB_T ((Finset.union_assoc A B T).trans hu),
        Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint (hSD.mono_left hABS).symm]
    have hv₂ : Fits (splitWord L a (b + e))
        ((CL ++ [A, B ∪ E, D] ++ CR) :: [CL ++ [S, D] ++ CR]) := by
      have h := fits_splitWord (L := L) (CL := CL) (CR := D :: CR) A (B ∪ E) hA hBEc
      rw [← Finset.union_assoc, hABE'] at h
      simpa [List.append_assoc] using h
    have hBED : Disjoint (B ∪ E) D :=
      Finset.disjoint_union_left.2 ⟨(hSD.mono_left hABS).mono_left Finset.subset_union_right, hED⟩
    have h₂ := stateOp_squareToN (x := x) (R := R) (CR := CR) hLA (a := d) (e := e) hBED
      (C := B) (D := E ∪ D) hBT (Finset.union_assoc B E D).symm hBEc hD hB
    rw [if_pos Finset.subset_union_left, Finset.union_sdiff_cancel_left hBE] at h₂
    have e₂ := stateOp_whisk_single x (u := []) (U := []) (fits_nil _) hv₂
      (T := [CL ++ [A, B, E ∪ D] ++ CR, CL ++ [A, B ∪ (E ∪ D)] ++ CR, CL ++ [A, B ∪ E, D] ++ CR])
      rfl rfl
      (T' := [CL ++ [A, B, E ∪ D] ++ CR, CL ++ [A, B, E, D] ++ CR, CL ++ [A, B ∪ E, D] ++ CR])
      rfl rfl (m := squareToN K (L ++ [a]) d b e R)
      (by simpa [List.append_assoc, Finset.union_assoc] using h₂)
    simp only [List.cons_append, List.nil_append] at e₂
    rw [e₂]
    have hu₃ : Fits (mergeWord (L ++ [a, b]) e d)
        ([CL ++ [A, B, E ∪ D] ++ CR] ++ [CL ++ [A, B, E, D] ++ CR]) := by
      have h := fits_mergeWord (L := L ++ [a, b]) (CL := CL ++ [A, B]) (CR := CR) E D hE hD
      simpa [List.append_assoc] using h
    have h₃ := stateOp_coassoc x (L := L) (R := d :: R) (CR := D :: CR) hL hAB hABE
    rw [hA, hB, hE, hABE'] at h₃
    have e₃ := stateOp_whisk_single x (v := []) (V := []) hu₃ (fits_nil _)
      (T := [CL ++ [A, B, E, D] ++ CR, CL ++ [A, B ∪ E, D] ++ CR, CL ++ [S, D] ++ CR]) rfl rfl
      (T' := [CL ++ [A, B, E, D] ++ CR, CL ++ [A ∪ B, E, D] ++ CR, CL ++ [S, D] ++ CR]) rfl rfl
      (m := pieceCell K L (.coassoc a b e) (d :: R)) (by simpa [List.append_assoc] using h₃)
    simp only [List.cons_append, List.nil_append] at e₃
    rw [e₃]
    have hv₆ : Fits (splitWord L (a + b) e)
        ((CL ++ [A ∪ B, E, D] ++ CR) :: [CL ++ [S, D] ++ CR]) := by
      have h := fits_splitWord (L := L) (CL := CL) (CR := D :: CR) (A ∪ B) E hABc hE
      rw [hABE'] at h
      simpa [List.append_assoc] using h
    have h₆ := stateOp_interchange_splitMerge x (R := R) (CR := CR) hL hAB hED
    rw [hA, hB, hE, hD] at h₆
    have e₆ := stateOp_whisk_single x (u := []) (U := []) (fits_nil _) hv₆
      (T := [CL ++ [A, B, E ∪ D] ++ CR, CL ++ [A ∪ B, E ∪ D] ++ CR, CL ++ [A ∪ B, E, D] ++ CR])
      rfl rfl
      (T' := [CL ++ [A, B, E ∪ D] ++ CR, CL ++ [A, B, E, D] ++ CR, CL ++ [A ∪ B, E, D] ++ CR])
      rfl rfl h₆
    simp only [List.cons_append, List.nil_append] at e₆
    rw [e₆, sub_self]
  · rw [if_neg hABS] at h₅
    have e₅ := stateOp_whisk_zero x (v := []) (V := []) hu₅ (fits_nil _)
      (T := [CL ++ [A ∪ B, T] ++ CR, CL ++ [S ∪ D] ++ CR, CL ++ [S, D] ++ CR]) rfl rfl h₅
    simp only [List.cons_append, List.nil_append] at e₅
    rw [e₅, map_zero, sub_zero]
    by_cases hAS : A ⊆ S
    · rw [if_pos hAS] at h₁
      have e₁ := stateOp_whisk_single x (v := []) (V := []) hu₁ (fits_nil _)
        (T := [CL ++ [A, B ∪ T] ++ CR, CL ++ [S ∪ D] ++ CR, CL ++ [S, D] ++ CR]) rfl rfl
        (T' := [CL ++ [A, B ∪ T] ++ CR, CL ++ [A, S \ A, D] ++ CR, CL ++ [S, D] ++ CR]) rfl rfl h₁
      simp only [List.cons_append, List.nil_append] at e₁
      rw [e₁]
      have hc : (S \ A).card = b + e := by
        rw [Finset.card_sdiff_of_subset hAS]
        omega
      have hu₂ : B ∪ T = S \ A ∪ D := by
        rw [← sdiff_eq_of_union_eq hABT hu, Finset.union_sdiff_distrib,
          Finset.sdiff_eq_self_of_disjoint (hSD.mono_left hAS).symm]
      have hv₂ : Fits (splitWord L a (b + e))
          ((CL ++ [A, S \ A, D] ++ CR) :: [CL ++ [S, D] ++ CR]) := by
        have h := fits_splitWord (L := L) (CL := CL) (CR := D :: CR) A (S \ A) hA hc
        rw [Finset.union_sdiff_of_subset hAS] at h
        simpa [List.append_assoc] using h
      have h₂ := stateOp_squareToN (x := x) (R := R) (CR := CR) hLA (a := d) (e := e)
        (hSD.mono_left Finset.sdiff_subset) hBT hu₂ hc hD hB
      rw [if_neg fun h : B ⊆ S \ A =>
        hABS (Finset.union_subset hAS (h.trans Finset.sdiff_subset)), ← hu₂] at h₂
      have e₂ := stateOp_whisk_zero x (u := []) (U := []) (fits_nil _) hv₂
        (T := [CL ++ [A, B, T] ++ CR, CL ++ [A, B ∪ T] ++ CR, CL ++ [A, S \ A, D] ++ CR]) rfl rfl
        (m := squareToN K (L ++ [a]) d b e R) (by simpa [List.append_assoc] using h₂)
      simp only [List.cons_append, List.nil_append] at e₂
      rw [e₂, map_zero]
    · rw [if_neg hAS] at h₁
      have e₁ := stateOp_whisk_zero x (v := []) (V := []) hu₁ (fits_nil _)
        (T := [CL ++ [A, B ∪ T] ++ CR, CL ++ [S ∪ D] ++ CR, CL ++ [S, D] ++ CR]) rfl rfl h₁
      simp only [List.cons_append, List.nil_append] at e₁
      rw [e₁, map_zero, map_zero]

end FoamCat.SymModel
