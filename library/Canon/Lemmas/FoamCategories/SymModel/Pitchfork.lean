/-
The first pair of pitchfork relations holds in the colouring model.
-/
import Canon.Lemmas.FoamCategories.SymModel.InterchangeValue
import Canon.Lemmas.FoamCategories.SymModel.Square

/-!
# A split slides through two merges

Towards the composite of merges the colouring passes with the product of the differences of the
merged facets and the facet that leaves on the left; back it passes when that facet lies in the
incoming left one.

* `FoamCat.SymModel.stateOp_forkMerge`, `FoamCat.SymModel.stateOp_forkMergeInv`: the relations.
-/

namespace FoamCat.SymModel

open PresentedBicategory Finsupp

variable {n : ℕ} {K : Type*} [Field K] {x : Fin n → K} {L R : List ℕ}
  {CL CR : List (Finset (Fin n))} (hL : CL.map Finset.card = L)
  {a b d e : ℕ} {A B D E S T : Finset (Fin n)}
include hL

/-- **From the split first to the merges first.** -/
theorem stateOp_forkMerge (hx : Function.Injective x) (hD : D.card = d) (hE : E.card = e)
    (hB : B.card = b) (hA : A.card = a) (hDE : Disjoint D E) (hEB : Disjoint E B)
    (hEBA : Disjoint (E ∪ B) A) :
    stateOp (foamLoc x)
        (whisk K [] (splitWord L d e) (mergeAssoc K (L ++ [d]) e b a R) *
              whisk K (mergeWord (L ++ [d]) (e + b) a) [] (squareToI K L b d e (a :: R)) *
              whisk K [] (mergeWord L (d + e) b) (squareToI K L a d (e + b) R) -
            placed K (mergeWord (L ++ [d]) e (a + b)) L
              (.interchangeInv (.split d e) [] (.merge b a)) R [] *
              whisk K [] (mergeWord (L ++ [d + e]) b a) (squareToI K L (a + b) d e R) *
              whisk K (splitWord L d (a + b + e)) [] (mergeAssoc K L (d + e) b a R))
        (single (pathOf [CL ++ [D, E ∪ (B ∪ A)] ++ CR, CL ++ [D, E, B ∪ A] ++ CR,
          CL ++ [D, E, B, A] ++ CR, CL ++ [D ∪ E, B, A] ++ CR]) 1) = 0 := by
  have hEA : Disjoint E A := hEBA.mono_left Finset.subset_union_left
  have hBA : Disjoint B A := hEBA.mono_left Finset.subset_union_right
  have hE_BA : Disjoint E (B ∪ A) := Finset.disjoint_union_right.2 ⟨hEB, hEA⟩
  have hEBc : (E ∪ B).card = e + b := by rw [Finset.card_union_of_disjoint hEB, hE, hB]
  have hBAc : (B ∪ A).card = a + b := by
    rw [Finset.card_union_of_disjoint hBA, hA, hB, Nat.add_comm]
  have hDEc : (D ∪ E).card = d + e := by rw [Finset.card_union_of_disjoint hDE, hD, hE]
  have hLD : (CL ++ [D]).map Finset.card = L ++ [d] := by simp [hL, hD]
  simp only [map_sub, LinearMap.sub_apply, placed, stateOp_mul, LinearMap.comp_apply]
  -- the left side
  have hv₁ : Fits (splitWord L d e)
      ((CL ++ [D, E, B, A] ++ CR) :: [CL ++ [D ∪ E, B, A] ++ CR]) := by
    have h := fits_splitWord (L := L) (CL := CL) (CR := B :: A :: CR) D E hD hE
    simpa [List.append_assoc] using h
  have h₁ := stateOp_mergeAssoc (x := x) (L := L ++ [d]) (R := R) (CR := CR) hLD hEB hEBA
  rw [hE, hB, hA] at h₁
  have e₁ := stateOp_whisk_single x (u := []) (U := []) (fits_nil _) hv₁
    (T := [CL ++ [D, E ∪ (B ∪ A)] ++ CR, CL ++ [D, E, B ∪ A] ++ CR, CL ++ [D, E, B, A] ++ CR])
    rfl rfl
    (T' := [CL ++ [D, E ∪ B ∪ A] ++ CR, CL ++ [D, E ∪ B, A] ++ CR, CL ++ [D, E, B, A] ++ CR])
    (by simp [Finset.union_assoc]) rfl (m := mergeAssoc K (L ++ [d]) e b a R)
    (by simpa [List.append_assoc] using h₁)
  simp only [List.cons_append, List.nil_append] at e₁
  rw [e₁]
  have hu₂ : Fits (mergeWord (L ++ [d]) (e + b) a)
      ([CL ++ [D, E ∪ B ∪ A] ++ CR] ++ [CL ++ [D, E ∪ B, A] ++ CR]) := by
    have h := fits_mergeWord (L := L ++ [d]) (CL := CL ++ [D]) (CR := CR) (E ∪ B) A hEBc hA
    simpa [List.append_assoc] using h
  have h₂ := stateOp_squareToI (x := x) (R := a :: R) (CR := A :: CR) hL hx hDE hEB hD hE hB
  have e₂ := stateOp_whisk_smul x (v := []) (V := []) hu₂ (fits_nil _)
    (T := [CL ++ [D, E ∪ B, A] ++ CR, CL ++ [D, E, B, A] ++ CR, CL ++ [D ∪ E, B, A] ++ CR]) rfl rfl
    (T' := [CL ++ [D, E ∪ B, A] ++ CR, CL ++ [D ∪ E ∪ B, A] ++ CR, CL ++ [D ∪ E, B, A] ++ CR])
    rfl rfl (m := squareToI K L b d e (a :: R)) (by simpa [List.append_assoc] using h₂)
  simp only [List.cons_append, List.nil_append] at e₂
  rw [e₂]
  simp only [map_smul]
  -- the right side
  have hu₄ : Fits (mergeWord (L ++ [d]) e (a + b))
      ([CL ++ [D, E ∪ (B ∪ A)] ++ CR] ++ [CL ++ [D, E, B ∪ A] ++ CR]) := by
    have h := fits_mergeWord (L := L ++ [d]) (CL := CL ++ [D]) (CR := CR) E (B ∪ A) hE hBAc
    simpa [List.append_assoc] using h
  have h₄ := stateOp_interchangeInv_splitMerge x (R := R) (CR := CR) hL hDE hBA
  rw [hD, hE, hB, hA] at h₄
  have e₄ := stateOp_whisk_single x (v := []) (V := []) hu₄ (fits_nil _)
    (T := [CL ++ [D, E, B ∪ A] ++ CR, CL ++ [D, E, B, A] ++ CR, CL ++ [D ∪ E, B, A] ++ CR]) rfl rfl
    (T' := [CL ++ [D, E, B ∪ A] ++ CR, CL ++ [D ∪ E, B ∪ A] ++ CR, CL ++ [D ∪ E, B, A] ++ CR])
    rfl rfl h₄
  simp only [List.cons_append, List.nil_append] at e₄
  rw [e₄]
  have hv₅ : Fits (mergeWord (L ++ [d + e]) b a)
      ((CL ++ [D ∪ E, B ∪ A] ++ CR) :: [CL ++ [D ∪ E, B, A] ++ CR]) := by
    have h := fits_mergeWord (L := L ++ [d + e]) (CL := CL ++ [D ∪ E]) (CR := CR) B A hB hA
    simpa [List.append_assoc] using h
  have h₅ := stateOp_squareToI (x := x) (R := R) (CR := CR) hL hx hDE hE_BA hD hE hBAc
  have e₅ := stateOp_whisk_smul x (u := []) (U := []) (fits_nil _) hv₅
    (T := [CL ++ [D, E ∪ (B ∪ A)] ++ CR, CL ++ [D, E, B ∪ A] ++ CR, CL ++ [D ∪ E, B ∪ A] ++ CR])
    rfl rfl
    (T' := [CL ++ [D, E ∪ (B ∪ A)] ++ CR, CL ++ [D ∪ E ∪ (B ∪ A)] ++ CR,
      CL ++ [D ∪ E, B ∪ A] ++ CR]) rfl rfl h₅
  simp only [List.cons_append, List.nil_append] at e₅
  rw [e₅]
  simp only [map_smul, discriminant_union_left x hBA]
  by_cases hBD : Disjoint B D
  swap
  · simp [discriminant_eq_zero x hBD]
  have hD_EB : Disjoint D (E ∪ B) := Finset.disjoint_union_right.2 ⟨hDE, hBD.symm⟩
  have hv₃ : Fits (mergeWord L (d + e) b)
      ((CL ++ [D ∪ (E ∪ B), A] ++ CR) :: [CL ++ [D ∪ E, B, A] ++ CR]) := by
    have h := fits_mergeWord (L := L) (CL := CL) (CR := A :: CR) (D ∪ E) B hDEc hB
    rw [Finset.union_assoc] at h
    simpa [List.append_assoc] using h
  have h₃ := stateOp_squareToI (x := x) (R := R) (CR := CR) hL hx hD_EB hEBA hD hEBc hA
  have e₃ := stateOp_whisk_smul x (u := []) (U := []) (fits_nil _) hv₃
    (T := [CL ++ [D, E ∪ B ∪ A] ++ CR, CL ++ [D, E ∪ B, A] ++ CR, CL ++ [D ∪ E ∪ B, A] ++ CR]) rfl
    (by simp [Finset.union_assoc])
    (T' := [CL ++ [D, E ∪ B ∪ A] ++ CR, CL ++ [D ∪ (E ∪ B) ∪ A] ++ CR,
      CL ++ [D ∪ E ∪ B, A] ++ CR]) rfl (by simp [Finset.union_assoc])
    (m := squareToI K L a d (e + b) R) (by simpa [Finset.union_assoc] using h₃)
  simp only [List.cons_append, List.nil_append] at e₃
  rw [e₃, smul_smul, sub_eq_zero]
  by_cases hAD : Disjoint A D
  swap
  · simp [discriminant_eq_zero x hAD]
  have hDE_B : Disjoint (D ∪ E) B := Finset.disjoint_union_left.2 ⟨hBD.symm, hEB⟩
  have hDEB_A : Disjoint (D ∪ E ∪ B) A :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨hAD.symm, hEA⟩, hBA⟩
  have hu₆ : Fits (splitWord L d (a + b + e))
      ([CL ++ [D, E ∪ (B ∪ A)] ++ CR] ++ [CL ++ [D ∪ E ∪ (B ∪ A)] ++ CR]) := by
    have h := fits_splitWord (L := L) (CL := CL) (CR := CR) D (E ∪ (B ∪ A)) hD
      (b := a + b + e) (by rw [Finset.card_union_of_disjoint hE_BA, hE, hBAc, Nat.add_comm])
    rwa [← Finset.union_assoc D] at h
  have h₆ := stateOp_mergeAssoc (x := x) (L := L) (R := R) (CR := CR) hL hDE_B hDEB_A
  rw [hDEc, hB, hA] at h₆
  have e₆ := stateOp_whisk_single x (v := []) (V := []) hu₆ (fits_nil _)
    (T := [CL ++ [D ∪ E ∪ (B ∪ A)] ++ CR, CL ++ [D ∪ E, B ∪ A] ++ CR,
      CL ++ [D ∪ E, B, A] ++ CR]) rfl rfl
    (T' := [CL ++ [D ∪ E ∪ B ∪ A] ++ CR, CL ++ [D ∪ E ∪ B, A] ++ CR,
      CL ++ [D ∪ E, B, A] ++ CR]) (by simp [Finset.union_assoc]) rfl h₆
  simp only [List.cons_append, List.nil_append] at e₆
  rw [e₆]
  simp [Finset.union_assoc]

/-- **From the merges first to the split first.** -/
theorem stateOp_forkMergeInv (hS : S.card = d + e) (hB : B.card = b) (hA : A.card = a)
    (hD : D.card = d) (hSB : Disjoint S B) (hSBA : Disjoint (S ∪ B) A) (hDT : Disjoint D T)
    (hu : D ∪ T = S ∪ B ∪ A) :
    stateOp (foamLoc x)
        (whisk K [] (mergeWord L (d + e) b) (squareToN K L a d (e + b) R) *
              whisk K (mergeWord (L ++ [d]) (e + b) a) [] (squareToN K L b d e (a :: R)) *
              whisk K [] (splitWord L d e) (mergeCoassoc K (L ++ [d]) e b a R) -
            whisk K (splitWord L d (a + b + e)) [] (mergeCoassoc K L (d + e) b a R) *
              whisk K [] (mergeWord (L ++ [d + e]) b a) (squareToN K L (a + b) d e R) *
              placed K (mergeWord (L ++ [d]) e (a + b)) L
                (.interchange (.split d e) [] (.merge b a)) R [])
        (single (pathOf [CL ++ [D, T] ++ CR, CL ++ [S ∪ B ∪ A] ++ CR, CL ++ [S ∪ B, A] ++ CR,
          CL ++ [S, B, A] ++ CR]) 1) = 0 := by
  have hSA : Disjoint S A := hSBA.mono_left Finset.subset_union_left
  have hBA : Disjoint B A := hSBA.mono_left Finset.subset_union_right
  have hS_BA : Disjoint S (B ∪ A) := Finset.disjoint_union_right.2 ⟨hSB, hSA⟩
  have hSBc : (S ∪ B).card = d + (e + b) := by
    rw [Finset.card_union_of_disjoint hSB, hS, hB, Nat.add_assoc]
  have hBAc : (B ∪ A).card = a + b := by
    rw [Finset.card_union_of_disjoint hBA, hA, hB, Nat.add_comm]
  have hTc : T.card = a + b + e := by
    have h := congrArg Finset.card hu
    rw [Finset.card_union_of_disjoint hDT, Finset.card_union_of_disjoint hSBA, hSBc, hD, hA] at h
    omega
  simp only [map_sub, LinearMap.sub_apply, placed, stateOp_mul, LinearMap.comp_apply]
  -- the right side
  have hu₄ : Fits (splitWord L d (a + b + e))
      ([CL ++ [D, T] ++ CR] ++ [CL ++ [S ∪ B ∪ A] ++ CR]) := by
    have h := fits_splitWord (L := L) (CL := CL) (CR := CR) D T hD hTc
    rwa [hu] at h
  have h₄ := stateOp_mergeCoassoc (x := x) (L := L) (R := R) (CR := CR) hL hSB hSBA
  rw [hS, hB, hA] at h₄
  have e₄ := stateOp_whisk_single x (v := []) (V := []) hu₄ (fits_nil _)
    (T := [CL ++ [S ∪ B ∪ A] ++ CR, CL ++ [S ∪ B, A] ++ CR, CL ++ [S, B, A] ++ CR]) rfl rfl
    (T' := [CL ++ [S ∪ (B ∪ A)] ++ CR, CL ++ [S, B ∪ A] ++ CR, CL ++ [S, B, A] ++ CR])
    (by simp [Finset.union_assoc]) rfl h₄
  simp only [List.cons_append, List.nil_append] at e₄
  rw [e₄]
  have hv₅ : Fits (mergeWord (L ++ [d + e]) b a)
      ((CL ++ [S, B ∪ A] ++ CR) :: [CL ++ [S, B, A] ++ CR]) := by
    have h := fits_mergeWord (L := L ++ [d + e]) (CL := CL ++ [S]) (CR := CR) B A hB hA
    simpa [List.append_assoc] using h
  have h₅ := stateOp_squareToN (x := x) (R := R) (CR := CR) hL (a := a + b) (e := e) hS_BA hDT
    (hu.trans (Finset.union_assoc S B A)) hS hBAc hD
  -- the left side
  have hv₁ : Fits (mergeWord L (d + e) b)
      ((CL ++ [S ∪ B, A] ++ CR) :: [CL ++ [S, B, A] ++ CR]) := by
    have h := fits_mergeWord (L := L) (CL := CL) (CR := A :: CR) S B hS hB
    simpa [List.append_assoc] using h
  have h₁ := stateOp_squareToN (x := x) (R := R) (CR := CR) hL (a := a) (e := e + b) hSBA hDT hu
    hSBc hA hD
  by_cases hDS : D ⊆ S
  · rw [if_pos hDS] at h₅
    have e₅ := stateOp_whisk_single x (u := []) (U := []) (fits_nil _) hv₅
      (T := [CL ++ [D, T] ++ CR, CL ++ [S ∪ (B ∪ A)] ++ CR, CL ++ [S, B ∪ A] ++ CR]) rfl rfl
      (T' := [CL ++ [D, T] ++ CR, CL ++ [D, S \ D, B ∪ A] ++ CR, CL ++ [S, B ∪ A] ++ CR]) rfl rfl h₅
    simp only [List.cons_append, List.nil_append] at e₅
    rw [e₅]
    rw [if_pos (hDS.trans Finset.subset_union_left)] at h₁
    have e₁ := stateOp_whisk_single x (u := []) (U := []) (fits_nil _) hv₁
      (T := [CL ++ [D, T] ++ CR, CL ++ [S ∪ B ∪ A] ++ CR, CL ++ [S ∪ B, A] ++ CR]) rfl rfl
      (T' := [CL ++ [D, T] ++ CR, CL ++ [D, (S ∪ B) \ D, A] ++ CR, CL ++ [S ∪ B, A] ++ CR])
      rfl rfl h₁
    simp only [List.cons_append, List.nil_append] at e₁
    rw [e₁]
    set E := S \ D with hEdef
    have hDE : Disjoint D E := Finset.disjoint_sdiff
    have hDE' : D ∪ E = S := Finset.union_sdiff_of_subset hDS
    have hE : E.card = e := by
      rw [Finset.card_sdiff_of_subset hDS]
      omega
    have hEB : Disjoint E B := hSB.mono_left Finset.sdiff_subset
    have hEBA : Disjoint (E ∪ B) A :=
      hSBA.mono_left (Finset.union_subset_union_left Finset.sdiff_subset)
    have hDB : Disjoint D B := hSB.mono_left hDS
    rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hDB.symm, ← hEdef]
    obtain rfl : T = E ∪ B ∪ A := by
      rw [← sdiff_eq_of_union_eq hDT hu, Finset.union_sdiff_distrib, Finset.union_sdiff_distrib,
        Finset.sdiff_eq_self_of_disjoint hDB.symm,
        Finset.sdiff_eq_self_of_disjoint (hSA.mono_left hDS).symm]
    have hu₂ : Fits (mergeWord (L ++ [d]) (e + b) a)
        ([CL ++ [D, E ∪ B ∪ A] ++ CR] ++ [CL ++ [D, E ∪ B, A] ++ CR]) := by
      have h := fits_mergeWord (L := L ++ [d]) (CL := CL ++ [D]) (CR := CR) (E ∪ B) A
        (a := e + b) (by rw [Finset.card_union_of_disjoint hEB, hE, hB]) hA
      simpa [List.append_assoc] using h
    have h₂ := stateOp_squareToN (x := x) (R := a :: R) (CR := A :: CR) hL (a := b) (e := e) hSB
      (C := D) (D := E ∪ B) (Finset.disjoint_union_right.2 ⟨hDE, hDB⟩)
      (by rw [← Finset.union_assoc, hDE']) hS hB hD
    rw [if_pos hDS, ← hEdef] at h₂
    have e₂ := stateOp_whisk_single x (v := []) (V := []) hu₂ (fits_nil _)
      (T := [CL ++ [D, E ∪ B, A] ++ CR, CL ++ [S ∪ B, A] ++ CR, CL ++ [S, B, A] ++ CR]) rfl rfl
      (T' := [CL ++ [D, E ∪ B, A] ++ CR, CL ++ [D, E, B, A] ++ CR, CL ++ [S, B, A] ++ CR])
      rfl rfl (m := squareToN K L b d e (a :: R)) (by simpa [List.append_assoc] using h₂)
    simp only [List.cons_append, List.nil_append] at e₂
    rw [e₂]
    have hv₃ : Fits (splitWord L d e)
        ((CL ++ [D, E, B, A] ++ CR) :: [CL ++ [S, B, A] ++ CR]) := by
      have h := fits_splitWord (L := L) (CL := CL) (CR := B :: A :: CR) D E hD hE
      rw [hDE'] at h
      simpa [List.append_assoc] using h
    have hLD : (CL ++ [D]).map Finset.card = L ++ [d] := by simp [hL, hD]
    have h₃ := stateOp_mergeCoassoc (x := x) (L := L ++ [d]) (R := R) (CR := CR) hLD hEB hEBA
    rw [hE, hB, hA] at h₃
    have e₃ := stateOp_whisk_single x (u := []) (U := []) (fits_nil _) hv₃
      (T := [CL ++ [D, E ∪ B ∪ A] ++ CR, CL ++ [D, E ∪ B, A] ++ CR, CL ++ [D, E, B, A] ++ CR])
      rfl rfl
      (T' := [CL ++ [D, E ∪ (B ∪ A)] ++ CR, CL ++ [D, E, B ∪ A] ++ CR, CL ++ [D, E, B, A] ++ CR])
      (by simp [Finset.union_assoc]) rfl (m := mergeCoassoc K (L ++ [d]) e b a R)
      (by simpa [List.append_assoc] using h₃)
    simp only [List.cons_append, List.nil_append] at e₃
    rw [e₃, Finset.union_assoc E B A]
    have hu₆ : Fits (mergeWord (L ++ [d]) e (a + b))
        ([CL ++ [D, E ∪ (B ∪ A)] ++ CR] ++ [CL ++ [D, E, B ∪ A] ++ CR]) := by
      have h := fits_mergeWord (L := L ++ [d]) (CL := CL ++ [D]) (CR := CR) E (B ∪ A) hE hBAc
      simpa [List.append_assoc] using h
    have h₆ := stateOp_interchange_splitMerge x (R := R) (CR := CR) hL hDE hBA
    rw [hD, hE, hB, hA, hDE'] at h₆
    have e₆ := stateOp_whisk_single x (v := []) (V := []) hu₆ (fits_nil _)
      (T := [CL ++ [D, E, B ∪ A] ++ CR, CL ++ [S, B ∪ A] ++ CR, CL ++ [S, B, A] ++ CR]) rfl rfl
      (T' := [CL ++ [D, E, B ∪ A] ++ CR, CL ++ [D, E, B, A] ++ CR, CL ++ [S, B, A] ++ CR])
      rfl rfl h₆
    simp only [List.cons_append, List.nil_append] at e₆
    rw [e₆, sub_self]
  · rw [if_neg hDS] at h₅
    have e₅ := stateOp_whisk_zero x (u := []) (U := []) (fits_nil _) hv₅
      (T := [CL ++ [D, T] ++ CR, CL ++ [S ∪ (B ∪ A)] ++ CR, CL ++ [S, B ∪ A] ++ CR]) rfl rfl h₅
    simp only [List.cons_append, List.nil_append] at e₅
    rw [e₅, map_zero, sub_zero]
    by_cases hDSB : D ⊆ S ∪ B
    · rw [if_pos hDSB] at h₁
      have e₁ := stateOp_whisk_single x (u := []) (U := []) (fits_nil _) hv₁
        (T := [CL ++ [D, T] ++ CR, CL ++ [S ∪ B ∪ A] ++ CR, CL ++ [S ∪ B, A] ++ CR]) rfl rfl
        (T' := [CL ++ [D, T] ++ CR, CL ++ [D, (S ∪ B) \ D, A] ++ CR, CL ++ [S ∪ B, A] ++ CR])
        rfl rfl h₁
      simp only [List.cons_append, List.nil_append] at e₁
      rw [e₁]
      obtain rfl : T = (S ∪ B) \ D ∪ A := by
        rw [← sdiff_eq_of_union_eq hDT hu, Finset.union_sdiff_distrib,
          Finset.sdiff_eq_self_of_disjoint (hSBA.mono_left hDSB).symm]
      have hc : ((S ∪ B) \ D).card = e + b := by
        rw [Finset.card_sdiff_of_subset hDSB]
        omega
      have hu₂ : Fits (mergeWord (L ++ [d]) (e + b) a)
          ([CL ++ [D, (S ∪ B) \ D ∪ A] ++ CR] ++ [CL ++ [D, (S ∪ B) \ D, A] ++ CR]) := by
        have h := fits_mergeWord (L := L ++ [d]) (CL := CL ++ [D]) (CR := CR) ((S ∪ B) \ D) A hc hA
        simpa [List.append_assoc] using h
      have h₂ := stateOp_squareToN (x := x) (R := a :: R) (CR := A :: CR) hL (a := b) (e := e) hSB
        (C := D) (D := (S ∪ B) \ D) Finset.disjoint_sdiff (Finset.union_sdiff_of_subset hDSB) hS hB
        hD
      rw [if_neg hDS] at h₂
      have e₂ := stateOp_whisk_zero x (v := []) (V := []) hu₂ (fits_nil _)
        (T := [CL ++ [D, (S ∪ B) \ D, A] ++ CR, CL ++ [S ∪ B, A] ++ CR, CL ++ [S, B, A] ++ CR])
        rfl rfl (m := squareToN K L b d e (a :: R)) (by simpa [List.append_assoc] using h₂)
      simp only [List.cons_append, List.nil_append] at e₂
      rw [e₂, map_zero]
    · rw [if_neg hDSB] at h₁
      have e₁ := stateOp_whisk_zero x (u := []) (U := []) (fits_nil _) hv₁
        (T := [CL ++ [D, T] ++ CR, CL ++ [S ∪ B ∪ A] ++ CR, CL ++ [S ∪ B, A] ++ CR]) rfl rfl h₁
      simp only [List.cons_append, List.nil_append] at e₁
      rw [e₁, map_zero, map_zero]

end FoamCat.SymModel
