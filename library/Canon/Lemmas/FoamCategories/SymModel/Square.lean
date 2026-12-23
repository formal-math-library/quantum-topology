/-
The two foams between the squares in the colouring model.
-/
import Canon.Lemmas.FoamCategories.SymModel.MergeSeam

/-!
# The foams between the two squares

On two uprights the merge followed by a split, and the split followed by a merge, are joined by
two foams.  From the first to the second the colouring passes when the outgoing left facet lies
in the incoming left one; back it passes with the product of the differences of the incoming
right and the outgoing left facet.

* `FoamCat.SymModel.fits_squareI`, `FoamCat.SymModel.fits_squareN`: lists fitting the squares.
* `FoamCat.SymModel.stateOp_squareToN`, `FoamCat.SymModel.stateOp_squareToI`: the values.
-/

namespace FoamCat.SymModel

open PresentedBicategory Finsupp

variable {n : ℕ} {K : Type*} [Field K] {x : Fin n → K} {L R : List ℕ}
  {CL CR : List (Finset (Fin n))} {a c e : ℕ} {S A C D E : Finset (Fin n)}

/-- A merge followed by a split. -/
theorem fits_squareI (hu : C ∪ D = S ∪ A) (hS : S.card = c + e) (hA : A.card = a)
    (hC : C.card = c) (hD : D.card = a + e) :
    Fits (squareI L a c e)
      [CL ++ [C, D] ++ CR, CL ++ [S ∪ A] ++ CR, CL ++ [S, A] ++ CR] := by
  refine Fits.append (U := [CL ++ [C, D] ++ CR]) (a := CL ++ [S ∪ A] ++ CR) ?_
    (fits_mergeWord S A hS hA)
  have h := fits_splitWord (L := L) (CL := CL) (CR := CR) C D hC hD
  rw [hu] at h
  exact h

/-- A split followed by a merge. -/
theorem fits_squareN (hC : C.card = c) (hE : E.card = e) (hA : A.card = a) :
    Fits (squareN L a c e)
      [CL ++ [C, E ∪ A] ++ CR, CL ++ [C, E, A] ++ CR, CL ++ [C ∪ E, A] ++ CR] := by
  refine Fits.append (U := [CL ++ [C, E ∪ A] ++ CR]) (a := CL ++ [C, E, A] ++ CR) ?_ ?_
  · have h := fits_mergeWord (L := L ++ [c]) (CL := CL ++ [C]) (CR := CR) E A hE hA
    simpa [List.append_assoc] using h
  · have h := fits_splitWord (L := L) (CL := CL) (CR := A :: CR) C E hC hE
    simpa [List.append_assoc] using h

variable (hL : CL.map Finset.card = L)
include hL

/-- **From the merge followed by a split to the split followed by a merge.** -/
theorem stateOp_squareToN (hSA : Disjoint S A) (hCD : Disjoint C D) (hu : C ∪ D = S ∪ A)
    (hS : S.card = c + e) (hA : A.card = a) (hC : C.card = c) :
    stateOp (foamLoc x) (squareToN K L a c e R)
        (single (pathOf [CL ++ [C, D] ++ CR, CL ++ [S ∪ A] ++ CR, CL ++ [S, A] ++ CR]) 1) =
      if C ⊆ S then single (pathOf [CL ++ [C, D] ++ CR, CL ++ [C, S \ C, A] ++ CR,
        CL ++ [S, A] ++ CR]) (1 : K) else 0 := by
  have hD : D.card = a + e := by
    have h := congrArg Finset.card hu
    rw [Finset.card_union_of_disjoint hCD, Finset.card_union_of_disjoint hSA] at h
    omega
  simp only [squareToN, placed, stateOp_mul, LinearMap.comp_apply]
  have e₁ := stateOp_whisk_sum x (fits_squareI (L := L) (CL := CL) (CR := CR) hu hS hA hC hD)
    (v := []) (U := [CL ++ [C, D] ++ CR, CL ++ [S ∪ A] ++ CR]) (V := []) (fits_nil _)
    (T := [CL ++ [S, A] ++ CR]) rfl rfl (I := S.powersetCard c)
    (T' := fun F => [CL ++ [S, A] ++ CR, CL ++ [F, S \ F, A] ++ CR, CL ++ [S, A] ++ CR])
    (fun _ _ => rfl) (fun _ _ => rfl) (m := pieceCell K L (.cup c e) (a :: R)) (by
      have h := stateOp_cup x (L := L) (R := a :: R) (CR := A :: CR) hL hS
      simpa [List.append_assoc] using h)
  simp only [List.nil_append, List.cons_append] at e₁
  rw [e₁]
  simp only [map_sum]
  refine Eq.trans (Finset.sum_congr rfl (g := fun F => ite (F = C)
      (single (pathOf [CL ++ [C, D] ++ CR, CL ++ [C, S \ C, A] ++ CR,
        CL ++ [S, A] ++ CR]) (1 : K)) 0) fun F hF => ?_) ?_
  · obtain ⟨hFS, hFc⟩ := Finset.mem_powersetCard.1 hF
    have hG : (S \ F).card = e := by
      rw [Finset.card_sdiff_of_subset hFS]
      omega
    have hFG : Disjoint F (S \ F) := Finset.disjoint_sdiff
    have hFS' : F ∪ S \ F = S := Finset.union_sdiff_of_subset hFS
    have hGA : Disjoint (S \ F) A := hSA.mono_left Finset.sdiff_subset
    have hFGA : Disjoint (F ∪ S \ F) A := by rwa [hFS']
    have hGAc : (S \ F ∪ A).card = e + a := by rw [Finset.card_union_of_disjoint hGA, hG, hA]
    set G := S \ F with hGdef
    have hall : F ∪ (G ∪ A) = S ∪ A := by rw [← Finset.union_assoc, hFS']
    have hu₂ : Fits (splitWord L c (a + e))
        ([CL ++ [C, D] ++ CR] ++ [CL ++ [S ∪ A] ++ CR]) := by
      have h := fits_splitWord (L := L) (CL := CL) (CR := CR) C D hC hD
      rw [hu] at h
      exact h
    have hv₂ : Fits (splitWord L c e) ((CL ++ [F, G, A] ++ CR) :: [CL ++ [S, A] ++ CR]) := by
      have h := fits_splitWord (L := L) (CL := CL) (CR := A :: CR) F G hFc hG
      rw [hFS'] at h
      simpa [List.append_assoc] using h
    have h₂ := stateOp_mergeCoassoc (x := x) (L := L) (R := R) (CL := CL) (CR := CR) hL hFG hFGA
    rw [hFc, hG, hA, hFS', hall] at h₂
    have e₂ := stateOp_whisk_single x hu₂ hv₂
      (T := [CL ++ [S ∪ A] ++ CR, CL ++ [S, A] ++ CR, CL ++ [F, G, A] ++ CR]) rfl rfl
      (T' := [CL ++ [S ∪ A] ++ CR, CL ++ [F, G ∪ A] ++ CR, CL ++ [F, G, A] ++ CR]) rfl rfl h₂
    simp only [List.nil_append, List.cons_append] at e₂
    rw [e₂]
    have hv₃ : Fits (squareN L a c e) ((CL ++ [F, G ∪ A] ++ CR) :: [CL ++ [F, G, A] ++ CR,
        CL ++ [S, A] ++ CR]) := by
      have h := fits_squareN (L := L) (CL := CL) (CR := CR) hFc hG hA
      rw [hFS'] at h
      exact h
    have hF_GA : Disjoint F (G ∪ A) :=
      Finset.disjoint_union_right.2 ⟨hFG, hSA.mono_left hFS⟩
    have h₃ := stateOp_unzip x (L := L) (R := R) (CL := CL) (CR := CR) hL hF_GA hCD
      (hC.trans hFc.symm) (hu.trans hall.symm)
    rw [hFc, hGAc, hall] at h₃
    by_cases hFC : F = C
    · rw [if_pos hFC.symm] at h₃
      have hDG : D = G ∪ A := by
        rw [← sdiff_eq_of_union_eq hF_GA hall, hFC, sdiff_eq_of_union_eq hCD hu]
      have e₃ := stateOp_whisk_single x (u := []) (U := []) (fits_nil _) hv₃
        (T := [CL ++ [C, D] ++ CR, CL ++ [S ∪ A] ++ CR, CL ++ [F, G ∪ A] ++ CR]) rfl rfl
        (T' := [CL ++ [F, G ∪ A] ++ CR]) (by simp [hFC, hDG]) rfl h₃
      simp only [List.nil_append, List.cons_append] at e₃
      rw [e₃, if_pos hFC, hFC, hDG, hGdef, hFC]
    · rw [if_neg (Ne.symm hFC)] at h₃
      have e₃ := stateOp_whisk_zero x (u := []) (U := []) (fits_nil _) hv₃
        (T := [CL ++ [C, D] ++ CR, CL ++ [S ∪ A] ++ CR, CL ++ [F, G ∪ A] ++ CR]) rfl rfl h₃
      simp only [List.nil_append, List.cons_append] at e₃
      rw [e₃, if_neg hFC]
  by_cases hCS : C ⊆ S
  · rw [Finset.sum_eq_single_of_mem C (Finset.mem_powersetCard.2 ⟨hCS, hC⟩)
      fun F _ hF => if_neg hF, if_pos rfl, if_pos hCS]
  · rw [if_neg hCS, Finset.sum_eq_zero]
    intro F hF
    exact if_neg fun (h : F = C) => hCS (h ▸ (Finset.mem_powersetCard.1 hF).1)

/-- **From the split followed by a merge to the merge followed by a split.** -/
theorem stateOp_squareToI (hx : Function.Injective x) (hCE : Disjoint C E) (hEA : Disjoint E A)
    (hC : C.card = c) (hE : E.card = e) (hA : A.card = a) :
    stateOp (foamLoc x) (squareToI K L a c e R)
        (single (pathOf [CL ++ [C, E ∪ A] ++ CR, CL ++ [C, E, A] ++ CR,
          CL ++ [C ∪ E, A] ++ CR]) 1) =
      discriminant x A C • single (pathOf [CL ++ [C, E ∪ A] ++ CR, CL ++ [C ∪ E ∪ A] ++ CR,
        CL ++ [C ∪ E, A] ++ CR]) (1 : K) := by
  have hEAc : (E ∪ A).card = e + a := by rw [Finset.card_union_of_disjoint hEA, hE, hA]
  simp only [squareToI, placed, stateOp_mul, LinearMap.comp_apply]
  have h₁ := stateOp_zip x (L := L) (R := R) (CL := CL) (CR := CR) hL (A := C) (B := E ∪ A)
  rw [hC, hEAc] at h₁
  have e₁ := stateOp_whisk_smul x (u := []) (U := [])
    (V := [CL ++ [C, E, A] ++ CR, CL ++ [C ∪ E, A] ++ CR]) (fits_nil _)
    (fits_squareN (L := L) hC hE hA) (T := [CL ++ [C, E ∪ A] ++ CR]) rfl rfl
    (T' := [CL ++ [C, E ∪ A] ++ CR, CL ++ [C ∪ (E ∪ A)] ++ CR, CL ++ [C, E ∪ A] ++ CR]) rfl rfl h₁
  simp only [List.nil_append, List.cons_append] at e₁
  rw [e₁]
  simp only [map_smul]
  rw [discriminant_union_left x hEA]
  by_cases hAC : Disjoint A C
  · have hCEA : Disjoint (C ∪ E) A := Finset.disjoint_union_left.2 ⟨hAC.symm, hEA⟩
    have hu₂ : Fits (splitWord L c (a + e))
        ([CL ++ [C, E ∪ A] ++ CR] ++ [CL ++ [C ∪ (E ∪ A)] ++ CR]) :=
      fits_splitWord C (E ∪ A) hC (by rw [hEAc, Nat.add_comm])
    have hv₂ : Fits (splitWord L c e) ((CL ++ [C, E, A] ++ CR) :: [CL ++ [C ∪ E, A] ++ CR]) := by
      have h := fits_splitWord (L := L) (CL := CL) (CR := A :: CR) C E hC hE
      simpa [List.append_assoc] using h
    have h₂ := stateOp_mergeAssoc (x := x) (L := L) (R := R) (CL := CL) (CR := CR) hL hCE hCEA
    rw [hC, hE, hA] at h₂
    have e₂ := stateOp_whisk_single x hu₂ hv₂
      (T := [CL ++ [C ∪ (E ∪ A)] ++ CR, CL ++ [C, E ∪ A] ++ CR, CL ++ [C, E, A] ++ CR]) rfl rfl
      (T' := [CL ++ [C ∪ E ∪ A] ++ CR, CL ++ [C ∪ E, A] ++ CR, CL ++ [C, E, A] ++ CR])
      (by simp [Finset.union_assoc]) rfl h₂
    simp only [List.nil_append, List.cons_append] at e₂
    rw [e₂]
    have hu₃ : Fits (squareI L a c e) ([CL ++ [C, E ∪ A] ++ CR, CL ++ [C ∪ E ∪ A] ++ CR] ++
        [CL ++ [C ∪ E, A] ++ CR]) :=
      fits_squareI (Finset.union_assoc C E A).symm
        (by rw [Finset.card_union_of_disjoint hCE, hC, hE]) hA hC (by rw [hEAc, Nat.add_comm])
    have e₃ := stateOp_whisk_smul x (v := []) (V := []) hu₃ (fits_nil _)
      (T := [CL ++ [C ∪ E, A] ++ CR, CL ++ [C, E, A] ++ CR, CL ++ [C ∪ E, A] ++ CR]) rfl rfl
      (T' := [CL ++ [C ∪ E, A] ++ CR]) rfl rfl
      (m := pieceCell K L (.cap c e) (a :: R)) (by
        have h := stateOp_cap x (L := L) (R := a :: R) (CR := A :: CR) hL hCE
        rw [hC, hE] at h
        simpa [List.append_assoc] using h)
    simp only [List.nil_append, List.cons_append] at e₃
    rw [e₃]
    simp only [smul_smul]
    congr 1
    rw [mul_comm (discriminant x E C), mul_assoc,
      mul_inv_cancel₀ (discriminant_ne_zero x hx hCE.symm), mul_one]
  · rw [discriminant_eq_zero x hAC, mul_zero, zero_smul, zero_smul]

end FoamCat.SymModel
