/-
The seam crossings of merges in the colouring model.
-/
import Canon.Lemmas.FoamCategories.SymModel.PlacedValue
import Canon.FoamCategories.Foam.Relations

/-!
# The seam crossings of merges

Both mates of the seam crossing of splits carry the colouring of one tree of merges to that of
the other with the coefficient one.

* `FoamCat.SymModel.stateOp_mergeAssoc`, `FoamCat.SymModel.stateOp_mergeCoassoc`: the values of
  the mates along cups and unzips.
* `FoamCat.SymModel.stateOp_mergeAssocAlt`, `FoamCat.SymModel.stateOp_mergeCoassocAlt`: those
  along zips and caps.
-/

namespace FoamCat.SymModel

open PresentedBicategory Finsupp

variable {n : ℕ} {K : Type*} [Field K] {x : Fin n → K} {L R : List ℕ}
  {CL CR : List (Finset (Fin n))}

/-- A pair of parts of a set is determined by one of them. -/
theorem sdiff_eq_of_union_eq {A B S : Finset (Fin n)} (h : Disjoint A B) (e : A ∪ B = S) :
    S \ A = B := by
  rw [← e, Finset.union_sdiff_cancel_left h]

variable {A B C : Finset (Fin n)}

/-- The tree that merges the right pair first fits its web. -/
theorem fits_mergeRight (A B C : Finset (Fin n)) (hBC : Disjoint B C) :
    Fits (mergeRight L A.card B.card C.card)
      [CL ++ [A ∪ (B ∪ C)] ++ CR, CL ++ [A, B ∪ C] ++ CR, CL ++ [A, B, C] ++ CR] := by
  refine Fits.append (U := [CL ++ [A ∪ (B ∪ C)] ++ CR]) (a := CL ++ [A, B ∪ C] ++ CR)
    (fits_mergeWord A (B ∪ C) rfl (Finset.card_union_of_disjoint hBC)) ?_
  have h := fits_mergeWord (L := L ++ [A.card]) (CL := CL ++ [A]) (CR := CR) B C rfl rfl
  simpa [List.append_assoc] using h

/-- The tree that merges the left pair first fits its web. -/
theorem fits_mergeLeft (A B C : Finset (Fin n)) (hAB : Disjoint A B) :
    Fits (mergeLeft L A.card B.card C.card)
      [CL ++ [A ∪ B ∪ C] ++ CR, CL ++ [A ∪ B, C] ++ CR, CL ++ [A, B, C] ++ CR] := by
  refine Fits.append (U := [CL ++ [A ∪ B ∪ C] ++ CR]) (a := CL ++ [A ∪ B, C] ++ CR)
    (fits_mergeWord (A ∪ B) C (Finset.card_union_of_disjoint hAB) rfl) ?_
  have h := fits_mergeWord (L := L) (CL := CL) (CR := C :: CR) A B rfl rfl
  simpa [List.append_assoc] using h

variable (hL : CL.map Finset.card = L)
include hL

/-- **The mate of the seam crossing along cups and unzips.** -/
theorem stateOp_mergeAssoc (hAB : Disjoint A B) (hC : Disjoint (A ∪ B) C) :
    stateOp (foamLoc x) (mergeAssoc K L A.card B.card C.card R)
        (single (pathOf [CL ++ [A ∪ (B ∪ C)] ++ CR, CL ++ [A, B ∪ C] ++ CR,
          CL ++ [A, B, C] ++ CR]) 1) =
      single (pathOf [CL ++ [A ∪ B ∪ C] ++ CR, CL ++ [A ∪ B, C] ++ CR,
        CL ++ [A, B, C] ++ CR]) (1 : K) := by
  have hAC : Disjoint A C := hC.mono_left Finset.subset_union_left
  have hBC : Disjoint B C := hC.mono_left Finset.subset_union_right
  have hABC : Disjoint A (B ∪ C) := Finset.disjoint_union_right.2 ⟨hAB, hAC⟩
  have hBCc := Finset.card_union_of_disjoint hBC
  have hABc := Finset.card_union_of_disjoint hAB
  set t := A ∪ (B ∪ C) with ht
  have htc : t.card = A.card + B.card + C.card := by
    rw [ht, Finset.card_union_of_disjoint hABC, hBCc, Nat.add_assoc]
  have ht' : A ∪ B ∪ C = t := Finset.union_assoc A B C
  have hLA : (CL ++ [A]).map Finset.card = L ++ [A.card] := by simp [hL]
  simp only [mergeAssoc, placed, stateOp_mul, LinearMap.comp_apply]
  have e₁ := stateOp_whisk_sum x (u := []) (v := mergeRight L A.card B.card C.card) (U := [])
    (V := [CL ++ [A, B ∪ C] ++ CR, CL ++ [A, B, C] ++ CR]) (fits_nil _)
    (fits_mergeRight A B C hBC) (T := [CL ++ [t] ++ CR]) rfl rfl
    (T' := fun D => [CL ++ [t] ++ CR, CL ++ [D, t \ D] ++ CR, CL ++ [t] ++ CR])
    (fun _ _ => rfl) (fun _ _ => rfl) (stateOp_cup x (R := R) hL htc)
  simp only [List.nil_append, List.cons_append] at e₁
  rw [e₁]
  simp only [map_sum]
  refine Eq.trans (Finset.sum_congr rfl (g := fun D => ite (D = A ∪ B)
      (single (pathOf [CL ++ [A ∪ B ∪ C] ++ CR, CL ++ [A ∪ B, C] ++ CR,
        CL ++ [A, B, C] ++ CR]) (1 : K)) 0) fun D hD => ?_) ?_
  · obtain ⟨hDt, hDc⟩ := Finset.mem_powersetCard.1 hD
    have hE : (t \ D).card = C.card := by
      rw [Finset.card_sdiff_of_subset hDt]
      omega
    have hDE : D ∪ t \ D = t := Finset.union_sdiff_of_subset hDt
    have hu₂ : Fits (mergeWord L (A.card + B.card) C.card)
        [CL ++ [t] ++ CR, CL ++ [D, t \ D] ++ CR] := by
      have h := fits_mergeWord (L := L) (CL := CL) (CR := CR) D (t \ D) hDc hE
      rwa [hDE] at h
    have hs₂ : Fits (splitWord L (A.card + B.card) C.card)
        [CL ++ [D, t \ D] ++ CR, CL ++ [t] ++ CR] := by
      have h := fits_splitWord (L := L) (CL := CL) (CR := CR) D (t \ D) hDc hE
      rwa [hDE] at h
    have hv₂ : Fits (splitWord L (A.card + B.card) C.card ++ mergeRight L A.card B.card C.card)
        [CL ++ [D, t \ D] ++ CR, CL ++ [t] ++ CR, CL ++ [A, B ∪ C] ++ CR,
          CL ++ [A, B, C] ++ CR] :=
      Fits.append (U := [CL ++ [D, t \ D] ++ CR]) hs₂ (fits_mergeRight (CR := CR) A B C hBC)
    have e₂ := stateOp_whisk_sum x (U := [CL ++ [t] ++ CR]) hu₂
      (b := CL ++ [D, t \ D] ++ CR) (V := [CL ++ [t] ++ CR, CL ++ [A, B ∪ C] ++ CR,
        CL ++ [A, B, C] ++ CR]) hv₂ (T := [CL ++ [D, t \ D] ++ CR]) rfl rfl
      (I := D.powersetCard A.card)
      (T' := fun F => [CL ++ [D, t \ D] ++ CR, CL ++ [F, D \ F, t \ D] ++ CR,
        CL ++ [D, t \ D] ++ CR])
      (fun _ _ => rfl) (fun _ _ => rfl)
      (m := pieceCell K L (.cup A.card B.card) (C.card :: R)) (by
        have h := stateOp_cup x (R := C.card :: R) (CR := (t \ D) :: CR) hL hDc
        simpa [List.append_assoc] using h)
    simp only [List.cons_append, List.nil_append] at e₂
    rw [e₂]
    simp only [map_sum]
    refine Eq.trans (Finset.sum_congr rfl (g := fun F => ite (F = A ∧ D \ F = B)
        (single (pathOf [CL ++ [t] ++ CR, CL ++ [D, t \ D] ++ CR,
          CL ++ [A, B, C] ++ CR]) (1 : K)) 0) fun F hF => ?_) ?_
    · obtain ⟨hFD, hFc⟩ := Finset.mem_powersetCard.1 hF
      have hG : (D \ F).card = B.card := by
        rw [Finset.card_sdiff_of_subset hFD]
        omega
      have hFG : Disjoint F (D \ F) := Finset.disjoint_sdiff
      have hFGE : Disjoint (F ∪ D \ F) (t \ D) := by
        rw [Finset.union_sdiff_of_subset hFD]
        exact Finset.disjoint_sdiff
      have hFD' : F ∪ D \ F = D := Finset.union_sdiff_of_subset hFD
      set G := D \ F with hGdef
      set E := t \ D with hEdef
      have hall : F ∪ G ∪ E = t := by rw [hFD', hDE]
      have huL : Fits (mergeLeft L A.card B.card C.card)
          ([CL ++ [t] ++ CR, CL ++ [D, E] ++ CR] ++ [CL ++ [F, G, E] ++ CR]) := by
        have h := fits_mergeLeft (CL := CL) (CR := CR) (L := L) F G E hFG
        rw [hFc, hG, hE, hall, hFD'] at h
        simpa using h
      -- the seam crossing of splits
      have e₃ := stateOp_whisk_single x (u := mergeLeft L A.card B.card C.card)
        (v := mergeRight L A.card B.card C.card) huL (fits_mergeRight (CR := CR) A B C hBC)
        (T := [CL ++ [F, G, E] ++ CR, CL ++ [D, E] ++ CR, CL ++ [t] ++ CR]) rfl rfl
        (T' := [CL ++ [F, G, E] ++ CR, CL ++ [F, G ∪ E] ++ CR, CL ++ [t] ++ CR]) rfl rfl
        (m := pieceCell K L (.assoc A.card B.card C.card) R) (by
          have h := stateOp_assoc x (L := L) (R := R) (CR := CR) hL hFG hFGE
          rw [hFc, hG, hE, hall, hFD'] at h
          exact h)
      simp only [List.cons_append, List.nil_append] at e₃
      rw [e₃]
      -- the first unzip
      have hGE : Disjoint G E := hFGE.mono_left Finset.subset_union_right
      have hF_GE : Disjoint F (G ∪ E) :=
        Finset.disjoint_union_right.2 ⟨hFG, hFGE.mono_left Finset.subset_union_left⟩
      have hu₄ : Fits (mergeLeft L A.card B.card C.card ++ splitWord (L ++ [A.card]) B.card C.card)
          ([CL ++ [t] ++ CR, CL ++ [D, E] ++ CR, CL ++ [F, G, E] ++ CR] ++
            [CL ++ [F, G ∪ E] ++ CR]) := by
        refine Fits.append (U := [CL ++ [t] ++ CR, CL ++ [D, E] ++ CR])
          (a := CL ++ [F, G, E] ++ CR) huL ?_
        have h := fits_splitWord (L := L ++ [A.card]) (CL := CL ++ [F]) (CR := CR) G E hG hE
        simpa [List.append_assoc] using h
      have hv₄ : Fits (mergeWord (L ++ [A.card]) B.card C.card)
          ((CL ++ [A, B ∪ C] ++ CR) :: [CL ++ [A, B, C] ++ CR]) := by
        have h := fits_mergeWord (L := L ++ [A.card]) (CL := CL ++ [A]) (CR := CR) B C rfl rfl
        simpa [List.append_assoc] using h
      have h₄ := stateOp_unzip x (L := L) (R := R) (CR := CR) hL hABC hF_GE hFc
        (by rw [← Finset.union_assoc, hall])
      rw [hBCc, ← ht] at h₄
      by_cases hFA : F = A
      · subst hFA
        rw [if_pos rfl] at h₄
        have hGE' : G ∪ E = B ∪ C := by
          have h := congrArg (· \ F) hall
          rw [ht, Finset.union_assoc F G E] at h
          simpa [Finset.union_sdiff_cancel_left hF_GE, Finset.union_sdiff_cancel_left hABC] using h
        rw [hGE'] at hu₄ h₄ ⊢
        have e₄ := stateOp_whisk_single x hu₄ hv₄
          (T := [CL ++ [F, B ∪ C] ++ CR, CL ++ [t] ++ CR, CL ++ [F, B ∪ C] ++ CR]) rfl rfl
          (T' := [CL ++ [F, B ∪ C] ++ CR]) rfl rfl h₄
        simp only [List.cons_append, List.nil_append] at e₄
        rw [e₄]
        have h₅ := stateOp_unzip x (L := L ++ [F.card]) (R := R) (CR := CR) hLA hBC hGE hG hGE'
        simp only [List.append_assoc, List.cons_append, List.nil_append] at h₅
        by_cases hGB : G = B
        · rw [if_pos hGB] at h₅
          have hEC : E = C := by
            rw [← sdiff_eq_of_union_eq hGE hGE', hGB, Finset.union_sdiff_cancel_left hBC]
          have e₅ := stateOp_whisk_single x (u := mergeLeft L F.card B.card C.card) (v := [])
            (U := [CL ++ [t] ++ CR, CL ++ [D, E] ++ CR]) (V := [])
            (a := CL ++ [F, G, E] ++ CR) (b := CL ++ [F, B, C] ++ CR) huL (fits_nil _)
            (T := [CL ++ [F, G, E] ++ CR, CL ++ [F, B ∪ C] ++ CR, CL ++ [F, B, C] ++ CR]) rfl rfl
            (T' := [CL ++ [F, B, C] ++ CR]) (by simp [hGB, hEC]) rfl (by simpa using h₅)
          simp only [List.cons_append, List.nil_append] at e₅
          rw [e₅, if_pos ⟨rfl, hGB⟩]
        · rw [if_neg hGB] at h₅
          have e₅ := stateOp_whisk_zero x (u := mergeLeft L F.card B.card C.card) (v := [])
            (U := [CL ++ [t] ++ CR, CL ++ [D, E] ++ CR]) (V := [])
            (a := CL ++ [F, G, E] ++ CR) (b := CL ++ [F, B, C] ++ CR) huL (fits_nil _)
            (T := [CL ++ [F, G, E] ++ CR, CL ++ [F, B ∪ C] ++ CR, CL ++ [F, B, C] ++ CR]) rfl rfl
            (by simpa using h₅)
          simp only [List.cons_append, List.nil_append] at e₅
          rw [e₅, if_neg fun h => hGB h.2]
      · rw [if_neg hFA] at h₄
        have e₄ := stateOp_whisk_zero x hu₄ hv₄
          (T := [CL ++ [F, G ∪ E] ++ CR, CL ++ [t] ++ CR, CL ++ [A, B ∪ C] ++ CR]) rfl rfl h₄
        simp only [List.cons_append, List.nil_append] at e₄
        rw [e₄, map_zero, if_neg fun h => hFA h.1]
    by_cases hD' : D = A ∪ B
    · subst hD'
      have hFA : A ∈ (A ∪ B).powersetCard A.card :=
        Finset.mem_powersetCard.2 ⟨Finset.subset_union_left, rfl⟩
      rw [Finset.sum_eq_single_of_mem A hFA fun F _ hF => if_neg fun h => hF h.1,
        if_pos ⟨rfl, Finset.union_sdiff_cancel_left hAB⟩, if_pos rfl,
        show t \ (A ∪ B) = C from sdiff_eq_of_union_eq hC ht', ← ht']
    · rw [Finset.sum_eq_zero fun F hF => if_neg ?_, if_neg hD']
      rintro ⟨rfl, hB⟩
      exact hD' (by rw [← hB, Finset.union_sdiff_of_subset (Finset.mem_powersetCard.1 hF).1])
  rw [Finset.sum_eq_single_of_mem (A ∪ B)
    (Finset.mem_powersetCard.2 ⟨ht' ▸ Finset.subset_union_left, hABc⟩)
    (fun D _ hD => if_neg hD), if_pos rfl]

/-- **The reverse mate along cups and unzips.** -/
theorem stateOp_mergeCoassoc (hAB : Disjoint A B) (hC : Disjoint (A ∪ B) C) :
    stateOp (foamLoc x) (mergeCoassoc K L A.card B.card C.card R)
        (single (pathOf [CL ++ [A ∪ B ∪ C] ++ CR, CL ++ [A ∪ B, C] ++ CR,
          CL ++ [A, B, C] ++ CR]) 1) =
      single (pathOf [CL ++ [A ∪ (B ∪ C)] ++ CR, CL ++ [A, B ∪ C] ++ CR,
        CL ++ [A, B, C] ++ CR]) (1 : K) := by
  have hAC : Disjoint A C := hC.mono_left Finset.subset_union_left
  have hBC : Disjoint B C := hC.mono_left Finset.subset_union_right
  have hABC : Disjoint A (B ∪ C) := Finset.disjoint_union_right.2 ⟨hAB, hAC⟩
  have hBCc := Finset.card_union_of_disjoint hBC
  have hABc := Finset.card_union_of_disjoint hAB
  set t := A ∪ B ∪ C with ht
  have htc : t.card = A.card + (B.card + C.card) := by
    rw [ht, Finset.card_union_of_disjoint hC, hABc, Nat.add_assoc]
  have ht' : A ∪ (B ∪ C) = t := (Finset.union_assoc A B C).symm
  simp only [mergeCoassoc, placed, stateOp_mul, LinearMap.comp_apply]
  have e₁ := stateOp_whisk_sum x (u := []) (v := mergeLeft L A.card B.card C.card) (U := [])
    (V := [CL ++ [A ∪ B, C] ++ CR, CL ++ [A, B, C] ++ CR]) (fits_nil _)
    (fits_mergeLeft A B C hAB) (T := [CL ++ [t] ++ CR]) rfl rfl
    (T' := fun D => [CL ++ [t] ++ CR, CL ++ [D, t \ D] ++ CR, CL ++ [t] ++ CR])
    (fun _ _ => rfl) (fun _ _ => rfl) (stateOp_cup x (R := R) hL htc)
  simp only [List.nil_append, List.cons_append] at e₁
  rw [e₁]
  simp only [map_sum]
  refine Eq.trans (Finset.sum_congr rfl (g := fun D => ite (D = A)
      (single (pathOf [CL ++ [A ∪ (B ∪ C)] ++ CR, CL ++ [A, B ∪ C] ++ CR,
        CL ++ [A, B, C] ++ CR]) (1 : K)) 0) fun D hD => ?_) ?_
  · obtain ⟨hDt, hDc⟩ := Finset.mem_powersetCard.1 hD
    have hE : (t \ D).card = B.card + C.card := by
      rw [Finset.card_sdiff_of_subset hDt]
      omega
    have hDE : D ∪ t \ D = t := Finset.union_sdiff_of_subset hDt
    have hLD : (CL ++ [D]).map Finset.card = L ++ [A.card] := by simp [hL, hDc]
    have hu₂ : Fits (mergeWord L A.card (B.card + C.card))
        [CL ++ [t] ++ CR, CL ++ [D, t \ D] ++ CR] := by
      have h := fits_mergeWord (L := L) (CL := CL) (CR := CR) D (t \ D) hDc hE
      rwa [hDE] at h
    have hs₂ : Fits (splitWord L A.card (B.card + C.card))
        [CL ++ [D, t \ D] ++ CR, CL ++ [t] ++ CR] := by
      have h := fits_splitWord (L := L) (CL := CL) (CR := CR) D (t \ D) hDc hE
      rwa [hDE] at h
    have hv₂ : Fits (splitWord L A.card (B.card + C.card) ++ mergeLeft L A.card B.card C.card)
        [CL ++ [D, t \ D] ++ CR, CL ++ [t] ++ CR, CL ++ [A ∪ B, C] ++ CR,
          CL ++ [A, B, C] ++ CR] :=
      Fits.append (U := [CL ++ [D, t \ D] ++ CR]) hs₂ (fits_mergeLeft (CR := CR) A B C hAB)
    have e₂ := stateOp_whisk_sum x (U := [CL ++ [t] ++ CR]) hu₂
      (b := CL ++ [D, t \ D] ++ CR) (V := [CL ++ [t] ++ CR, CL ++ [A ∪ B, C] ++ CR,
        CL ++ [A, B, C] ++ CR]) hv₂ (T := [CL ++ [D, t \ D] ++ CR]) rfl rfl
      (I := (t \ D).powersetCard B.card)
      (T' := fun G => [CL ++ [D, t \ D] ++ CR, CL ++ [D, G, (t \ D) \ G] ++ CR,
        CL ++ [D, t \ D] ++ CR])
      (fun _ _ => rfl) (fun _ _ => rfl)
      (m := pieceCell K (L ++ [A.card]) (.cup B.card C.card) R) (by
        have h := stateOp_cup x (R := R) (CR := CR) hLD hE
        simpa [List.append_assoc] using h)
    simp only [List.cons_append, List.nil_append] at e₂
    rw [e₂]
    simp only [map_sum]
    refine Eq.trans (Finset.sum_congr rfl (g := fun G => ite (D = A ∧ G = B)
        (single (pathOf [CL ++ [t] ++ CR, CL ++ [D, t \ D] ++ CR,
          CL ++ [A, B, C] ++ CR]) (1 : K)) 0) fun G hG => ?_) ?_
    · obtain ⟨hGE, hGc⟩ := Finset.mem_powersetCard.1 hG
      have hH : ((t \ D) \ G).card = C.card := by
        rw [Finset.card_sdiff_of_subset hGE]
        omega
      have hGH : Disjoint G ((t \ D) \ G) := Finset.disjoint_sdiff
      have hEe : G ∪ (t \ D) \ G = t \ D := Finset.union_sdiff_of_subset hGE
      have hDG : Disjoint D G := Finset.disjoint_sdiff.mono_right hGE
      have hDH : Disjoint D ((t \ D) \ G) := Finset.disjoint_sdiff.mono_right Finset.sdiff_subset
      set H := (t \ D) \ G with hHdef
      set E := t \ D with hEdef
      have hDGH : Disjoint (D ∪ G) H := Finset.disjoint_union_left.2 ⟨hDH, hGH⟩
      have hall : D ∪ G ∪ H = t := by rw [Finset.union_assoc, hEe, hDE]
      have hall' : D ∪ (G ∪ H) = t := by rw [hEe, hDE]
      have huR : Fits (mergeRight L A.card B.card C.card)
          ([CL ++ [t] ++ CR, CL ++ [D, E] ++ CR] ++ [CL ++ [D, G, H] ++ CR]) := by
        have h := fits_mergeRight (L := L) (CL := CL) (CR := CR) D G H hGH
        rw [hDc, hGc, hH, hall', hEe] at h
        simpa using h
      have e₃ := stateOp_whisk_single x (u := mergeRight L A.card B.card C.card)
        (v := mergeLeft L A.card B.card C.card) huR (fits_mergeLeft (CR := CR) A B C hAB)
        (T := [CL ++ [D, G, H] ++ CR, CL ++ [D, E] ++ CR, CL ++ [t] ++ CR]) rfl rfl
        (T' := [CL ++ [D, G, H] ++ CR, CL ++ [D ∪ G, H] ++ CR, CL ++ [t] ++ CR]) rfl rfl
        (m := pieceCell K L (.coassoc A.card B.card C.card) R) (by
          have h := stateOp_coassoc x (L := L) (R := R) (CR := CR) hL hDG hDGH
          rw [hDc, hGc, hH, hall, hEe] at h
          exact h)
      simp only [List.cons_append, List.nil_append] at e₃
      rw [e₃]
      have hu₄ : Fits (mergeRight L A.card B.card C.card ++ splitWord L A.card B.card)
          ([CL ++ [t] ++ CR, CL ++ [D, E] ++ CR, CL ++ [D, G, H] ++ CR] ++
            [CL ++ [D ∪ G, H] ++ CR]) := by
        refine Fits.append (U := [CL ++ [t] ++ CR, CL ++ [D, E] ++ CR])
          (a := CL ++ [D, G, H] ++ CR) huR ?_
        have h := fits_splitWord (L := L) (CL := CL) (CR := H :: CR) D G hDc hGc
        simpa [List.append_assoc] using h
      have hv₄ : Fits (mergeWord L A.card B.card)
          ((CL ++ [A ∪ B, C] ++ CR) :: [CL ++ [A, B, C] ++ CR]) := by
        have h := fits_mergeWord (L := L) (CL := CL) (CR := C :: CR) A B rfl rfl
        simpa [List.append_assoc] using h
      have hDGc : (D ∪ G).card = (A ∪ B).card := by
        rw [Finset.card_union_of_disjoint hDG, hABc, hDc, hGc]
      have h₄ := stateOp_unzip x (L := L) (R := R) (CR := CR) hL hC hDGH hDGc hall
      rw [hABc] at h₄
      by_cases hDG' : D ∪ G = A ∪ B
      · rw [if_pos hDG'] at h₄
        have hHC : H = C := by
          rw [← sdiff_eq_of_union_eq hDGH hall, hDG', sdiff_eq_of_union_eq hC rfl]
        rw [hDG', hHC] at hu₄ h₄ ⊢
        have e₄ := stateOp_whisk_single x hu₄ hv₄
          (T := [CL ++ [A ∪ B, C] ++ CR, CL ++ [t] ++ CR, CL ++ [A ∪ B, C] ++ CR]) rfl rfl
          (T' := [CL ++ [A ∪ B, C] ++ CR]) rfl rfl h₄
        simp only [List.cons_append, List.nil_append] at e₄
        rw [e₄]
        have h₅ := stateOp_unzip x (L := L) (R := C.card :: R) (CR := C :: CR) hL hAB hDG hDc hDG'
        by_cases hDA : D = A
        · rw [if_pos hDA] at h₅
          have hGB : G = B := by
            rw [← sdiff_eq_of_union_eq hDG hDG', hDA, Finset.union_sdiff_cancel_left hAB]
          rw [hHC] at huR
          have e₅ := stateOp_whisk_single x (u := mergeRight L A.card B.card C.card) (v := [])
            (U := [CL ++ [t] ++ CR, CL ++ [D, E] ++ CR]) (V := [])
            (a := CL ++ [D, G, C] ++ CR) (b := CL ++ [A, B, C] ++ CR) huR (fits_nil _)
            (T := [CL ++ [D, G, C] ++ CR, CL ++ [A ∪ B, C] ++ CR, CL ++ [A, B, C] ++ CR]) rfl rfl
            (T' := [CL ++ [A, B, C] ++ CR]) (by simp [hDA, hGB]) rfl
            (m := pieceCell K L (.unzip A.card B.card) (C.card :: R)) (by simpa using h₅)
          simp only [List.cons_append, List.nil_append] at e₅
          rw [e₅, if_pos ⟨hDA, hGB⟩]
        · rw [if_neg hDA] at h₅
          rw [hHC] at huR
          have e₅ := stateOp_whisk_zero x (u := mergeRight L A.card B.card C.card) (v := [])
            (U := [CL ++ [t] ++ CR, CL ++ [D, E] ++ CR]) (V := [])
            (a := CL ++ [D, G, C] ++ CR) (b := CL ++ [A, B, C] ++ CR) huR (fits_nil _)
            (T := [CL ++ [D, G, C] ++ CR, CL ++ [A ∪ B, C] ++ CR, CL ++ [A, B, C] ++ CR]) rfl rfl
            (m := pieceCell K L (.unzip A.card B.card) (C.card :: R)) (by simpa using h₅)
          simp only [List.cons_append, List.nil_append] at e₅
          rw [e₅, if_neg fun h => hDA h.1]
      · rw [if_neg hDG'] at h₄
        have e₄ := stateOp_whisk_zero x hu₄ hv₄
          (T := [CL ++ [D ∪ G, H] ++ CR, CL ++ [t] ++ CR, CL ++ [A ∪ B, C] ++ CR]) rfl rfl h₄
        simp only [List.cons_append, List.nil_append] at e₄
        rw [e₄, map_zero, if_neg fun h => hDG' (by rw [h.1, h.2])]
    by_cases hD' : D = A
    · subst hD'
      have hE' : t \ D = B ∪ C := sdiff_eq_of_union_eq hABC ht'
      have hB : B ∈ (t \ D).powersetCard B.card :=
        Finset.mem_powersetCard.2 ⟨hE' ▸ Finset.subset_union_left, rfl⟩
      rw [Finset.sum_eq_single_of_mem B hB fun G _ hG => if_neg fun h => hG h.2,
        if_pos ⟨rfl, rfl⟩, if_pos rfl, hE', ← ht']
    · rw [Finset.sum_eq_zero fun G _ => if_neg fun h => hD' h.1, if_neg hD']
  rw [Finset.sum_eq_single_of_mem A
    (Finset.mem_powersetCard.2 ⟨ht' ▸ Finset.subset_union_left, rfl⟩)
    (fun D _ hD => if_neg hD), if_pos rfl]

/-- **The mate along zips and caps.** -/
theorem stateOp_mergeAssocAlt (hx : Function.Injective x) (hAB : Disjoint A B)
    (hC : Disjoint (A ∪ B) C) :
    stateOp (foamLoc x) (mergeAssocAlt K L A.card B.card C.card R)
        (single (pathOf [CL ++ [A ∪ (B ∪ C)] ++ CR, CL ++ [A, B ∪ C] ++ CR,
          CL ++ [A, B, C] ++ CR]) 1) =
      single (pathOf [CL ++ [A ∪ B ∪ C] ++ CR, CL ++ [A ∪ B, C] ++ CR,
        CL ++ [A, B, C] ++ CR]) (1 : K) := by
  have hAC : Disjoint A C := hC.mono_left Finset.subset_union_left
  have hBC : Disjoint B C := hC.mono_left Finset.subset_union_right
  have hABC : Disjoint A (B ∪ C) := Finset.disjoint_union_right.2 ⟨hAB, hAC⟩
  have hBCc := Finset.card_union_of_disjoint hBC
  have hABc := Finset.card_union_of_disjoint hAB
  set t := A ∪ (B ∪ C) with ht
  have ht' : A ∪ B ∪ C = t := Finset.union_assoc A B C
  have hLA : (CL ++ [A]).map Finset.card = L ++ [A.card] := by simp [hL]
  rw [ht']
  simp only [mergeAssocAlt, placed, stateOp_mul, LinearMap.comp_apply]
  have huR := fits_mergeRight (L := L) (CL := CL) (CR := CR) A B C hBC
  have hvL := fits_mergeLeft (L := L) (CL := CL) (CR := CR) A B C hAB
  rw [ht'] at hvL
  have e₁ := stateOp_whisk_smul x (u := mergeRight L A.card B.card C.card) (v := [])
    (U := [CL ++ [t] ++ CR, CL ++ [A, B ∪ C] ++ CR]) (V := []) huR (fits_nil _)
    (T := [CL ++ [A, B, C] ++ CR]) rfl rfl
    (T' := [CL ++ [A, B, C] ++ CR, CL ++ [A ∪ B, C] ++ CR, CL ++ [A, B, C] ++ CR]) rfl rfl
    (m := pieceCell K L (.zip A.card B.card) (C.card :: R)) (by
      have h := stateOp_zip x (L := L) (R := C.card :: R) (CR := C :: CR) hL (A := A) (B := B)
      simpa [List.append_assoc] using h)
  simp only [List.nil_append, List.cons_append] at e₁
  rw [e₁]
  simp only [map_smul]
  have hu₂ : Fits (mergeRight L A.card B.card C.card ++ splitWord L A.card B.card)
      ([CL ++ [t] ++ CR, CL ++ [A, B ∪ C] ++ CR, CL ++ [A, B, C] ++ CR] ++
        [CL ++ [A ∪ B, C] ++ CR]) := by
    refine Fits.append (U := [CL ++ [t] ++ CR, CL ++ [A, B ∪ C] ++ CR])
      (a := CL ++ [A, B, C] ++ CR) huR ?_
    have h := fits_splitWord (L := L) (CL := CL) (CR := C :: CR) A B rfl rfl
    simpa [List.append_assoc] using h
  have hv₂ : Fits (mergeWord L A.card B.card)
      ((CL ++ [A ∪ B, C] ++ CR) :: [CL ++ [A, B, C] ++ CR]) := by
    have h := fits_mergeWord (L := L) (CL := CL) (CR := C :: CR) A B rfl rfl
    simpa [List.append_assoc] using h
  have h₂ := stateOp_zip x (L := L) (R := R) (CR := CR) hL (A := A ∪ B) (B := C)
  rw [hABc, ht'] at h₂
  have e₂ := stateOp_whisk_smul x hu₂ hv₂ (T := [CL ++ [A ∪ B, C] ++ CR]) rfl rfl
    (T' := [CL ++ [A ∪ B, C] ++ CR, CL ++ [t] ++ CR, CL ++ [A ∪ B, C] ++ CR]) rfl rfl h₂
  simp only [List.nil_append, List.cons_append] at e₂
  rw [e₂]
  simp only [map_smul]
  have h₃ := stateOp_assoc x (L := L) (R := R) (CR := CR) hL hAB hC
  rw [ht'] at h₃
  have e₃ := stateOp_whisk_single x (u := mergeRight L A.card B.card C.card)
    (v := mergeLeft L A.card B.card C.card)
    (U := [CL ++ [t] ++ CR, CL ++ [A, B ∪ C] ++ CR]) huR
    (V := [CL ++ [A ∪ B, C] ++ CR, CL ++ [A, B, C] ++ CR]) hvL
    (T := [CL ++ [A, B, C] ++ CR, CL ++ [A ∪ B, C] ++ CR, CL ++ [t] ++ CR]) rfl rfl
    (T' := [CL ++ [A, B, C] ++ CR, CL ++ [A, B ∪ C] ++ CR, CL ++ [t] ++ CR]) rfl rfl h₃
  simp only [List.nil_append, List.cons_append] at e₃
  rw [e₃]
  have hu₄ : Fits (mergeWord L A.card (B.card + C.card))
      ([CL ++ [t] ++ CR] ++ [CL ++ [A, B ∪ C] ++ CR]) :=
    fits_mergeWord A (B ∪ C) rfl hBCc
  have hv₄ : Fits (splitWord L A.card (B.card + C.card) ++ mergeLeft L A.card B.card C.card)
      ((CL ++ [A, B ∪ C] ++ CR) :: [CL ++ [t] ++ CR, CL ++ [A ∪ B, C] ++ CR,
        CL ++ [A, B, C] ++ CR]) :=
    Fits.append (U := [CL ++ [A, B ∪ C] ++ CR]) (fits_splitWord A (B ∪ C) rfl hBCc) hvL
  have e₄ := stateOp_whisk_smul x hu₄ hv₄
    (T := [CL ++ [A, B ∪ C] ++ CR, CL ++ [A, B, C] ++ CR, CL ++ [A, B ∪ C] ++ CR]) rfl rfl
    (T' := [CL ++ [A, B ∪ C] ++ CR]) rfl rfl
    (m := pieceCell K (L ++ [A.card]) (.cap B.card C.card) R) (by
      have h := stateOp_cap x (L := L ++ [A.card]) (R := R) (CR := CR) hLA hBC
      simpa [List.append_assoc] using h)
  simp only [List.nil_append, List.cons_append] at e₄
  rw [e₄]
  simp only [map_smul]
  have h₅ := stateOp_cap x (L := L) (R := R) (CR := CR) hL hABC
  rw [hBCc] at h₅
  have e₅ := stateOp_whisk_smul x (u := []) (v := mergeLeft L A.card B.card C.card) (U := [])
    (V := [CL ++ [A ∪ B, C] ++ CR, CL ++ [A, B, C] ++ CR]) (fits_nil _) hvL
    (T := [CL ++ [t] ++ CR, CL ++ [A, B ∪ C] ++ CR, CL ++ [t] ++ CR]) rfl rfl
    (T' := [CL ++ [t] ++ CR]) rfl rfl h₅
  simp only [List.nil_append, List.cons_append] at e₅
  rw [e₅]
  simp only [smul_smul]
  rw [discriminant_union_left x hBC, discriminant_union_right x hAB]
  have := discriminant_ne_zero x hx hAB.symm
  have := discriminant_ne_zero x hx hAC.symm
  have := discriminant_ne_zero x hx hBC.symm
  refine Eq.trans (congrArg (· • _) ?_) (one_smul K _)
  field_simp

/-- **The reverse mate along zips and caps.** -/
theorem stateOp_mergeCoassocAlt (hx : Function.Injective x) (hAB : Disjoint A B)
    (hC : Disjoint (A ∪ B) C) :
    stateOp (foamLoc x) (mergeCoassocAlt K L A.card B.card C.card R)
        (single (pathOf [CL ++ [A ∪ B ∪ C] ++ CR, CL ++ [A ∪ B, C] ++ CR,
          CL ++ [A, B, C] ++ CR]) 1) =
      single (pathOf [CL ++ [A ∪ (B ∪ C)] ++ CR, CL ++ [A, B ∪ C] ++ CR,
        CL ++ [A, B, C] ++ CR]) (1 : K) := by
  have hAC : Disjoint A C := hC.mono_left Finset.subset_union_left
  have hBC : Disjoint B C := hC.mono_left Finset.subset_union_right
  have hABC : Disjoint A (B ∪ C) := Finset.disjoint_union_right.2 ⟨hAB, hAC⟩
  have hBCc := Finset.card_union_of_disjoint hBC
  have hABc := Finset.card_union_of_disjoint hAB
  set t := A ∪ (B ∪ C) with ht
  have ht' : A ∪ B ∪ C = t := Finset.union_assoc A B C
  have hLA : (CL ++ [A]).map Finset.card = L ++ [A.card] := by simp [hL]
  rw [ht']
  simp only [mergeCoassocAlt, placed, stateOp_mul, LinearMap.comp_apply]
  have huL := fits_mergeLeft (L := L) (CL := CL) (CR := CR) A B C hAB
  have hvR := fits_mergeRight (L := L) (CL := CL) (CR := CR) A B C hBC
  rw [ht'] at huL
  have e₁ := stateOp_whisk_smul x (u := mergeLeft L A.card B.card C.card) (v := [])
    (U := [CL ++ [t] ++ CR, CL ++ [A ∪ B, C] ++ CR]) (V := []) huL (fits_nil _)
    (T := [CL ++ [A, B, C] ++ CR]) rfl rfl
    (T' := [CL ++ [A, B, C] ++ CR, CL ++ [A, B ∪ C] ++ CR, CL ++ [A, B, C] ++ CR]) rfl rfl
    (m := pieceCell K (L ++ [A.card]) (.zip B.card C.card) R) (by
      have h := stateOp_zip x (L := L ++ [A.card]) (R := R) (CR := CR) hLA (A := B) (B := C)
      simpa [List.append_assoc] using h)
  simp only [List.nil_append, List.cons_append] at e₁
  rw [e₁]
  simp only [map_smul]
  have hu₂ : Fits (mergeLeft L A.card B.card C.card ++ splitWord (L ++ [A.card]) B.card C.card)
      ([CL ++ [t] ++ CR, CL ++ [A ∪ B, C] ++ CR, CL ++ [A, B, C] ++ CR] ++
        [CL ++ [A, B ∪ C] ++ CR]) := by
    refine Fits.append (U := [CL ++ [t] ++ CR, CL ++ [A ∪ B, C] ++ CR])
      (a := CL ++ [A, B, C] ++ CR) huL ?_
    have h := fits_splitWord (L := L ++ [A.card]) (CL := CL ++ [A]) (CR := CR) B C rfl rfl
    simpa [List.append_assoc] using h
  have hv₂ : Fits (mergeWord (L ++ [A.card]) B.card C.card)
      ((CL ++ [A, B ∪ C] ++ CR) :: [CL ++ [A, B, C] ++ CR]) := by
    have h := fits_mergeWord (L := L ++ [A.card]) (CL := CL ++ [A]) (CR := CR) B C rfl rfl
    simpa [List.append_assoc] using h
  have h₂ := stateOp_zip x (L := L) (R := R) (CR := CR) hL (A := A) (B := B ∪ C)
  rw [hBCc] at h₂
  have e₂ := stateOp_whisk_smul x hu₂ hv₂ (T := [CL ++ [A, B ∪ C] ++ CR]) rfl rfl
    (T' := [CL ++ [A, B ∪ C] ++ CR, CL ++ [t] ++ CR, CL ++ [A, B ∪ C] ++ CR]) rfl rfl h₂
  simp only [List.nil_append, List.cons_append] at e₂
  rw [e₂]
  simp only [map_smul]
  have h₃ := stateOp_coassoc x (L := L) (R := R) (CR := CR) hL hAB hC
  rw [ht'] at h₃
  have e₃ := stateOp_whisk_single x (u := mergeLeft L A.card B.card C.card)
    (v := mergeRight L A.card B.card C.card)
    (U := [CL ++ [t] ++ CR, CL ++ [A ∪ B, C] ++ CR]) huL
    (V := [CL ++ [A, B ∪ C] ++ CR, CL ++ [A, B, C] ++ CR]) hvR
    (T := [CL ++ [A, B, C] ++ CR, CL ++ [A, B ∪ C] ++ CR, CL ++ [t] ++ CR]) rfl rfl
    (T' := [CL ++ [A, B, C] ++ CR, CL ++ [A ∪ B, C] ++ CR, CL ++ [t] ++ CR]) rfl rfl h₃
  simp only [List.nil_append, List.cons_append] at e₃
  rw [e₃]
  have hu₄ : Fits (mergeWord L (A.card + B.card) C.card)
      ([CL ++ [t] ++ CR] ++ [CL ++ [A ∪ B, C] ++ CR]) := by
    have h := fits_mergeWord (L := L) (CL := CL) (CR := CR) (A ∪ B) C hABc rfl
    rw [ht'] at h
    exact h
  have hv₄ : Fits (splitWord L (A.card + B.card) C.card ++ mergeRight L A.card B.card C.card)
      ((CL ++ [A ∪ B, C] ++ CR) :: [CL ++ [t] ++ CR, CL ++ [A, B ∪ C] ++ CR,
        CL ++ [A, B, C] ++ CR]) := by
    refine Fits.append (U := [CL ++ [A ∪ B, C] ++ CR]) (a := CL ++ [t] ++ CR) ?_ hvR
    have h := fits_splitWord (L := L) (CL := CL) (CR := CR) (A ∪ B) C hABc rfl
    rw [ht'] at h
    exact h
  have e₄ := stateOp_whisk_smul x hu₄ hv₄
    (T := [CL ++ [A ∪ B, C] ++ CR, CL ++ [A, B, C] ++ CR, CL ++ [A ∪ B, C] ++ CR]) rfl rfl
    (T' := [CL ++ [A ∪ B, C] ++ CR]) rfl rfl
    (m := pieceCell K L (.cap A.card B.card) (C.card :: R)) (by
      have h := stateOp_cap x (L := L) (R := C.card :: R) (CR := C :: CR) hL hAB
      simpa [List.append_assoc] using h)
  simp only [List.nil_append, List.cons_append] at e₄
  rw [e₄]
  simp only [map_smul]
  have h₅ := stateOp_cap x (L := L) (R := R) (CR := CR) hL hC
  rw [hABc, ht'] at h₅
  have e₅ := stateOp_whisk_smul x (u := []) (v := mergeRight L A.card B.card C.card) (U := [])
    (V := [CL ++ [A, B ∪ C] ++ CR, CL ++ [A, B, C] ++ CR]) (fits_nil _) hvR
    (T := [CL ++ [t] ++ CR, CL ++ [A ∪ B, C] ++ CR, CL ++ [t] ++ CR]) rfl rfl
    (T' := [CL ++ [t] ++ CR]) rfl rfl h₅
  simp only [List.nil_append, List.cons_append] at e₅
  rw [e₅]
  simp only [smul_smul]
  rw [discriminant_union_left x hBC, discriminant_union_right x hAB]
  have := discriminant_ne_zero x hx hAB.symm
  have := discriminant_ne_zero x hx hAC.symm
  have := discriminant_ne_zero x hx hBC.symm
  refine Eq.trans (congrArg (· • _) ?_) (one_smul K _)
  field_simp

end FoamCat.SymModel
