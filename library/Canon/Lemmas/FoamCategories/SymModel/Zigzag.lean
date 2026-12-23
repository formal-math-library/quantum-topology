/-
The zigzags of seams and of exchanges hold in the colouring model.
-/
import Canon.Lemmas.FoamCategories.SymModel.ColouredWord
import Canon.Lemmas.FoamCategories.SymModel.Interchange

/-!
# Cancelling critical points

* `FoamCat.SymModel.stateOp_mergeZigzag`, `FoamCat.SymModel.stateOp_splitZigzag`: a cup against
  an unzip and a zip against a cap.
* `FoamCat.SymModel.stateOp_interchange_inverse`: the two exchanges of heights are inverse.
-/

namespace FoamCat.SymModel

open PresentedBicategory Finsupp

variable {n : ℕ} {K : Type*} [Field K] {x : Fin n → K} {L R : List ℕ} {a b : ℕ}
  {c c' : List (Finset (Fin n))} {s : List (List (Finset (Fin n)))} {ρ : FoamCell K}

/-- **The zigzags at a merge.** -/
theorem stateOp_mergeZigzag (hx : Function.Injective x)
    (hρ : ρ = placed K [] L (.cup a b) R (mergeWord L a b) *
          placed K (mergeWord L a b) L (.unzip a b) R [] - 1 ∨
      ρ = placed K (mergeWord L a b) L (.zip a b) R [] *
          placed K [] L (.cap a b) R (mergeWord L a b) - 1)
    (hc : webOk (some (eraseZeros (L ++ [a, b] ++ R))) c)
    (hs : IsPath (succStep webSucc) (mergeWord L a b) c c' s) :
    stateOp (foamLoc x) ρ (single s 1) = 0 := by
  obtain ⟨CL, CM, CR, hL, hM, -, rfl⟩ := exists_of_webOk hc
  obtain ⟨A, B, rfl, rfl, rfl⟩ := exists_of_map_card_pair hM
  obtain ⟨hAB, -, rfl⟩ := (isPath_mergeWord L hL A B _ _).1 hs
  have hw : Fits (mergeWord L A.card B.card) [CL ++ [A ∪ B] ++ CR, CL ++ [A, B] ++ CR] :=
    fits_mergeWord A B rfl rfl
  rcases hρ with rfl | rfl <;>
    simp only [map_sub, LinearMap.sub_apply, stateOp_one, LinearMap.id_apply, placed, stateOp_mul,
      LinearMap.comp_apply, sub_eq_zero]
  · have hS := Finset.card_union_of_disjoint hAB
    have e₁ := stateOp_whisk_sum x (u := []) (U := []) (V := [CL ++ [A, B] ++ CR]) (fits_nil _) hw
      (T := [CL ++ [A ∪ B] ++ CR]) rfl rfl (I := (A ∪ B).powersetCard A.card)
      (T' := fun F => [CL ++ [A ∪ B] ++ CR, CL ++ [F, (A ∪ B) \ F] ++ CR, CL ++ [A ∪ B] ++ CR])
      (fun _ _ => rfl) (fun _ _ => rfl) (stateOp_cup x (R := R) hL hS)
    simp only [List.cons_append, List.nil_append] at e₁
    rw [e₁, map_sum, Finset.sum_eq_single_of_mem A
      (Finset.mem_powersetCard.2 ⟨Finset.subset_union_left, rfl⟩)]
    · rw [Finset.union_sdiff_cancel_left hAB]
      have h := stateOp_unzip x (R := R) (CR := CR) hL hAB hAB rfl rfl
      rw [if_pos rfl] at h
      have e₂ := stateOp_whisk_single x (v := []) (U := [CL ++ [A ∪ B] ++ CR]) (V := [])
        (b := CL ++ [A, B] ++ CR) hw (fits_nil _)
        (T := [CL ++ [A, B] ++ CR, CL ++ [A ∪ B] ++ CR, CL ++ [A, B] ++ CR]) rfl rfl
        (T' := [CL ++ [A, B] ++ CR]) rfl rfl h
      simp only [List.cons_append, List.nil_append] at e₂
      rw [e₂]
    · intro F hF hne
      obtain ⟨hFS, hFc⟩ := Finset.mem_powersetCard.1 hF
      have h := stateOp_unzip x (R := R) (CR := CR) hL hAB
        (Finset.disjoint_sdiff (s := F) (t := A ∪ B)) hFc (Finset.union_sdiff_of_subset hFS)
      rw [if_neg hne] at h
      have hu : Fits (mergeWord L A.card B.card)
          ([CL ++ [A ∪ B] ++ CR] ++ [CL ++ [F, (A ∪ B) \ F] ++ CR]) := by
        have hc : ((A ∪ B) \ F).card = B.card := by
          rw [Finset.card_sdiff_of_subset hFS]
          omega
        have h := fits_mergeWord (L := L) (CL := CL) (CR := CR) F ((A ∪ B) \ F) hFc hc
        rwa [Finset.union_sdiff_of_subset hFS] at h
      have e₂ := stateOp_whisk_zero x (v := []) (V := []) (b := CL ++ [A, B] ++ CR) hu (fits_nil _)
        (T := [CL ++ [F, (A ∪ B) \ F] ++ CR, CL ++ [A ∪ B] ++ CR, CL ++ [A, B] ++ CR]) rfl rfl h
      simp only [List.cons_append, List.nil_append] at e₂
      rw [e₂]
  · have e₁ := stateOp_whisk_smul x (v := []) (U := [CL ++ [A ∪ B] ++ CR]) (V := []) hw
      (fits_nil _) (T := [CL ++ [A, B] ++ CR]) rfl rfl
      (T' := [CL ++ [A, B] ++ CR, CL ++ [A ∪ B] ++ CR, CL ++ [A, B] ++ CR]) rfl rfl
      (stateOp_zip x (R := R) hL)
    simp only [List.cons_append, List.nil_append] at e₁
    rw [e₁, map_smul]
    have e₂ := stateOp_whisk_smul x (u := []) (U := []) (V := [CL ++ [A, B] ++ CR]) (fits_nil _) hw
      (T := [CL ++ [A ∪ B] ++ CR, CL ++ [A, B] ++ CR, CL ++ [A ∪ B] ++ CR]) rfl rfl
      (T' := [CL ++ [A ∪ B] ++ CR]) rfl rfl (stateOp_cap x (R := R) hL hAB)
    simp only [List.cons_append, List.nil_append] at e₂
    rw [e₂, smul_smul, mul_inv_cancel₀ (discriminant_ne_zero x hx hAB.symm), one_smul]

/-- **The zigzags at a split.** -/
theorem stateOp_splitZigzag (hx : Function.Injective x)
    (hρ : ρ = placed K (splitWord L a b) L (.cup a b) R [] *
          placed K [] L (.unzip a b) R (splitWord L a b) - 1 ∨
      ρ = placed K [] L (.zip a b) R (splitWord L a b) *
          placed K (splitWord L a b) L (.cap a b) R [] - 1)
    (hc : webOk (some (eraseZeros (L ++ [a + b] ++ R))) c)
    (hs : IsPath (succStep webSucc) (splitWord L a b) c c' s) :
    stateOp (foamLoc x) ρ (single s 1) = 0 := by
  obtain ⟨CL, CM, CR, hL, hM, -, rfl⟩ := exists_of_webOk hc
  obtain ⟨S, rfl, hS⟩ := exists_of_map_card_singleton hM
  obtain ⟨A, hA, -, rfl⟩ := (isPath_splitWord L hL hS _ _).1 hs
  obtain ⟨hAS, hAc⟩ := Finset.mem_powersetCard.1 hA
  obtain ⟨B, hAB, rfl⟩ : ∃ B, Disjoint A B ∧ A ∪ B = S :=
    ⟨S \ A, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hAS⟩
  have hB : B.card = b := by
    rw [Finset.card_union_of_disjoint hAB] at hS
    omega
  subst hAc hB
  rw [Finset.union_sdiff_cancel_left hAB]
  have hw : Fits (splitWord L A.card B.card) [CL ++ [A, B] ++ CR, CL ++ [A ∪ B] ++ CR] :=
    fits_splitWord A B rfl rfl
  rcases hρ with rfl | rfl <;>
    simp only [map_sub, LinearMap.sub_apply, stateOp_one, LinearMap.id_apply, placed, stateOp_mul,
      LinearMap.comp_apply, sub_eq_zero]
  · have e₁ := stateOp_whisk_sum x (v := []) (U := [CL ++ [A, B] ++ CR]) (V := []) hw (fits_nil _)
      (T := [CL ++ [A ∪ B] ++ CR]) rfl rfl (I := (A ∪ B).powersetCard A.card)
      (T' := fun F => [CL ++ [A ∪ B] ++ CR, CL ++ [F, (A ∪ B) \ F] ++ CR, CL ++ [A ∪ B] ++ CR])
      (fun _ _ => rfl) (fun _ _ => rfl) (stateOp_cup x (R := R) hL hS)
    simp only [List.cons_append, List.nil_append] at e₁
    rw [e₁, map_sum, Finset.sum_eq_single_of_mem A
      (Finset.mem_powersetCard.2 ⟨Finset.subset_union_left, rfl⟩)]
    · rw [Finset.union_sdiff_cancel_left hAB]
      have h := stateOp_unzip x (R := R) (CR := CR) hL hAB hAB rfl rfl
      rw [if_pos rfl] at h
      have e₂ := stateOp_whisk_single x (u := []) (U := []) (V := [CL ++ [A ∪ B] ++ CR])
        (fits_nil _) hw
        (T := [CL ++ [A, B] ++ CR, CL ++ [A ∪ B] ++ CR, CL ++ [A, B] ++ CR]) rfl rfl
        (T' := [CL ++ [A, B] ++ CR]) rfl rfl h
      simp only [List.cons_append, List.nil_append] at e₂
      rw [e₂]
    · intro F hF hne
      obtain ⟨hFS, hFc⟩ := Finset.mem_powersetCard.1 hF
      have hFu : F ∪ (A ∪ B) \ F = A ∪ B := Finset.union_sdiff_of_subset hFS
      have hc : ((A ∪ B) \ F).card = B.card := by
        rw [Finset.card_sdiff_of_subset hFS]
        omega
      have h := stateOp_unzip x (R := R) (CR := CR) hL
        (Finset.disjoint_sdiff (s := F) (t := A ∪ B)) hAB hFc.symm hFu.symm
      rw [if_neg (Ne.symm hne), hFc, hc, hFu] at h
      have hv : Fits (splitWord L A.card B.card)
          ((CL ++ [F, (A ∪ B) \ F] ++ CR) :: [CL ++ [A ∪ B] ++ CR]) := by
        have h := fits_splitWord (L := L) (CL := CL) (CR := CR) F ((A ∪ B) \ F) hFc hc
        rwa [hFu] at h
      have e₂ := stateOp_whisk_zero x (u := []) (U := []) (a := CL ++ [A, B] ++ CR) (fits_nil _) hv
        (T := [CL ++ [A, B] ++ CR, CL ++ [A ∪ B] ++ CR, CL ++ [F, (A ∪ B) \ F] ++ CR]) rfl rfl h
      simp only [List.cons_append, List.nil_append] at e₂
      rw [e₂]
  · have e₁ := stateOp_whisk_smul x (u := []) (U := []) (V := [CL ++ [A ∪ B] ++ CR]) (fits_nil _)
      hw (T := [CL ++ [A, B] ++ CR]) rfl rfl
      (T' := [CL ++ [A, B] ++ CR, CL ++ [A ∪ B] ++ CR, CL ++ [A, B] ++ CR]) rfl rfl
      (stateOp_zip x (R := R) hL)
    simp only [List.cons_append, List.nil_append] at e₁
    rw [e₁, map_smul]
    have e₂ := stateOp_whisk_smul x (v := []) (U := [CL ++ [A, B] ++ CR]) (V := []) hw (fits_nil _)
      (T := [CL ++ [A ∪ B] ++ CR, CL ++ [A, B] ++ CR, CL ++ [A ∪ B] ++ CR]) rfl rfl
      (T' := [CL ++ [A ∪ B] ++ CR]) rfl rfl (stateOp_cap x (R := R) hL hAB)
    simp only [List.cons_append, List.nil_append] at e₂
    rw [e₂, smul_smul, mul_inv_cancel₀ (discriminant_ne_zero x hx hAB.symm), one_smul]

/-- A colouring of five consecutive lists of labels. -/
theorem exists_of_map_card_five {c : List (Finset (Fin n))} {l₁ l₂ l₃ l₄ l₅ : List ℕ}
    (h : c.map Finset.card = l₁ ++ (l₂ ++ l₃ ++ l₄) ++ l₅) :
    ∃ C₁ C₂ C₃ C₄ C₅, c = C₁ ++ (C₂ ++ C₃ ++ C₄) ++ C₅ ∧ C₁.map Finset.card = l₁ ∧
      C₂.map Finset.card = l₂ ∧ C₃.map Finset.card = l₃ ∧ C₄.map Finset.card = l₄ ∧
      C₅.map Finset.card = l₅ := by
  obtain ⟨d, C₅, rfl, h', h₅⟩ := List.map_eq_append_iff.1 h
  obtain ⟨C₁, e, rfl, h₁, h''⟩ := List.map_eq_append_iff.1 h'
  obtain ⟨f, C₄, rfl, h''', h₄⟩ := List.map_eq_append_iff.1 h''
  obtain ⟨C₂, C₃, rfl, h₂, h₃⟩ := List.map_eq_append_iff.1 h'''
  exact ⟨C₁, C₂, C₃, C₄, C₅, rfl, h₁, h₂, h₃, h₄, h₅⟩

/-- **The two exchanges of heights are inverse.** -/
theorem stateOp_interchange_inverse {u v : Vertex} {M : List ℕ} {w : List WebStep}
    (hρ : w = (⟨L, .interchange u M v, R⟩ : FoamGen).dom ∧
        ρ = FreeAlgebra.ι K ([], (⟨L, .interchange u M v, R⟩ : FoamGen), []) *
          FreeAlgebra.ι K ([], (⟨L, .interchangeInv u M v, R⟩ : FoamGen), []) - 1 ∨
      w = (⟨L, .interchange u M v, R⟩ : FoamGen).cod ∧
        ρ = FreeAlgebra.ι K ([], (⟨L, .interchangeInv u M v, R⟩ : FoamGen), []) *
          FreeAlgebra.ι K ([], (⟨L, .interchange u M v, R⟩ : FoamGen), []) - 1)
    (hc : webOk (⟨L, .interchange u M v, R⟩ : FoamGen).reg c)
    (hs : IsPath (succStep webSucc) w c c' s) :
    stateOp (foamLoc x) ρ (single s 1) = 0 := by
  obtain ⟨l, hl, hc⟩ := hc
  cases hl
  obtain ⟨CL, U, N, V, CR, rfl, hL, hU, hN, hV, -⟩ := exists_of_map_card_five hc
  replace hL : CL.length = L.length := by simpa using congrArg List.length hL
  replace hU : U.length = u.input.length := by rw [← hU, List.length_map]
  replace hN : N.length = M.length := by rw [← hN, List.length_map]
  replace hV : V.length = v.input.length := by rw [← hV, List.length_map]
  rcases hρ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨m, hm⟩ := wordLength_bottom (.interchange u M v)
    rw [show (FoamPiece.interchange u M v).source.length = (U ++ N ++ V).length by
      simp [FoamPiece.source, hU, hN, hV]] at hm
    simp only [FoamGen.dom, ← hL] at hs
    rw [isPath_shift hm] at hs
    obtain ⟨t', s', hs', -, rfl⟩ := hs
    simp only [FoamPiece.bottom, ← hN] at hs'
    obtain ⟨U', hU', V', hV', -, rfl⟩ := (isPath_distant hU hV).1 hs'
    have e₁ := stateOp_interchange x (R := R) (L := L) (CL := CL) (CR := CR) (N := M) (uw := [])
      (vw := []) (pre := []) (post := []) rfl rfl hL hU hN hV hU' hV'
    have e₂ := stateOp_interchangeInv x (R := R) (L := L) (CL := CL) (CR := CR) (N := M) (uw := [])
      (vw := []) (pre := []) (post := []) rfl rfl hL hU hN hV hU' hV'
    simp only [List.nil_append, List.append_nil] at e₁ e₂
    simp only [map_sub, LinearMap.sub_apply, stateOp_one, LinearMap.id_apply, stateOp_mul,
      LinearMap.comp_apply, List.map_cons, List.map_nil]
    rw [e₁, e₂, sub_self]
  · obtain ⟨m, hm⟩ := wordLength_top (.interchange u M v)
    rw [show (FoamPiece.interchange u M v).source.length = (U ++ N ++ V).length by
      simp [FoamPiece.source, hU, hN, hV]] at hm
    simp only [FoamGen.cod, ← hL] at hs
    rw [isPath_shift hm] at hs
    obtain ⟨t', s', hs', -, rfl⟩ := hs
    simp only [FoamPiece.top, ← hN] at hs'
    obtain ⟨U', hU', V', hV', -, rfl⟩ := (isPath_distant' hU hV).1 hs'
    have e₁ := stateOp_interchange x (R := R) (L := L) (CL := CL) (CR := CR) (N := M) (uw := [])
      (vw := []) (pre := []) (post := []) rfl rfl hL hU hN hV hU' hV'
    have e₂ := stateOp_interchangeInv x (R := R) (L := L) (CL := CL) (CR := CR) (N := M) (uw := [])
      (vw := []) (pre := []) (post := []) rfl rfl hL hU hN hV hU' hV'
    simp only [List.nil_append, List.append_nil] at e₁ e₂
    simp only [map_sub, LinearMap.sub_apply, stateOp_one, LinearMap.id_apply, stateOp_mul,
      LinearMap.comp_apply, List.map_cons, List.map_nil]
    rw [e₂, e₁, sub_self]

end FoamCat.SymModel
