/-
The pitchfork relations hold in the colouring model.
-/
import Canon.Lemmas.FoamCategories.SymModel.KLRSound
import Canon.Lemmas.FoamCategories.SymModel.Pitchfork
import Canon.Lemmas.FoamCategories.SymModel.PitchforkTwo

/-!
# The pitchfork relations in the colouring model

* `FoamCat.SymModel.stateOp_pitchforkRel`: the four relations vanish on the paths.
-/

namespace FoamCat.SymModel

open PresentedBicategory Finsupp

variable {n : ℕ} {K : Type*} [Field K] {x : Fin n → K}

/-- **The pitchfork relations hold.** -/
theorem stateOp_pitchforkRel (hx : Function.Injective x) {o : Option (List ℕ)}
    {u v : List WebStep} {ρ : FoamCell K} (hρ : ρ ∈ pitchforkRel K o u v)
    {c c' : List (Finset (Fin n))} {s : List (List (Finset (Fin n)))} (hc : webOk o c)
    (hs : IsPath (succStep webSucc) u c c' s) :
    stateOp (foamLoc x) ρ (single s 1) = 0 := by
  simp only [pitchforkRel, Set.mem_ofPred_eq] at hρ
  rcases hρ with ⟨L, a, b, d, e, R, rfl, h⟩ | ⟨L, a, b, e, d, R, rfl, h⟩
  · obtain ⟨CL, CM, CR, hL, hM, -, rfl⟩ := exists_of_webOk hc
    obtain ⟨S, B, A, rfl, hS, hB, hA⟩ := exists_of_map_card_triple hM
    rcases h with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩
    · obtain ⟨m, s₁, s₂, h₁, h₂, rfl⟩ := exists_of_isPath_append hs
      have h₂' : IsPath (succStep webSucc) (splitWord L d e)
          (visible (CL ++ [S] ++ B :: A :: CR)) m s₂ := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using h₂
      obtain ⟨D, hDm, rfl, rfl⟩ := (isPath_splitWord L hL hS _ _).1 h₂'
      obtain ⟨hDS, hD⟩ := Finset.mem_powersetCard.1 hDm
      obtain ⟨E, hDE, rfl⟩ : ∃ E, Disjoint D E ∧ D ∪ E = S :=
        ⟨S \ D, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hDS⟩
      have hE : E.card = e := by
        rw [Finset.card_union_of_disjoint hDE] at hS
        omega
      rw [Finset.union_sdiff_cancel_left hDE] at *
      have hLD : (CL ++ [D]).map Finset.card = L ++ [d] := by simp [hL, hD]
      have h₁' : IsPath (succStep webSucc) (mergeRight (L ++ [d]) E.card B.card A.card)
          (visible ((CL ++ [D]) ++ [E, B, A] ++ CR)) c' s₁ := by
        simpa [mergeRight, hE, hB, hA, Nat.add_comm a b, List.append_assoc] using h₁
      obtain ⟨hEB, hEBA, -, rfl⟩ := exists_of_isPath_mergeRight hLD h₁'
      have hT := stateOp_forkMerge (x := x) (R := R) (CR := CR) hL hx hD hE hB hA hDE hEB hEBA
      simp only [List.append_assoc, List.cons_append, List.nil_append, pathOf_glue_two] at hT ⊢
      exact hT
    · obtain ⟨m, s₁, s₂, h₁, h₂, rfl⟩ := exists_of_isPath_append hs
      have h₂' : IsPath (succStep webSucc) (mergeWord L S.card B.card)
          (visible (CL ++ [S, B] ++ A :: CR)) m s₂ := by
        rw [hS, hB]
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using h₂
      obtain ⟨hSB, rfl, rfl⟩ := (isPath_mergeWord L hL S B _ _).1 h₂'
      have hSBc : (S ∪ B).card = d + e + b := by rw [Finset.card_union_of_disjoint hSB, hS, hB]
      have h₁' : IsPath (succStep webSucc)
          (splitWord L d (a + b + e) ++ mergeWord L (S ∪ B).card A.card)
          (visible (CL ++ [S ∪ B, A] ++ CR)) c' s₁ := by
        rw [hSBc, hA]
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using h₁
      obtain ⟨D, T, hSBA, hDT, hu, hD, -, -, rfl⟩ :=
        exists_of_isPath_squareI hL (by omega) h₁'
      have hT := stateOp_forkMergeInv (x := x) (R := R) (CR := CR) hL hS hB hA hD hSB hSBA hDT hu
      simp only [List.append_assoc, List.cons_append, List.nil_append, pathOf_glue_two] at hT ⊢
      exact hT
  · obtain ⟨CL, CM, CR, hL, hM, -, rfl⟩ := exists_of_webOk hc
    obtain ⟨S, D, rfl, hS, hD⟩ := exists_of_map_card_pair hM
    rcases h with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩
    · obtain ⟨m, s₁, s₂, h₁, h₂, rfl⟩ := exists_of_isPath_append hs
      have h₂' : IsPath (succStep webSucc) (splitWord L (a + b) e)
          (visible (CL ++ [S] ++ D :: CR)) m s₂ := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using h₂
      obtain ⟨P, hPm, rfl, rfl⟩ := (isPath_splitWord L hL hS _ _).1 h₂'
      obtain ⟨hPS, hP⟩ := Finset.mem_powersetCard.1 hPm
      obtain ⟨E, hPE, rfl⟩ : ∃ E, Disjoint P E ∧ P ∪ E = S :=
        ⟨S \ P, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hPS⟩
      have hE : E.card = e := by
        rw [Finset.card_union_of_disjoint hPE] at hS
        omega
      rw [Finset.union_sdiff_cancel_left hPE] at *
      obtain ⟨m', s₃, s₄, h₃, h₄, rfl⟩ := exists_of_isPath_append h₁
      have h₄' : IsPath (succStep webSucc) (splitWord L a b)
          (visible (CL ++ [P] ++ E :: D :: CR)) m' s₄ := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using h₄
      obtain ⟨A, hAm, rfl, rfl⟩ := (isPath_splitWord L hL hP _ _).1 h₄'
      obtain ⟨hAP, hA⟩ := Finset.mem_powersetCard.1 hAm
      obtain ⟨B, hAB, rfl⟩ : ∃ B, Disjoint A B ∧ A ∪ B = P :=
        ⟨P \ A, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hAP⟩
      have hB : B.card = b := by
        rw [Finset.card_union_of_disjoint hAB] at hP
        omega
      rw [Finset.union_sdiff_cancel_left hAB] at *
      have hLAB : (CL ++ [A, B]).map Finset.card = L ++ [a, b] := by simp [hL, hA, hB]
      have h₃' : IsPath (succStep webSucc) (mergeWord (L ++ [a, b]) E.card D.card)
          (visible ((CL ++ [A, B]) ++ [E, D] ++ CR)) c' s₃ := by
        rw [hE, hD]
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using h₃
      obtain ⟨hED, -, rfl⟩ := (isPath_mergeWord _ hLAB E D _ _).1 h₃'
      have hT := stateOp_forkSplit (x := x) (R := R) (CR := CR) hL hx hA hB hE hD hAB hPE hED
      simp only [List.append_assoc, List.cons_append, List.nil_append, pathOf_glue,
        pathOf_glue_two] at hT ⊢
      exact hT
    · obtain ⟨m, s₁, s₂, h₁, h₂, rfl⟩ := exists_of_isPath_append hs
      have h₂' : IsPath (succStep webSucc) (mergeWord L S.card D.card)
          (visible (CL ++ [S, D] ++ CR)) m s₂ := by
        rw [hS, hD]
        exact h₂
      obtain ⟨hSD, rfl, rfl⟩ := (isPath_mergeWord L hL S D _ _).1 h₂'
      obtain ⟨m', s₃, s₄, h₃, h₄, rfl⟩ := exists_of_isPath_append h₁
      have hW : (S ∪ D).card = a + (b + e + d) := by
        rw [Finset.card_union_of_disjoint hSD, hS, hD]
        omega
      obtain ⟨A, hAm, rfl, rfl⟩ := (isPath_splitWord L hL hW _ _).1 h₄
      obtain ⟨hAW, hA⟩ := Finset.mem_powersetCard.1 hAm
      have hU : ((S ∪ D) \ A).card = b + (e + d) := by
        rw [Finset.card_sdiff_of_subset hAW]
        omega
      have hLA : (CL ++ [A]).map Finset.card = L ++ [a] := by simp [hL, hA]
      have h₃' : IsPath (succStep webSucc) (splitWord (L ++ [a]) b (e + d))
          (visible ((CL ++ [A]) ++ [(S ∪ D) \ A] ++ CR)) c' s₃ := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using h₃
      obtain ⟨B, hBm, -, rfl⟩ := (isPath_splitWord _ hLA hU _ _).1 h₃'
      obtain ⟨hBU, hB⟩ := Finset.mem_powersetCard.1 hBm
      have hBT : B ∪ ((S ∪ D) \ A) \ B = (S ∪ D) \ A := Finset.union_sdiff_of_subset hBU
      have hT := stateOp_forkSplitInv (x := x) (R := R) (CR := CR) hL hS hD hA hB
        (T := ((S ∪ D) \ A) \ B) hSD (by rw [hBT]; exact Finset.disjoint_sdiff)
        Finset.disjoint_sdiff (by rw [hBT]; exact Finset.union_sdiff_of_subset hAW)
      rw [hBT] at hT
      simp only [List.append_assoc, List.cons_append, List.nil_append, pathOf_glue,
        pathOf_glue_two] at hT ⊢
      exact hT

end FoamCat.SymModel
