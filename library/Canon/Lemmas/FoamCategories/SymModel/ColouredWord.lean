/-
The colourings and paths over sequences with erased labels.
-/
import Canon.Lemmas.FoamCategories.SymModel.MergeSeam

/-!
# Colourings of erased sequences

* `FoamCat.SymModel.exists_of_webOk`: a colouring of an erased sequence in three parts.
* `FoamCat.SymModel.exists_of_isPath_mergeRight`, `FoamCat.SymModel.exists_of_isPath_mergeLeft`:
  the paths of the two trees of merges.
-/

namespace FoamCat.SymModel

open PresentedBicategory

variable {n : ℕ}

/-- A colouring allowed at an erased sequence is the visible part of colourings of its parts. -/
theorem exists_of_webOk {L mid R : List ℕ} {c : List (Finset (Fin n))}
    (h : webOk (some (eraseZeros (L ++ mid ++ R))) c) :
    ∃ CL CM CR, CL.map Finset.card = L ∧ CM.map Finset.card = mid ∧ CR.map Finset.card = R ∧
      c = visible (CL ++ CM ++ CR) := by
  obtain ⟨l, hl, hc⟩ := h
  cases hl
  obtain ⟨d, hd, rfl⟩ := exists_visible_eq hc
  obtain ⟨C₁, C₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.1 hd
  obtain ⟨C₃, C₄, rfl, h₃, h₄⟩ := List.map_eq_append_iff.1 h₁
  exact ⟨C₃, C₄, C₂, h₃, h₄, h₂, rfl⟩

/-- A list of one colouring. -/
theorem exists_of_map_card_singleton {c : List (Finset (Fin n))} {a : ℕ}
    (h : c.map Finset.card = [a]) : ∃ A, c = [A] ∧ A.card = a := by
  obtain ⟨A, c, rfl, hA, hc⟩ := List.map_eq_cons_iff.1 h
  exact ⟨A, by rw [List.map_eq_nil_iff.1 hc], hA⟩

/-- A list of two colourings. -/
theorem exists_of_map_card_pair {c : List (Finset (Fin n))} {a b : ℕ}
    (h : c.map Finset.card = [a, b]) : ∃ A B, c = [A, B] ∧ A.card = a ∧ B.card = b := by
  obtain ⟨A, c, rfl, hA, hc⟩ := List.map_eq_cons_iff.1 h
  obtain ⟨B, rfl, hB⟩ := exists_of_map_card_singleton hc
  exact ⟨A, B, rfl, hA, hB⟩

/-- A list of three colourings. -/
theorem exists_of_map_card_triple {c : List (Finset (Fin n))} {a b d : ℕ}
    (h : c.map Finset.card = [a, b, d]) :
    ∃ A B C, c = [A, B, C] ∧ A.card = a ∧ B.card = b ∧ C.card = d := by
  obtain ⟨A, c, rfl, hA, hc⟩ := List.map_eq_cons_iff.1 h
  obtain ⟨B, C, rfl, hB, hC⟩ := exists_of_map_card_pair hc
  exact ⟨A, B, C, rfl, hA, hB, hC⟩

variable {L : List ℕ} {CL CR : List (Finset (Fin n))} {A B C : Finset (Fin n)}
  {c' : List (Finset (Fin n))} {s : List (List (Finset (Fin n)))}

/-- The paths that merge the right pair first. -/
theorem exists_of_isPath_mergeRight (hL : CL.map Finset.card = L)
    (h : IsPath (succStep webSucc) (mergeRight L A.card B.card C.card)
      (visible (CL ++ [A, B, C] ++ CR)) c' s) :
    Disjoint A B ∧ Disjoint (A ∪ B) C ∧ c' = visible (CL ++ [A ∪ (B ∪ C)] ++ CR) ∧
      s = pathOf [CL ++ [A ∪ (B ∪ C)] ++ CR, CL ++ [A, B ∪ C] ++ CR, CL ++ [A, B, C] ++ CR] := by
  obtain ⟨d, s₁, s₂, h₁, h₂, rfl⟩ := exists_of_isPath_append h
  have hLA : (CL ++ [A]).map Finset.card = L ++ [A.card] := by simp [hL]
  have h₂' : IsPath (succStep webSucc) (mergeWord (L ++ [A.card]) B.card C.card)
      (visible ((CL ++ [A]) ++ [B, C] ++ CR)) d s₂ := by
    simpa [List.append_assoc] using h₂
  obtain ⟨hBC, rfl, rfl⟩ := (isPath_mergeWord _ hLA B C _ _).1 h₂'
  have h₁' : IsPath (succStep webSucc) (mergeWord L A.card (B ∪ C).card)
      (visible (CL ++ [A, B ∪ C] ++ CR)) c' s₁ := by
    rw [Finset.card_union_of_disjoint hBC]
    simpa [List.append_assoc] using h₁
  obtain ⟨hA, rfl, rfl⟩ := (isPath_mergeWord L hL A (B ∪ C) _ _).1 h₁'
  rw [Finset.disjoint_union_right] at hA
  refine ⟨hA.1, Finset.disjoint_union_left.2 ⟨hA.2, hBC⟩, rfl, ?_⟩
  rw [show CL ++ [A] ++ [B ∪ C] ++ CR = CL ++ [A, B ∪ C] ++ CR by simp,
    show CL ++ [A] ++ [B, C] ++ CR = CL ++ [A, B, C] ++ CR by simp]
  exact (pathOf_append_cons [CL ++ [A ∪ (B ∪ C)] ++ CR] _ [CL ++ [A, B, C] ++ CR]).symm

/-- The paths that merge the left pair first. -/
theorem exists_of_isPath_mergeLeft (hL : CL.map Finset.card = L)
    (h : IsPath (succStep webSucc) (mergeLeft L A.card B.card C.card)
      (visible (CL ++ [A, B, C] ++ CR)) c' s) :
    Disjoint A B ∧ Disjoint (A ∪ B) C ∧ c' = visible (CL ++ [A ∪ B ∪ C] ++ CR) ∧
      s = pathOf [CL ++ [A ∪ B ∪ C] ++ CR, CL ++ [A ∪ B, C] ++ CR, CL ++ [A, B, C] ++ CR] := by
  obtain ⟨d, s₁, s₂, h₁, h₂, rfl⟩ := exists_of_isPath_append h
  have h₂' : IsPath (succStep webSucc) (mergeWord L A.card B.card)
      (visible (CL ++ [A, B] ++ C :: CR)) d s₂ := by
    simpa [List.append_assoc] using h₂
  obtain ⟨hAB, rfl, rfl⟩ := (isPath_mergeWord L hL A B _ _).1 h₂'
  have h₁' : IsPath (succStep webSucc) (mergeWord L (A ∪ B).card C.card)
      (visible (CL ++ [A ∪ B, C] ++ CR)) c' s₁ := by
    rw [Finset.card_union_of_disjoint hAB]
    simpa [List.append_assoc] using h₁
  obtain ⟨hC, rfl, rfl⟩ := (isPath_mergeWord L hL (A ∪ B) C _ _).1 h₁'
  refine ⟨hAB, hC, rfl, ?_⟩
  rw [show CL ++ [A ∪ B] ++ C :: CR = CL ++ [A ∪ B, C] ++ CR by simp,
    show CL ++ [A, B] ++ C :: CR = CL ++ [A, B, C] ++ CR by simp]
  exact (pathOf_append_cons [CL ++ [A ∪ B ∪ C] ++ CR] _ [CL ++ [A, B, C] ++ CR]).symm

end FoamCat.SymModel
