/-
The relations of seam crossings hold in the colouring model.
-/
import Canon.FoamCategories.Foam.Relations
import Canon.Lemmas.FoamCategories.SymModel.ColouredWord
import Canon.Lemmas.FoamCategories.SymModel.InterchangeValue

/-!
# Seam crossings in the colouring model

* `FoamCat.SymModel.stateOp_seamRel`: the two Matveev–Piergallini relations vanish on the paths.
* `FoamCat.SymModel.stateOp_pentagon`: so does the relation `nH2`.
* `FoamCat.SymModel.stateOp_mates`: the two mates of a seam crossing agree on the paths.
-/

namespace FoamCat.SymModel

open PresentedBicategory Finsupp

variable {n : ℕ} {K : Type*} [Field K] {x : Fin n → K}

/-- **The seam relations hold.** -/
theorem stateOp_seamRel {o : Option (List ℕ)} {u v : List WebStep} {ρ : FoamCell K}
    (hρ : ρ ∈ seamRel K o u v) {c c' : List (Finset (Fin n))}
    {s : List (List (Finset (Fin n)))} (hc : webOk o c)
    (hs : IsPath (succStep webSucc) u c c' s) :
    stateOp (foamLoc x) ρ (single s 1) = 0 := by
  obtain ⟨L, a, b, e, R, rfl, h⟩ := hρ
  obtain ⟨CL, CM, CR, hL, hM, hR, rfl⟩ := exists_of_webOk hc
  obtain ⟨A, B, C, rfl, rfl, rfl, rfl⟩ := exists_of_map_card_triple hM
  rcases h with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩
  · obtain ⟨hAB, hC, -, rfl⟩ := exists_of_isPath_mergeRight hL hs
    rw [map_sub, LinearMap.sub_apply, stateOp_mul, LinearMap.comp_apply, stateOp_one,
      LinearMap.id_apply, stateOp_mergeAssoc hL hAB hC, stateOp_mergeCoassoc hL hAB hC, sub_self]
  · obtain ⟨hAB, hC, -, rfl⟩ := exists_of_isPath_mergeLeft hL hs
    rw [map_sub, LinearMap.sub_apply, stateOp_mul, LinearMap.comp_apply, stateOp_one,
      LinearMap.id_apply, stateOp_mergeCoassoc hL hAB hC, stateOp_mergeAssoc hL hAB hC, sub_self]

/-- **The relation `nH2` holds**: the two reorderings of three merges agree on the paths. -/
theorem stateOp_pentagon {L : List ℕ} {a b e g : ℕ} {R : List ℕ}
    {c c' : List (Finset (Fin n))} {s : List (List (Finset (Fin n)))}
    (hc : webOk (some (eraseZeros (L ++ [a, b, e, g] ++ R))) c)
    (hs : IsPath (succStep webSucc)
      (mergeRight L a b (e + g) ++ mergeWord (L ++ [a, b]) e g) c c' s) :
    stateOp (foamLoc x)
      (whisk K [] (mergeWord (L ++ [a, b]) e g) (mergeAssoc K L a b (e + g) R) *
            placed K (mergeWord L (a + b) (e + g)) L
              (.interchange (.merge a b) [] (.merge e g)) R [] *
            whisk K [] (mergeWord L a b) (mergeAssoc K L (a + b) e g R) -
          whisk K (mergeWord L a (b + e + g)) [] (mergeAssoc K (L ++ [a]) b e g R) *
            whisk K [] (mergeWord (L ++ [a]) b e) (mergeAssoc K L a (b + e) g R) *
            whisk K (mergeWord L (a + b + e) g) [] (mergeAssoc K L a b e (g :: R)))
      (single s 1) = 0 := by
  obtain ⟨CL, CM, CR, hL, hM, hR, rfl⟩ := exists_of_webOk hc
  obtain ⟨A, CM', rfl, rfl, hM'⟩ := List.map_eq_cons_iff.1 hM
  obtain ⟨B, C, D, rfl, rfl, rfl, rfl⟩ := exists_of_map_card_triple hM'
  -- the path of the right comb
  obtain ⟨d, s₁, s₂, h₁, h₂, rfl⟩ := exists_of_isPath_append hs
  have hLAB : (CL ++ [A, B]).map Finset.card = L ++ [A.card, B.card] := by simp [hL]
  have hLA : (CL ++ [A]).map Finset.card = L ++ [A.card] := by simp [hL]
  have h₂' : IsPath (succStep webSucc) (mergeWord (L ++ [A.card, B.card]) C.card D.card)
      (visible ((CL ++ [A, B]) ++ [C, D] ++ CR)) d s₂ := by
    simpa [List.append_assoc] using h₂
  obtain ⟨hCD, rfl, rfl⟩ := (isPath_mergeWord _ hLAB C D _ _).1 h₂'
  have hCDc := Finset.card_union_of_disjoint hCD
  have h₁' : IsPath (succStep webSucc) (mergeRight L A.card B.card (C ∪ D).card)
      (visible (CL ++ [A, B, C ∪ D] ++ CR)) c' s₁ := by
    rw [hCDc]
    simpa [List.append_assoc] using h₁
  obtain ⟨hAB, hABCD, -, rfl⟩ := exists_of_isPath_mergeRight hL h₁'
  have hABC : Disjoint (A ∪ B) C := hABCD.mono_right Finset.subset_union_left
  have hABD : Disjoint (A ∪ B) D := hABCD.mono_right Finset.subset_union_right
  have hAC := hABC.mono_left Finset.subset_union_left
  have hBC := hABC.mono_left Finset.subset_union_right
  have hAD := hABD.mono_left Finset.subset_union_left
  have hBD := hABD.mono_left Finset.subset_union_right
  have hBCD : Disjoint (B ∪ C) D := Finset.disjoint_union_left.2 ⟨hBD, hCD⟩
  have hA_BC : Disjoint A (B ∪ C) := Finset.disjoint_union_right.2 ⟨hAB, hAC⟩
  have hABC_D : Disjoint (A ∪ B ∪ C) D := Finset.disjoint_union_left.2 ⟨hABD, hCD⟩
  have hABc := Finset.card_union_of_disjoint hAB
  have hBCc := Finset.card_union_of_disjoint hBC
  have hABCc : (A ∪ B ∪ C).card = A.card + B.card + C.card := by
    rw [Finset.card_union_of_disjoint hABC, hABc]
  have hBCDc : (B ∪ C ∪ D).card = B.card + C.card + D.card := by
    rw [Finset.card_union_of_disjoint hBCD, hBCc]
  rw [show CL ++ [A, B] ++ [C ∪ D] ++ CR = CL ++ [A, B, C ∪ D] ++ CR by simp,
    show CL ++ [A, B] ++ [C, D] ++ CR = CL ++ [A, B, C, D] ++ CR by simp,
    show pathOf [CL ++ [A ∪ (B ∪ (C ∪ D))] ++ CR, CL ++ [A, B ∪ (C ∪ D)] ++ CR,
        CL ++ [A, B, C ∪ D] ++ CR] = pathOf ([CL ++ [A ∪ (B ∪ (C ∪ D))] ++ CR,
          CL ++ [A, B ∪ (C ∪ D)] ++ CR] ++ [CL ++ [A, B, C ∪ D] ++ CR]) from rfl,
    ← pathOf_append_cons]
  simp only [List.cons_append, List.nil_append]
  rw [map_sub, LinearMap.sub_apply]
  simp only [placed, stateOp_mul, LinearMap.comp_apply]
  -- the shorter side
  have hv₁ : Fits (mergeWord (L ++ [A.card, B.card]) C.card D.card)
      ((CL ++ [A, B, C ∪ D] ++ CR) :: [CL ++ [A, B, C, D] ++ CR]) := by
    have h := fits_mergeWord (L := L ++ [A.card, B.card]) (CL := CL ++ [A, B]) (CR := CR) C D
      rfl rfl
    simpa [List.append_assoc] using h
  have g₁ := stateOp_mergeAssoc (x := x) (L := L) (R := R) (CL := CL) (CR := CR) hL hAB hABCD
  rw [hCDc] at g₁
  have e₁ := stateOp_whisk_single x (u := []) (U := []) (fits_nil _) hv₁
    (T := [CL ++ [A ∪ (B ∪ (C ∪ D))] ++ CR, CL ++ [A, B ∪ (C ∪ D)] ++ CR,
      CL ++ [A, B, C ∪ D] ++ CR]) rfl rfl
    (T' := [CL ++ [A ∪ B ∪ (C ∪ D)] ++ CR, CL ++ [A ∪ B, C ∪ D] ++ CR,
      CL ++ [A, B, C ∪ D] ++ CR]) (by simp [Finset.union_assoc]) rfl g₁
  simp only [List.cons_append, List.nil_append] at e₁
  rw [e₁]
  have hu₂ : Fits (mergeWord L (A.card + B.card) (C.card + D.card))
      ([CL ++ [A ∪ B ∪ (C ∪ D)] ++ CR] ++ [CL ++ [A ∪ B, C ∪ D] ++ CR]) :=
    fits_mergeWord (A ∪ B) (C ∪ D) hABc hCDc
  have e₂ := stateOp_whisk_single x (v := []) (V := []) hu₂ (fits_nil _)
    (T := [CL ++ [A ∪ B, C ∪ D] ++ CR, CL ++ [A, B, C ∪ D] ++ CR,
      CL ++ [A, B, C, D] ++ CR]) rfl rfl
    (T' := [CL ++ [A ∪ B, C ∪ D] ++ CR, CL ++ [A ∪ B, C, D] ++ CR,
      CL ++ [A, B, C, D] ++ CR]) rfl rfl
    (stateOp_interchange_mergeMerge x (R := R) hL hAB hCD)
  simp only [List.cons_append, List.nil_append] at e₂
  rw [e₂]
  have hv₃ : Fits (mergeWord L A.card B.card)
      ((CL ++ [A ∪ B, C, D] ++ CR) :: [CL ++ [A, B, C, D] ++ CR]) := by
    have h := fits_mergeWord (L := L) (CL := CL) (CR := C :: D :: CR) A B rfl rfl
    simpa [List.append_assoc] using h
  have g₃ := stateOp_mergeAssoc (x := x) (L := L) (R := R) (CL := CL) (CR := CR) hL hABC
    hABC_D
  rw [hABc] at g₃
  have e₃ := stateOp_whisk_single x (u := []) (U := []) (fits_nil _) hv₃
    (T := [CL ++ [A ∪ B ∪ (C ∪ D)] ++ CR, CL ++ [A ∪ B, C ∪ D] ++ CR,
      CL ++ [A ∪ B, C, D] ++ CR]) rfl rfl
    (T' := [CL ++ [A ∪ B ∪ C ∪ D] ++ CR, CL ++ [A ∪ B ∪ C, D] ++ CR,
      CL ++ [A ∪ B, C, D] ++ CR]) (by simp [Finset.union_assoc]) rfl g₃
  simp only [List.cons_append, List.nil_append] at e₃
  rw [e₃]
  -- the longer side
  have hu₄ : Fits (mergeWord L A.card (B.card + C.card + D.card))
      ([CL ++ [A ∪ (B ∪ (C ∪ D))] ++ CR] ++ [CL ++ [A, B ∪ (C ∪ D)] ++ CR]) :=
    fits_mergeWord A _ rfl (by rw [← Finset.union_assoc, hBCDc])
  have g₄ := stateOp_mergeAssoc (x := x) (L := L ++ [A.card]) (R := R) (CL := CL ++ [A])
    (CR := CR) hLA hBC hBCD
  simp only [List.append_assoc, List.cons_append, List.nil_append] at g₄
  have e₄ := stateOp_whisk_single x (v := []) (V := []) hu₄ (fits_nil _)
    (T := [CL ++ [A, B ∪ (C ∪ D)] ++ CR, CL ++ [A, B, C ∪ D] ++ CR,
      CL ++ [A, B, C, D] ++ CR]) rfl rfl
    (T' := [CL ++ [A, B ∪ C ∪ D] ++ CR, CL ++ [A, B ∪ C, D] ++ CR,
      CL ++ [A, B, C, D] ++ CR]) (by simp [Finset.union_assoc]) rfl (by simpa using g₄)
  simp only [List.cons_append, List.nil_append] at e₄
  rw [e₄]
  have hv₅ : Fits (mergeWord (L ++ [A.card]) B.card C.card)
      ((CL ++ [A, B ∪ C, D] ++ CR) :: [CL ++ [A, B, C, D] ++ CR]) := by
    have h := fits_mergeWord (L := L ++ [A.card]) (CL := CL ++ [A]) (CR := D :: CR) B C rfl rfl
    simpa [List.append_assoc] using h
  have g₅ := stateOp_mergeAssoc (x := x) (L := L) (R := R) (CL := CL) (CR := CR) hL hA_BC
    (show Disjoint (A ∪ (B ∪ C)) D by rw [← Finset.union_assoc]; exact hABC_D)
  rw [hBCc] at g₅
  have e₅ := stateOp_whisk_single x (u := []) (U := []) (fits_nil _) hv₅
    (T := [CL ++ [A ∪ (B ∪ (C ∪ D))] ++ CR, CL ++ [A, B ∪ C ∪ D] ++ CR,
      CL ++ [A, B ∪ C, D] ++ CR]) rfl rfl
    (T' := [CL ++ [A ∪ (B ∪ C) ∪ D] ++ CR, CL ++ [A ∪ (B ∪ C), D] ++ CR,
      CL ++ [A, B ∪ C, D] ++ CR]) (by simp [Finset.union_assoc]) rfl
    (by simpa [Finset.union_assoc] using g₅)
  simp only [List.cons_append, List.nil_append] at e₅
  rw [e₅]
  have hu₆ : Fits (mergeWord L (A.card + B.card + C.card) D.card)
      ([CL ++ [A ∪ B ∪ C ∪ D] ++ CR] ++ [CL ++ [A ∪ B ∪ C, D] ++ CR]) :=
    fits_mergeWord _ D hABCc rfl
  have g₆ := stateOp_mergeAssoc (x := x) (L := L) (R := D.card :: R) (CL := CL)
    (CR := D :: CR) hL hAB hABC
  have e₆ := stateOp_whisk_single x (v := []) (V := []) hu₆ (fits_nil _)
    (T := [CL ++ [A ∪ (B ∪ C), D] ++ CR, CL ++ [A, B ∪ C, D] ++ CR,
      CL ++ [A, B, C, D] ++ CR]) (by simp [Finset.union_assoc]) rfl
    (T' := [CL ++ [A ∪ B ∪ C, D] ++ CR, CL ++ [A ∪ B, C, D] ++ CR,
      CL ++ [A, B, C, D] ++ CR]) rfl rfl (by simpa [List.append_assoc] using g₆)
  simp only [List.cons_append, List.nil_append] at e₆
  rw [show A ∪ (B ∪ C) ∪ D = A ∪ B ∪ C ∪ D by simp [Finset.union_assoc], e₆, sub_self]

/-- **The two mates agree.** -/
theorem stateOp_mates (hx : Function.Injective x) {L : List ℕ} {a b e : ℕ} {R : List ℕ}
    {u : List WebStep} {ρ : FoamCell K}
    (h : u = mergeRight L a b e ∧ ρ = mergeAssoc K L a b e R - mergeAssocAlt K L a b e R ∨
      u = mergeLeft L a b e ∧ ρ = mergeCoassoc K L a b e R - mergeCoassocAlt K L a b e R)
    {c c' : List (Finset (Fin n))} {s : List (List (Finset (Fin n)))}
    (hc : webOk (some (eraseZeros (L ++ [a, b, e] ++ R))) c)
    (hs : IsPath (succStep webSucc) u c c' s) :
    stateOp (foamLoc x) ρ (single s 1) = 0 := by
  obtain ⟨CL, CM, CR, hL, hM, hR, rfl⟩ := exists_of_webOk hc
  obtain ⟨A, B, C, rfl, rfl, rfl, rfl⟩ := exists_of_map_card_triple hM
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨hAB, hC, -, rfl⟩ := exists_of_isPath_mergeRight hL hs
    rw [map_sub, LinearMap.sub_apply, stateOp_mergeAssoc hL hAB hC,
      stateOp_mergeAssocAlt hL hx hAB hC, sub_self]
  · obtain ⟨hAB, hC, -, rfl⟩ := exists_of_isPath_mergeLeft hL hs
    rw [map_sub, LinearMap.sub_apply, stateOp_mergeCoassoc hL hAB hC,
      stateOp_mergeCoassocAlt hL hx hAB hC, sub_self]

end FoamCat.SymModel
