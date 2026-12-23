/-
The second relation between three thin edges holds in the colouring model.
-/
import Canon.Lemmas.FoamCategories.SymModel.TripleSquare

/-!
# The relation `R3KLR2` on paths

A double edge splits into two thin ones, the first joins a thick edge, and a thin edge leaves it
on the left.  Both terms of the relation carry such a path to combinations of the two paths that
differ in the order of the pigments of the double edge.

* `FoamCat.SymModel.stateOp_tripleFirstB`, `FoamCat.SymModel.stateOp_tripleSecondB`: the values
  of the terms.
* `FoamCat.SymModel.stateOp_tripleB`: the relation.
-/

namespace FoamCat.SymModel

open PresentedBicategory Finsupp

variable {n : ℕ} {K : Type*} [Field K] {x : Fin n → K} {L R : List ℕ}
  {CL CR : List (Finset (Fin n))} (hL : CL.map Finset.card = L)
  {e : ℕ} {C E G P Q : Finset (Fin n)}
include hL

/-- **The first term**: the pigments of the double edge may change their order when the
outgoing thin one remains in the thick edge. -/
theorem stateOp_tripleFirstB (hx : Function.Injective x) (hP : P.card = 1) (hQ : Q.card = 1)
    (hC : C.card = 1) (hE : E.card = e) (hPQ : Disjoint P Q) (hEP : Disjoint E P)
    (hCG : Disjoint C G) (hGQ : Disjoint G Q) (hu : C ∪ G = E ∪ P) :
    stateOp (foamLoc x) (tripleFirstB K n L e R)
        (single (pathOf [CL ++ [C, G ∪ Q] ++ CR, CL ++ [C, G, Q] ++ CR, CL ++ [E ∪ P, Q] ++ CR,
          CL ++ [E, P, Q] ++ CR, CL ++ [E, P ∪ Q] ++ CR]) 1) =
      ∑ F ∈ (P ∪ Q).powersetCard 1,
        (if C ⊆ E ∪ F then discriminant x Q C * (discriminant x Q P)⁻¹ else 0) •
          single (pathOf [CL ++ [C, G ∪ Q] ++ CR, CL ++ [C, (E ∪ F) \ C, (P ∪ Q) \ F] ++ CR,
            CL ++ [E ∪ F, (P ∪ Q) \ F] ++ CR, CL ++ [E, F, (P ∪ Q) \ F] ++ CR,
            CL ++ [E, P ∪ Q] ++ CR]) (1 : K) := by
  rw [tripleFirstB]
  have hG : G.card = e := by
    have h := congrArg Finset.card hu
    rw [Finset.card_union_of_disjoint hCG, Finset.card_union_of_disjoint hEP] at h
    omega
  have hLE : (CL ++ [E]).map Finset.card = L ++ [e] := by simp [hL, hE]
  have hv₁ : Fits (mergeWord L e 1 ++ splitWord (L ++ [e]) 1 1)
      ((CL ++ [E ∪ P, Q] ++ CR) :: [CL ++ [E, P, Q] ++ CR, CL ++ [E, P ∪ Q] ++ CR]) := by
    refine Fits.append (U := [CL ++ [E ∪ P, Q] ++ CR]) (a := CL ++ [E, P, Q] ++ CR) ?_ ?_
    · have h := fits_mergeWord (L := L) (CL := CL) (CR := Q :: CR) E P hE hP
      simpa [List.append_assoc] using h
    · have h := fits_splitWord (L := L ++ [e]) (CL := CL ++ [E]) (CR := CR) P Q hP hQ
      simpa [List.append_assoc] using h
  have h₁ := stateOp_squareToI (x := x) (R := R) (CR := CR) hL hx hCG hGQ hC hG hQ
  rw [hu] at h₁
  have e₁ := stateOp_whisk_smul x (u := []) (U := []) (fits_nil _) hv₁
    (T := [CL ++ [C, G ∪ Q] ++ CR, CL ++ [C, G, Q] ++ CR, CL ++ [E ∪ P, Q] ++ CR]) rfl rfl
    (T' := [CL ++ [C, G ∪ Q] ++ CR, CL ++ [E ∪ P ∪ Q] ++ CR, CL ++ [E ∪ P, Q] ++ CR]) rfl rfl h₁
  simp only [List.cons_append, List.nil_append] at e₁
  by_cases hQC : Disjoint Q C
  swap
  · rw [discriminant_eq_zero x hQC]
    simp only [zero_mul, ite_self, zero_smul, Finset.sum_const_zero]
    split_ifs with hn
    · simp only [stateOp_mul, LinearMap.comp_apply]
      rw [e₁, discriminant_eq_zero x hQC]
      simp
    · simp
  have hEPQ : Disjoint (E ∪ P) Q := hu ▸ Finset.disjoint_union_left.2 ⟨hQC.symm, hGQ⟩
  have hEQ : Disjoint E Q := hEPQ.mono_left Finset.subset_union_left
  have hE_PQ : Disjoint E (P ∪ Q) := Finset.disjoint_union_right.2 ⟨hEP, hEQ⟩
  have hPQc : (P ∪ Q).card = 1 + 1 := by rw [Finset.card_union_of_disjoint hPQ, hP, hQ]
  rw [if_pos (by
    have h := (Finset.card_le_univ (E ∪ P ∪ Q)).trans (Fintype.card_fin n).le
    rw [Finset.card_union_of_disjoint hEPQ, Finset.card_union_of_disjoint hEP, hE, hP, hQ] at h
    omega)]
  simp only [placed, stateOp_mul, LinearMap.comp_apply]
  rw [e₁]
  simp only [map_smul]
  -- the seam crossing
  have hu₂ : Fits (splitWord L 1 (e + 1))
      ([CL ++ [C, G ∪ Q] ++ CR] ++ [CL ++ [E ∪ P ∪ Q] ++ CR]) := by
    have h := fits_splitWord (L := L) (CL := CL) (CR := CR) C (G ∪ Q) hC
      (b := e + 1) (by rw [Finset.card_union_of_disjoint hGQ, hG, hQ])
    rwa [← Finset.union_assoc, hu] at h
  have hv₂ : Fits (splitWord (L ++ [e]) 1 1)
      ((CL ++ [E, P, Q] ++ CR) :: [CL ++ [E, P ∪ Q] ++ CR]) := by
    have h := fits_splitWord (L := L ++ [e]) (CL := CL ++ [E]) (CR := CR) P Q hP hQ
    simpa [List.append_assoc] using h
  have h₂ := stateOp_mergeCoassoc (x := x) (L := L) (R := R) (CR := CR) hL hEP hEPQ
  rw [hE, hP, hQ] at h₂
  have e₂ := stateOp_whisk_single x hu₂ hv₂
    (T := [CL ++ [E ∪ P ∪ Q] ++ CR, CL ++ [E ∪ P, Q] ++ CR, CL ++ [E, P, Q] ++ CR]) rfl rfl
    (T' := [CL ++ [E ∪ (P ∪ Q)] ++ CR, CL ++ [E, P ∪ Q] ++ CR, CL ++ [E, P, Q] ++ CR])
    (by simp [Finset.union_assoc]) rfl h₂
  simp only [List.cons_append, List.nil_append] at e₂
  rw [e₂]
  -- the digon disappears and appears
  have hu₃ : Fits (splitWord L 1 (e + 1) ++ mergeWord L e 2)
      ([CL ++ [C, G ∪ Q] ++ CR, CL ++ [E ∪ (P ∪ Q)] ++ CR] ++ [CL ++ [E, P ∪ Q] ++ CR]) := by
    refine Fits.append (U := [CL ++ [C, G ∪ Q] ++ CR]) (a := CL ++ [E ∪ (P ∪ Q)] ++ CR) ?_
      (fits_mergeWord E (P ∪ Q) hE hPQc)
    rw [← Finset.union_assoc]
    exact hu₂
  have e₃ := stateOp_whisk_smul x (v := []) (V := []) hu₃ (fits_nil _)
    (T := [CL ++ [E, P ∪ Q] ++ CR, CL ++ [E, P, Q] ++ CR, CL ++ [E, P ∪ Q] ++ CR]) rfl rfl
    (T' := [CL ++ [E, P ∪ Q] ++ CR]) rfl rfl (m := pieceCell K (L ++ [e]) (.cap 1 1) R) (by
      have h := stateOp_cap x (L := L ++ [e]) (R := R) (CR := CR) hLE hPQ
      rw [hP, hQ] at h
      simpa [List.append_assoc] using h)
  simp only [List.cons_append, List.nil_append] at e₃
  rw [e₃]
  simp only [map_smul]
  have e₄ := stateOp_whisk_sum x (v := []) (V := []) hu₃ (fits_nil _)
    (T := [CL ++ [E, P ∪ Q] ++ CR]) rfl rfl (I := (P ∪ Q).powersetCard 1)
    (T' := fun F => [CL ++ [E, P ∪ Q] ++ CR, CL ++ [E, F, (P ∪ Q) \ F] ++ CR,
      CL ++ [E, P ∪ Q] ++ CR]) (fun _ _ => rfl) (fun _ _ => rfl)
    (m := pieceCell K (L ++ [e]) (.cup 1 1) R) (by
      have h := stateOp_cup x (L := L ++ [e]) (R := R) (CR := CR) hLE (a := 1) (b := 1) hPQc
      simpa [List.append_assoc] using h)
  simp only [List.cons_append, List.nil_append] at e₄
  rw [e₄]
  simp only [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun F hF => ?_
  obtain ⟨hFS, hFc⟩ := Finset.mem_powersetCard.1 hF
  set F' := (P ∪ Q) \ F with hF'def
  have hFF : Disjoint F F' := Finset.disjoint_sdiff
  have hFF' : F ∪ F' = P ∪ Q := Finset.union_sdiff_of_subset hFS
  have hF'c : F'.card = 1 := by
    rw [Finset.card_sdiff_of_subset hFS]
    omega
  have hEF : Disjoint E F := hE_PQ.mono_right hFS
  have hEFF : Disjoint (E ∪ F) F' :=
    Finset.disjoint_union_left.2 ⟨hE_PQ.mono_right Finset.sdiff_subset, hFF⟩
  have hall : E ∪ F ∪ F' = E ∪ P ∪ Q := by rw [Finset.union_assoc, hFF', Finset.union_assoc]
  have hv₅ : Fits (splitWord (L ++ [e]) 1 1)
      ((CL ++ [E, F, F'] ++ CR) :: [CL ++ [E, P ∪ Q] ++ CR]) := by
    have h := fits_splitWord (L := L ++ [e]) (CL := CL ++ [E]) (CR := CR) F F' hFc hF'c
    rw [hFF'] at h
    simpa [List.append_assoc] using h
  have h₅ := stateOp_mergeAssoc (x := x) (L := L) (R := R) (CR := CR) hL hEF hEFF
  rw [hE, hFc, hF'c, hFF', hall] at h₅
  have e₅ := stateOp_whisk_single x hu₂ hv₅
    (T := [CL ++ [E ∪ (P ∪ Q)] ++ CR, CL ++ [E, P ∪ Q] ++ CR, CL ++ [E, F, F'] ++ CR])
    (by simp [Finset.union_assoc]) rfl
    (T' := [CL ++ [E ∪ P ∪ Q] ++ CR, CL ++ [E ∪ F, F'] ++ CR, CL ++ [E, F, F'] ++ CR]) rfl rfl h₅
  simp only [List.cons_append, List.nil_append] at e₅
  rw [e₅]
  -- the thin edge leaves
  have hv₆ : Fits (mergeWord L e 1 ++ splitWord (L ++ [e]) 1 1)
      ((CL ++ [E ∪ F, F'] ++ CR) :: [CL ++ [E, F, F'] ++ CR, CL ++ [E, P ∪ Q] ++ CR]) := by
    refine Fits.append (U := [CL ++ [E ∪ F, F'] ++ CR]) (a := CL ++ [E, F, F'] ++ CR) ?_ hv₅
    have h := fits_mergeWord (L := L) (CL := CL) (CR := F' :: CR) E F hE hFc
    simpa [List.append_assoc] using h
  have hC_GQ : Disjoint C (G ∪ Q) := Finset.disjoint_union_right.2 ⟨hCG, hQC.symm⟩
  have h₆ := stateOp_squareToN (x := x) (R := R) (CR := CR) hL (a := 1) (e := e) hEFF hC_GQ
    (by rw [← Finset.union_assoc, hu, hall])
    (by rw [Finset.card_union_of_disjoint hEF, hE, hFc, Nat.add_comm]) hF'c hC
  rw [hall] at h₆
  by_cases hCEF : C ⊆ E ∪ F
  · rw [if_pos hCEF] at h₆
    have e₆ := stateOp_whisk_single x (u := []) (U := []) (fits_nil _) hv₆
      (T := [CL ++ [C, G ∪ Q] ++ CR, CL ++ [E ∪ P ∪ Q] ++ CR, CL ++ [E ∪ F, F'] ++ CR]) rfl rfl
      (T' := [CL ++ [C, G ∪ Q] ++ CR, CL ++ [C, (E ∪ F) \ C, F'] ++ CR, CL ++ [E ∪ F, F'] ++ CR])
      rfl rfl h₆
    simp only [List.cons_append, List.nil_append] at e₆
    rw [e₆, if_pos hCEF, smul_smul]
  · rw [if_neg hCEF] at h₆
    have e₆ := stateOp_whisk_zero x (u := []) (U := []) (fits_nil _) hv₆
      (T := [CL ++ [C, G ∪ Q] ++ CR, CL ++ [E ∪ P ∪ Q] ++ CR, CL ++ [E ∪ F, F'] ++ CR]) rfl rfl h₆
    simp only [List.cons_append, List.nil_append] at e₆
    rw [e₆, if_neg hCEF, smul_zero, smul_zero, zero_smul]

/-- **The second term**: it is present when the outgoing thin pigment comes from the thick
edge. -/
theorem stateOp_tripleSecondB (hx : Function.Injective x) (hP : P.card = 1) (hQ : Q.card = 1)
    (hC : C.card = 1) (hE : E.card = e) (hPQ : Disjoint P Q) (hEP : Disjoint E P)
    (hCG : Disjoint C G) (hGQ : Disjoint G Q) (hu : C ∪ G = E ∪ P) :
    stateOp (foamLoc x) (tripleSecondB K L e R)
        (single (pathOf [CL ++ [C, G ∪ Q] ++ CR, CL ++ [C, G, Q] ++ CR, CL ++ [E ∪ P, Q] ++ CR,
          CL ++ [E, P, Q] ++ CR, CL ++ [E, P ∪ Q] ++ CR]) 1) =
      ∑ F ∈ (P ∪ Q).powersetCard 1,
        (if C ⊆ E then (discriminant x Q P)⁻¹ * discriminant x F C else 0) •
          single (pathOf [CL ++ [C, G ∪ Q] ++ CR, CL ++ [C, (E ∪ F) \ C, (P ∪ Q) \ F] ++ CR,
            CL ++ [E ∪ F, (P ∪ Q) \ F] ++ CR, CL ++ [E, F, (P ∪ Q) \ F] ++ CR,
            CL ++ [E, P ∪ Q] ++ CR]) (1 : K) := by
  cases e with
  | zero =>
    have hCE : ¬ C ⊆ E := fun h => by
      have := Finset.card_le_card h
      omega
    simp only [tripleSecondB, map_zero, LinearMap.zero_apply, if_neg hCE, zero_smul,
      Finset.sum_const_zero]
  | succ f =>
    have hLC : (CL ++ [C]).map Finset.card = L ++ [1] := by simp [hL, hC]
    have hG : G.card = f + 1 := by
      have h := congrArg Finset.card hu
      rw [Finset.card_union_of_disjoint hCG, Finset.card_union_of_disjoint hEP] at h
      omega
    simp only [tripleSecondB, placed, stateOp_mul, LinearMap.comp_apply]
    have hu₁ : Fits (mergeWord (L ++ [1]) (f + 1) 1)
        ([CL ++ [C, G ∪ Q] ++ CR] ++ [CL ++ [C, G, Q] ++ CR]) := by
      have h := fits_mergeWord (L := L ++ [1]) (CL := CL ++ [C]) (CR := CR) G Q hG hQ
      simpa [List.append_assoc] using h
    have hv₁ : Fits (splitWord (L ++ [f + 1]) 1 1)
        ((CL ++ [E, P, Q] ++ CR) :: [CL ++ [E, P ∪ Q] ++ CR]) := by
      have h := fits_splitWord (L := L ++ [f + 1]) (CL := CL ++ [E]) (CR := CR) P Q hP hQ
      simpa [List.append_assoc] using h
    have h₁ := stateOp_squareToN (x := x) (R := 1 :: R) (CR := Q :: CR) hL (a := 1) (e := f) hEP
      hCG hu (by omega) hP hC
    by_cases hCE : C ⊆ E
    swap
    · rw [if_neg hCE] at h₁
      have e₁ := stateOp_whisk_zero x hu₁ hv₁
        (T := [CL ++ [C, G, Q] ++ CR, CL ++ [E ∪ P, Q] ++ CR, CL ++ [E, P, Q] ++ CR]) rfl rfl
        (m := squareToN K L 1 1 f (1 :: R)) (by simpa [List.append_assoc] using h₁)
      simp only [List.cons_append, List.nil_append] at e₁
      rw [e₁]
      simp [hCE]
    rw [if_pos hCE] at h₁
    have e₁ := stateOp_whisk_single x hu₁ hv₁
      (T := [CL ++ [C, G, Q] ++ CR, CL ++ [E ∪ P, Q] ++ CR, CL ++ [E, P, Q] ++ CR]) rfl rfl
      (T' := [CL ++ [C, G, Q] ++ CR, CL ++ [C, E \ C, P, Q] ++ CR, CL ++ [E, P, Q] ++ CR]) rfl rfl
      (m := squareToN K L 1 1 f (1 :: R)) (by simpa [List.append_assoc] using h₁)
    simp only [List.cons_append, List.nil_append] at e₁
    rw [e₁]
    simp only [if_pos hCE]
    obtain rfl : G = E \ C ∪ P := by
      rw [← sdiff_eq_of_union_eq hCG hu, Finset.union_sdiff_distrib,
        Finset.sdiff_eq_self_of_disjoint (hEP.symm.mono_right hCE)]
    set H := E \ C with hHdef
    have hH : H.card = f := by
      rw [Finset.card_sdiff_of_subset hCE]
      omega
    have hCH : Disjoint C H := Finset.disjoint_sdiff
    have hCH' : C ∪ H = E := Finset.union_sdiff_of_subset hCE
    have hHP : Disjoint H P := hEP.mono_left Finset.sdiff_subset
    have hH_PQ : Disjoint H (P ∪ Q) :=
      Finset.disjoint_union_right.2 ⟨hHP, hGQ.mono_left Finset.subset_union_left⟩
    have hPQc : (P ∪ Q).card = 1 + 1 := by rw [Finset.card_union_of_disjoint hPQ, hP, hQ]
    -- the seam crossing
    have hv₂ : Fits (splitWord L 1 f ++ splitWord (L ++ [f + 1]) 1 1)
        ((CL ++ [C, H, P, Q] ++ CR) ::
          [CL ++ [E, P, Q] ++ CR, CL ++ [E, P ∪ Q] ++ CR]) := by
      refine Fits.append (U := [CL ++ [C, H, P, Q] ++ CR]) (a := CL ++ [E, P, Q] ++ CR) ?_ hv₁
      have h := fits_splitWord (L := L) (CL := CL) (CR := P :: Q :: CR) C H hC hH
      rw [hCH'] at h
      simpa [List.append_assoc] using h
    have h₂ := stateOp_mergeCoassoc (x := x) (L := L ++ [1]) (R := R) (CR := CR) hLC hHP hGQ
    rw [hH, hP, hQ] at h₂
    have e₂ := stateOp_whisk_single x (u := []) (U := []) (fits_nil _) hv₂
      (T := [CL ++ [C, H ∪ P ∪ Q] ++ CR, CL ++ [C, H ∪ P, Q] ++ CR, CL ++ [C, H, P, Q] ++ CR])
      rfl rfl
      (T' := [CL ++ [C, H ∪ (P ∪ Q)] ++ CR, CL ++ [C, H, P ∪ Q] ++ CR, CL ++ [C, H, P, Q] ++ CR])
      (by simp [Finset.union_assoc]) rfl (m := mergeCoassoc K (L ++ [1]) f 1 1 R)
      (by simpa [List.append_assoc] using h₂)
    simp only [List.cons_append, List.nil_append] at e₂
    rw [e₂]
    -- the split moves below
    have hu₃ : Fits (mergeWord (L ++ [1]) f 2)
        ([CL ++ [C, H ∪ (P ∪ Q)] ++ CR] ++ [CL ++ [C, H, P ∪ Q] ++ CR]) := by
      have h := fits_mergeWord (L := L ++ [1]) (CL := CL ++ [C]) (CR := CR) H (P ∪ Q) hH hPQc
      simpa [List.append_assoc] using h
    have hu₄ : Fits (mergeWord (L ++ [1]) f 2 ++ mergeWord (L ++ [1, f]) 1 1)
        ([CL ++ [C, H ∪ (P ∪ Q)] ++ CR, CL ++ [C, H, P ∪ Q] ++ CR] ++
          [CL ++ [C, H, P, Q] ++ CR]) := by
      refine Fits.append (U := [CL ++ [C, H ∪ (P ∪ Q)] ++ CR]) (a := CL ++ [C, H, P ∪ Q] ++ CR)
        hu₃ ?_
      have h := fits_mergeWord (L := L ++ [1, f]) (CL := CL ++ [C, H]) (CR := CR) P Q hP hQ
      simpa [List.append_assoc] using h
    have h₄ := stateOp_interchange_splitSplit x (R := R) (CR := CR) hL hCH hPQ
    rw [hC, hH, hP, hQ, hCH'] at h₄
    have e₄ := stateOp_whisk_single x (v := []) (V := []) hu₄ (fits_nil _)
      (T := [CL ++ [C, H, P, Q] ++ CR, CL ++ [E, P, Q] ++ CR, CL ++ [E, P ∪ Q] ++ CR]) rfl rfl
      (T' := [CL ++ [C, H, P, Q] ++ CR, CL ++ [C, H, P ∪ Q] ++ CR, CL ++ [E, P ∪ Q] ++ CR])
      rfl rfl h₄
    simp only [List.cons_append, List.nil_append] at e₄
    rw [e₄]
    -- the digon disappears and appears
    have hLCH : (CL ++ [C, H]).map Finset.card = L ++ [1, f] := by simp [hL, hC, hH]
    have hv₅ : Fits (splitWord L 1 f)
        ((CL ++ [C, H, P ∪ Q] ++ CR) :: [CL ++ [E, P ∪ Q] ++ CR]) := by
      have h := fits_splitWord (L := L) (CL := CL) (CR := (P ∪ Q) :: CR) C H hC hH
      rw [hCH'] at h
      simpa [List.append_assoc] using h
    have e₅ := stateOp_whisk_smul x hu₃ hv₅
      (T := [CL ++ [C, H, P ∪ Q] ++ CR, CL ++ [C, H, P, Q] ++ CR, CL ++ [C, H, P ∪ Q] ++ CR])
      rfl rfl (T' := [CL ++ [C, H, P ∪ Q] ++ CR]) rfl rfl
      (m := pieceCell K (L ++ [1, f]) (.cap 1 1) R) (by
        have h := stateOp_cap x (L := L ++ [1, f]) (R := R) (CR := CR) hLCH hPQ
        rw [hP, hQ] at h
        simpa [List.append_assoc] using h)
    simp only [List.cons_append, List.nil_append] at e₅
    rw [e₅]
    simp only [map_smul]
    have e₆ := stateOp_whisk_sum x hu₃ hv₅
      (T := [CL ++ [C, H, P ∪ Q] ++ CR]) rfl rfl (I := (P ∪ Q).powersetCard 1)
      (T' := fun F => [CL ++ [C, H, P ∪ Q] ++ CR, CL ++ [C, H, F, (P ∪ Q) \ F] ++ CR,
        CL ++ [C, H, P ∪ Q] ++ CR]) (fun _ _ => rfl) (fun _ _ => rfl)
      (m := pieceCell K (L ++ [1, f]) (.cup 1 1) R) (by
        have h := stateOp_cup x (L := L ++ [1, f]) (R := R) (CR := CR) hLCH (a := 1) (b := 1) hPQc
        simpa [List.append_assoc] using h)
    simp only [List.cons_append, List.nil_append] at e₆
    rw [e₆]
    simp only [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun F hF => ?_
    obtain ⟨hFS, hFc⟩ := Finset.mem_powersetCard.1 hF
    set F' := (P ∪ Q) \ F with hF'def
    have hFF : Disjoint F F' := Finset.disjoint_sdiff
    have hFF' : F ∪ F' = P ∪ Q := Finset.union_sdiff_of_subset hFS
    have hF'c : F'.card = 1 := by
      rw [Finset.card_sdiff_of_subset hFS]
      omega
    have hHF : Disjoint H F := hH_PQ.mono_right hFS
    have hHFF : Disjoint (H ∪ F) F' :=
      Finset.disjoint_union_left.2 ⟨hH_PQ.mono_right Finset.sdiff_subset, hFF⟩
    have hu₇ : Fits (mergeWord (L ++ [1]) f 2 ++ mergeWord (L ++ [1, f]) 1 1)
        ([CL ++ [C, H ∪ (P ∪ Q)] ++ CR, CL ++ [C, H, P ∪ Q] ++ CR] ++
          [CL ++ [C, H, F, F'] ++ CR]) := by
      refine Fits.append (U := [CL ++ [C, H ∪ (P ∪ Q)] ++ CR]) (a := CL ++ [C, H, P ∪ Q] ++ CR)
        hu₃ ?_
      have h := fits_mergeWord (L := L ++ [1, f]) (CL := CL ++ [C, H]) (CR := CR) F F' hFc hF'c
      rw [hFF'] at h
      simpa [List.append_assoc] using h
    have h₇ := stateOp_interchangeInv_splitSplit x (R := R) (CR := CR) hL hCH hFF
    rw [hC, hH, hFc, hF'c, hCH', hFF'] at h₇
    have e₇ := stateOp_whisk_single x (v := []) (V := []) hu₇ (fits_nil _)
      (T := [CL ++ [C, H, F, F'] ++ CR, CL ++ [C, H, P ∪ Q] ++ CR, CL ++ [E, P ∪ Q] ++ CR]) rfl rfl
      (T' := [CL ++ [C, H, F, F'] ++ CR, CL ++ [E, F, F'] ++ CR, CL ++ [E, P ∪ Q] ++ CR])
      rfl rfl h₇
    simp only [List.cons_append, List.nil_append] at e₇
    rw [e₇]
    -- the seam crossing
    have hv₈ : Fits (splitWord (L ++ [f + 1]) 1 1)
        ((CL ++ [E, F, F'] ++ CR) :: [CL ++ [E, P ∪ Q] ++ CR]) := by
      have h := fits_splitWord (L := L ++ [f + 1]) (CL := CL ++ [E]) (CR := CR) F F' hFc hF'c
      rw [hFF'] at h
      simpa [List.append_assoc] using h
    have hv₉ : Fits (splitWord L 1 f ++ splitWord (L ++ [f + 1]) 1 1)
        ((CL ++ [C, H, F, F'] ++ CR) ::
          [CL ++ [E, F, F'] ++ CR, CL ++ [E, P ∪ Q] ++ CR]) := by
      refine Fits.append (U := [CL ++ [C, H, F, F'] ++ CR]) (a := CL ++ [E, F, F'] ++ CR) ?_ hv₈
      have h := fits_splitWord (L := L) (CL := CL) (CR := F :: F' :: CR) C H hC hH
      rw [hCH'] at h
      simpa [List.append_assoc] using h
    have h₉ := stateOp_mergeAssoc (x := x) (L := L ++ [1]) (R := R) (CR := CR) hLC hHF hHFF
    rw [hH, hFc, hF'c, hFF', show H ∪ F ∪ F' = H ∪ P ∪ Q by
      rw [Finset.union_assoc, hFF', Finset.union_assoc]] at h₉
    have e₉ := stateOp_whisk_single x (u := []) (U := []) (fits_nil _) hv₉
      (T := [CL ++ [C, H ∪ (P ∪ Q)] ++ CR, CL ++ [C, H, P ∪ Q] ++ CR,
        CL ++ [C, H, F, F'] ++ CR]) rfl rfl
      (T' := [CL ++ [C, H ∪ P ∪ Q] ++ CR, CL ++ [C, H ∪ F, F'] ++ CR, CL ++ [C, H, F, F'] ++ CR])
      (by simp [Finset.union_assoc]) rfl (m := mergeAssoc K (L ++ [1]) f 1 1 R)
      (by simpa [List.append_assoc] using h₉)
    simp only [List.cons_append, List.nil_append] at e₉
    rw [e₉]
    -- the thin edge leaves the thick one
    have hu₁₀ : Fits (mergeWord (L ++ [1]) (f + 1) 1)
        ([CL ++ [C, H ∪ P ∪ Q] ++ CR] ++ [CL ++ [C, H ∪ F, F'] ++ CR]) := by
      have h := fits_mergeWord (L := L ++ [1]) (CL := CL ++ [C]) (CR := CR) (H ∪ F) F'
        (a := f + 1) (by rw [Finset.card_union_of_disjoint hHF, hH, hFc]) hF'c
      rw [show H ∪ F ∪ F' = H ∪ P ∪ Q by
        rw [Finset.union_assoc, hFF', Finset.union_assoc]] at h
      simpa [List.append_assoc] using h
    have h₁₀ := stateOp_squareToI (x := x) (R := 1 :: R) (CR := F' :: CR) hL hx hCH hHF hC hH hFc
    rw [hCH'] at h₁₀
    have e₁₀ := stateOp_whisk_smul x hu₁₀ hv₈
      (T := [CL ++ [C, H ∪ F, F'] ++ CR, CL ++ [C, H, F, F'] ++ CR, CL ++ [E, F, F'] ++ CR])
      rfl rfl
      (T' := [CL ++ [C, H ∪ F, F'] ++ CR, CL ++ [E ∪ F, F'] ++ CR, CL ++ [E, F, F'] ++ CR])
      rfl rfl (m := squareToI K L 1 1 f (1 :: R)) (by simpa [List.append_assoc] using h₁₀)
    simp only [List.cons_append, List.nil_append] at e₁₀
    rw [e₁₀, smul_smul]
    by_cases hFC : Disjoint F C
    · rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hFC]
    · rw [discriminant_eq_zero x hFC, mul_zero, zero_smul, zero_smul]

/-- **The relation `R3KLR2` holds on paths.** -/
theorem stateOp_tripleB (hx : Function.Injective x) (hP : P.card = 1) (hQ : Q.card = 1)
    (hC : C.card = 1) (hE : E.card = e) (hPQ : Disjoint P Q) (hEP : Disjoint E P)
    (hCG : Disjoint C G) (hGQ : Disjoint G Q) (hu : C ∪ G = E ∪ P) :
    stateOp (foamLoc x) (tripleFirstB K n L e R - tripleSecondB K L e R - 1)
        (single (pathOf [CL ++ [C, G ∪ Q] ++ CR, CL ++ [C, G, Q] ++ CR, CL ++ [E ∪ P, Q] ++ CR,
          CL ++ [E, P, Q] ++ CR, CL ++ [E, P ∪ Q] ++ CR]) 1) = 0 := by
  have hne : P ≠ Q := fun e => by
    subst e
    rw [disjoint_self.1 hPQ] at hP
    simp at hP
  have hd : discriminant x Q P ≠ 0 := discriminant_ne_zero x hx hPQ.symm
  rw [map_sub, LinearMap.sub_apply, map_sub, LinearMap.sub_apply, stateOp_one, LinearMap.id_apply,
    stateOp_tripleFirstB hL hx hP hQ hC hE hPQ hEP hCG hGQ hu,
    stateOp_tripleSecondB hL hx hP hQ hC hE hPQ hEP hCG hGQ hu,
    powersetCard_one_union hP hQ, Finset.sum_pair hne, Finset.sum_pair hne,
    Finset.union_sdiff_cancel_left hPQ, sdiff_eq_of_union_eq hCG hu,
    if_pos (hu ▸ Finset.subset_union_left)]
  by_cases hCE : C ⊆ E
  · rw [if_pos (hCE.trans Finset.subset_union_left), if_pos hCE, if_pos hCE,
      mul_comm (discriminant x Q P)⁻¹]
    have hc : discriminant x Q C * (discriminant x Q P)⁻¹ -
        discriminant x P C * (discriminant x Q P)⁻¹ = 1 := by
      obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 hP
      obtain ⟨q, rfl⟩ := Finset.card_eq_one.1 hQ
      obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 hC
      rw [← sub_mul, show discriminant x {q} {c} - discriminant x {p} {c} = discriminant x {q} {p}
        by simp [discriminant], mul_inv_cancel₀ hd]
    rw [mul_comm (discriminant x Q P)⁻¹, add_sub_add_right_eq_sub, ← sub_smul, hc, one_smul,
      sub_self]
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 hP
    obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 hC
    have hcp : c = p := by
      have h : c ∈ E ∪ ({p} : Finset (Fin n)) := hu ▸ Finset.mem_union_left G (by simp)
      simpa using (Finset.mem_union.1 h).resolve_left fun h => hCE (by simpa using h)
    subst hcp
    rw [if_neg hCE, if_neg hCE, if_neg fun h => (Finset.mem_union.1 (h (by simp))).elim
      (fun h => hCE (by simpa using h)) fun h => Finset.disjoint_left.1 hPQ (by simp) h,
      mul_inv_cancel₀ hd]
    simp

end FoamCat.SymModel
