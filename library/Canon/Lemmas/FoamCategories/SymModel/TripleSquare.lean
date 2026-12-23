/-
The first relation between three thin edges holds in the colouring model.
-/
import Canon.FoamCategories.Foam.Relations
import Canon.Lemmas.FoamCategories.SymModel.InterchangeValue
import Canon.Lemmas.FoamCategories.SymModel.Square

/-!
# The relation `R3KLR1` on paths

Two thin edges leave a thick one and a thin one and are merged.  Both terms of the relation
carry such a path to combinations of the two paths that differ in the order of the thin pigments.

* `FoamCat.SymModel.stateOp_tripleFirstA`, `FoamCat.SymModel.stateOp_tripleSecondA`: the values
  of the terms.
* `FoamCat.SymModel.stateOp_tripleA`: the relation.
-/

namespace FoamCat.SymModel

open PresentedBicategory Finsupp

variable {n : ℕ} {K : Type*} [Field K] {x : Fin n → K}

/-- The parts of size one of two pigments. -/
theorem powersetCard_one_union {P Q : Finset (Fin n)} (hP : P.card = 1) (hQ : Q.card = 1) :
    (P ∪ Q).powersetCard 1 = {P, Q} := by
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 hP
  obtain ⟨q, rfl⟩ := Finset.card_eq_one.1 hQ
  ext F
  rw [Finset.mem_powersetCard, Finset.card_eq_one, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h, r, rfl⟩
    simpa using h
  · rintro (rfl | rfl) <;> exact ⟨by simp, _, rfl⟩

/-- The differences between two pigments add up along a third one. -/
theorem discriminant_sub_discriminant {A P Q : Finset (Fin n)} (hA : A.card = 1) (hP : P.card = 1)
    (hQ : Q.card = 1) : discriminant x A P - discriminant x A Q = discriminant x Q P := by
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hA
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 hP
  obtain ⟨q, rfl⟩ := Finset.card_eq_one.1 hQ
  simp [discriminant]

variable {L R : List ℕ} {CL CR : List (Finset (Fin n))} (hL : CL.map Finset.card = L)
  {e : ℕ} {A P Q E T : Finset (Fin n)}
include hL

/-- **The first term**: the thin pigments may change their order when both lie in the thick
edge. -/
theorem stateOp_tripleFirstA (hx : Function.Injective x) (hP : P.card = 1) (hQ : Q.card = 1)
    (hA : A.card = 1) (hE : E.card = e) (hPQ : Disjoint P Q) (hQT : Disjoint Q T)
    (hPE : Disjoint P E) (hEA : Disjoint E A) (hu : Q ∪ T = E ∪ A) :
    stateOp (foamLoc x) (tripleFirstA K n L e R)
        (single (pathOf [CL ++ [P ∪ Q, T] ++ CR, CL ++ [P, Q, T] ++ CR, CL ++ [P, E ∪ A] ++ CR,
          CL ++ [P, E, A] ++ CR, CL ++ [P ∪ E, A] ++ CR]) 1) =
      ∑ F ∈ (P ∪ Q).powersetCard 1,
        (if F ⊆ P ∪ E then discriminant x A P * (discriminant x Q P)⁻¹ else 0) •
          single (pathOf [CL ++ [P ∪ Q, T] ++ CR, CL ++ [F, (P ∪ Q) \ F, T] ++ CR,
            CL ++ [F, (P ∪ Q) \ F ∪ T] ++ CR, CL ++ [F, (P ∪ E) \ F, A] ++ CR,
            CL ++ [P ∪ E, A] ++ CR]) (1 : K) := by
  rw [tripleFirstA]
  have hT : T.card = e := by
    have h := congrArg Finset.card hu
    rw [Finset.card_union_of_disjoint hQT, Finset.card_union_of_disjoint hEA] at h
    omega
  have hS : (P ∪ E).card = 1 + e := by rw [Finset.card_union_of_disjoint hPE, hP, hE]
  by_cases hAP : Disjoint A P
  swap
  · rw [discriminant_eq_zero x hAP]
    simp only [zero_mul, ite_self, zero_smul, Finset.sum_const_zero]
    split_ifs with hn
    · simp only [stateOp_mul, LinearMap.comp_apply]
      have hu₁ : Fits (mergeWord L 1 1 ++ splitWord (L ++ [1]) 1 e)
          ([CL ++ [P ∪ Q, T] ++ CR, CL ++ [P, Q, T] ++ CR] ++ [CL ++ [P, E ∪ A] ++ CR]) := by
        refine Fits.append (U := [CL ++ [P ∪ Q, T] ++ CR]) (a := CL ++ [P, Q, T] ++ CR) ?_ ?_
        · have h := fits_mergeWord (L := L) (CL := CL) (CR := T :: CR) P Q hP hQ
          simpa [List.append_assoc] using h
        · have h := fits_splitWord (L := L ++ [1]) (CL := CL ++ [P]) (CR := CR) Q T hQ hT
          rw [hu] at h
          simpa [List.append_assoc] using h
      have e₁ := stateOp_whisk_smul x (v := []) (V := []) hu₁ (fits_nil _)
        (T := [CL ++ [P, E ∪ A] ++ CR, CL ++ [P, E, A] ++ CR, CL ++ [P ∪ E, A] ++ CR]) rfl rfl
        (T' := [CL ++ [P, E ∪ A] ++ CR, CL ++ [P ∪ E ∪ A] ++ CR, CL ++ [P ∪ E, A] ++ CR]) rfl rfl
        (stateOp_squareToI (R := R) hL hx hPE hEA hP hE hA)
      simp only [List.cons_append, List.nil_append] at e₁
      rw [e₁, discriminant_eq_zero x hAP]
      simp
    · simp
  have hSA : Disjoint (P ∪ E) A := Finset.disjoint_union_left.2 ⟨hAP.symm, hEA⟩
  have hall : P ∪ Q ∪ T = P ∪ E ∪ A := by rw [Finset.union_assoc, hu, Finset.union_assoc]
  have hPQT : Disjoint (P ∪ Q) T := by
    refine Finset.disjoint_union_left.2 ⟨?_, hQT⟩
    refine (Finset.disjoint_union_right.2 ⟨hPE, hAP.symm⟩).mono_right ?_
    exact hu ▸ Finset.subset_union_right
  have hPQc : (P ∪ Q).card = 2 := by rw [Finset.card_union_of_disjoint hPQ, hP, hQ]
  rw [if_pos (by
    have h := (Finset.card_le_univ (P ∪ Q ∪ T)).trans (Fintype.card_fin n).le
    rw [Finset.card_union_of_disjoint hPQT, hPQc, hT] at h
    omega)]
  simp only [placed, stateOp_mul, LinearMap.comp_apply]
  -- the thin edge joins the thick one
  have hu₁ : Fits (mergeWord L 1 1 ++ splitWord (L ++ [1]) 1 e)
      ([CL ++ [P ∪ Q, T] ++ CR, CL ++ [P, Q, T] ++ CR] ++ [CL ++ [P, E ∪ A] ++ CR]) := by
    refine Fits.append (U := [CL ++ [P ∪ Q, T] ++ CR]) (a := CL ++ [P, Q, T] ++ CR) ?_ ?_
    · have h := fits_mergeWord (L := L) (CL := CL) (CR := T :: CR) P Q hP hQ
      simpa [List.append_assoc] using h
    · have h := fits_splitWord (L := L ++ [1]) (CL := CL ++ [P]) (CR := CR) Q T hQ hT
      rw [hu] at h
      simpa [List.append_assoc] using h
  have e₁ := stateOp_whisk_smul x (v := []) (V := []) hu₁ (fits_nil _)
    (T := [CL ++ [P, E ∪ A] ++ CR, CL ++ [P, E, A] ++ CR, CL ++ [P ∪ E, A] ++ CR]) rfl rfl
    (T' := [CL ++ [P, E ∪ A] ++ CR, CL ++ [P ∪ E ∪ A] ++ CR, CL ++ [P ∪ E, A] ++ CR]) rfl rfl
    (stateOp_squareToI (R := R) hL hx hPE hEA hP hE hA)
  simp only [List.cons_append, List.nil_append] at e₁
  rw [e₁]
  simp only [map_smul]
  -- the seam crossing
  have hu₂ : Fits (mergeWord L 1 1) ([CL ++ [P ∪ Q, T] ++ CR] ++ [CL ++ [P, Q, T] ++ CR]) := by
    have h := fits_mergeWord (L := L) (CL := CL) (CR := T :: CR) P Q hP hQ
    simpa [List.append_assoc] using h
  have hv₂ : Fits (mergeWord L (e + 1) 1)
      ((CL ++ [P ∪ E ∪ A] ++ CR) :: [CL ++ [P ∪ E, A] ++ CR]) :=
    fits_mergeWord (P ∪ E) A (by omega) hA
  have h₂ := stateOp_coassoc x (L := L) (R := R) (CR := CR) hL hPQ hPQT
  rw [hP, hQ, hT, hall, hu] at h₂
  have e₂ := stateOp_whisk_single x hu₂ hv₂
    (T := [CL ++ [P, Q, T] ++ CR, CL ++ [P, E ∪ A] ++ CR, CL ++ [P ∪ E ∪ A] ++ CR]) rfl rfl
    (T' := [CL ++ [P, Q, T] ++ CR, CL ++ [P ∪ Q, T] ++ CR, CL ++ [P ∪ E ∪ A] ++ CR]) rfl rfl h₂
  simp only [List.cons_append, List.nil_append] at e₂
  rw [e₂]
  -- the digon disappears
  have hv₃ : Fits (splitWord L 2 e ++ mergeWord L (e + 1) 1)
      ((CL ++ [P ∪ Q, T] ++ CR) :: [CL ++ [P ∪ E ∪ A] ++ CR, CL ++ [P ∪ E, A] ++ CR]) := by
    refine Fits.append (U := [CL ++ [P ∪ Q, T] ++ CR]) (a := CL ++ [P ∪ E ∪ A] ++ CR) ?_
      (fits_mergeWord (P ∪ E) A (by omega) hA)
    have h := fits_splitWord (L := L) (CL := CL) (CR := CR) (P ∪ Q) T hPQc hT
    rwa [hall] at h
  have e₃ := stateOp_whisk_smul x (u := []) (U := []) (fits_nil _) hv₃
    (T := [CL ++ [P ∪ Q, T] ++ CR, CL ++ [P, Q, T] ++ CR, CL ++ [P ∪ Q, T] ++ CR]) rfl rfl
    (T' := [CL ++ [P ∪ Q, T] ++ CR]) rfl rfl
    (m := pieceCell K L (.cap 1 1) (e :: R)) (by
      have h := stateOp_cap x (L := L) (R := e :: R) (CR := T :: CR) hL hPQ
      rw [hP, hQ] at h
      simpa [List.append_assoc] using h)
  simp only [List.cons_append, List.nil_append] at e₃
  rw [e₃]
  simp only [map_smul]
  -- the digon appears
  have e₄ := stateOp_whisk_sum x (u := []) (U := []) (fits_nil _) hv₃
    (T := [CL ++ [P ∪ Q, T] ++ CR]) rfl rfl (I := (P ∪ Q).powersetCard 1)
    (T' := fun F => [CL ++ [P ∪ Q, T] ++ CR, CL ++ [F, (P ∪ Q) \ F, T] ++ CR,
      CL ++ [P ∪ Q, T] ++ CR]) (fun _ _ => rfl) (fun _ _ => rfl)
    (m := pieceCell K L (.cup 1 1) (e :: R)) (by
      have h := stateOp_cup x (L := L) (R := e :: R) (CR := T :: CR) hL (a := 1) (b := 1) hPQc
      simpa [List.append_assoc] using h)
  simp only [List.cons_append, List.nil_append] at e₄
  rw [e₄]
  simp only [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun F hF => ?_
  obtain ⟨hFS, hFc⟩ := Finset.mem_powersetCard.1 hF
  set G := (P ∪ Q) \ F with hGdef
  have hFG : Disjoint F G := Finset.disjoint_sdiff
  have hFG' : F ∪ G = P ∪ Q := Finset.union_sdiff_of_subset hFS
  have hG : G.card = 1 := by
    rw [Finset.card_sdiff_of_subset hFS]
    omega
  have hFGT : Disjoint (F ∪ G) T := by rwa [hFG']
  have hGT : Disjoint G T := hFGT.mono_left Finset.subset_union_right
  have hFT : Disjoint F T := hFGT.mono_left Finset.subset_union_left
  have hall' : F ∪ (G ∪ T) = P ∪ E ∪ A := by rw [← Finset.union_assoc, hFG', hall]
  have hu₅ : Fits (mergeWord L 1 1) ([CL ++ [P ∪ Q, T] ++ CR] ++ [CL ++ [F, G, T] ++ CR]) := by
    have h := fits_mergeWord (L := L) (CL := CL) (CR := T :: CR) F G hFc hG
    rw [hFG'] at h
    simpa [List.append_assoc] using h
  have h₅ := stateOp_assoc x (L := L) (R := R) (CR := CR) hL hFG hFGT
  rw [hFc, hG, hT, hFG', hall] at h₅
  have e₅ := stateOp_whisk_single x hu₅ hv₂
    (T := [CL ++ [F, G, T] ++ CR, CL ++ [P ∪ Q, T] ++ CR, CL ++ [P ∪ E ∪ A] ++ CR]) rfl rfl
    (T' := [CL ++ [F, G, T] ++ CR, CL ++ [F, G ∪ T] ++ CR, CL ++ [P ∪ E ∪ A] ++ CR]) rfl rfl h₅
  simp only [List.cons_append, List.nil_append] at e₅
  rw [e₅]
  -- the thin edge leaves
  have hu₆ : Fits (mergeWord L 1 1 ++ splitWord (L ++ [1]) 1 e)
      ([CL ++ [P ∪ Q, T] ++ CR, CL ++ [F, G, T] ++ CR] ++ [CL ++ [F, G ∪ T] ++ CR]) := by
    refine Fits.append (U := [CL ++ [P ∪ Q, T] ++ CR]) (a := CL ++ [F, G, T] ++ CR) hu₅ ?_
    have h := fits_splitWord (L := L ++ [1]) (CL := CL ++ [F]) (CR := CR) G T hG hT
    simpa [List.append_assoc] using h
  have h₆ := stateOp_squareToN (x := x) (R := R) (CR := CR) hL (a := 1) (e := e) hSA
    (Finset.disjoint_union_right.2 ⟨hFG, hFT⟩) hall' hS hA hFc
  by_cases hFPE : F ⊆ P ∪ E
  · rw [if_pos hFPE] at h₆
    have e₆ := stateOp_whisk_single x (v := []) (V := []) hu₆ (fits_nil _)
      (T := [CL ++ [F, G ∪ T] ++ CR, CL ++ [P ∪ E ∪ A] ++ CR, CL ++ [P ∪ E, A] ++ CR]) rfl rfl
      (T' := [CL ++ [F, G ∪ T] ++ CR, CL ++ [F, (P ∪ E) \ F, A] ++ CR, CL ++ [P ∪ E, A] ++ CR])
      rfl rfl h₆
    simp only [List.cons_append, List.nil_append] at e₆
    rw [e₆, if_pos hFPE, smul_smul]
  · rw [if_neg hFPE] at h₆
    have e₆ := stateOp_whisk_zero x (v := []) (V := []) hu₆ (fits_nil _)
      (T := [CL ++ [F, G ∪ T] ++ CR, CL ++ [P ∪ E ∪ A] ++ CR, CL ++ [P ∪ E, A] ++ CR]) rfl rfl h₆
    simp only [List.cons_append, List.nil_append] at e₆
    rw [e₆, if_neg hFPE, smul_zero, smul_zero, zero_smul]

/-- **The second term**: it is present when the middle thin pigment comes from the thick
edge. -/
theorem stateOp_tripleSecondA (hx : Function.Injective x) (hP : P.card = 1) (hQ : Q.card = 1)
    (hA : A.card = 1) (hE : E.card = e) (hPQ : Disjoint P Q) (hQT : Disjoint Q T)
    (hPE : Disjoint P E) (hEA : Disjoint E A) (hu : Q ∪ T = E ∪ A) :
    stateOp (foamLoc x) (tripleSecondA K L e R)
        (single (pathOf [CL ++ [P ∪ Q, T] ++ CR, CL ++ [P, Q, T] ++ CR, CL ++ [P, E ∪ A] ++ CR,
          CL ++ [P, E, A] ++ CR, CL ++ [P ∪ E, A] ++ CR]) 1) =
      ∑ F ∈ (P ∪ Q).powersetCard 1,
        (if Q ⊆ E then (discriminant x Q P)⁻¹ * discriminant x A ((P ∪ Q) \ F) else 0) •
          single (pathOf [CL ++ [P ∪ Q, T] ++ CR, CL ++ [F, (P ∪ Q) \ F, T] ++ CR,
            CL ++ [F, (P ∪ Q) \ F ∪ T] ++ CR, CL ++ [F, (P ∪ E) \ F, A] ++ CR,
            CL ++ [P ∪ E, A] ++ CR]) (1 : K) := by
  cases e with
  | zero =>
    have hQE : ¬ Q ⊆ E := fun h => by
      have := Finset.card_le_card h
      omega
    simp only [tripleSecondA, map_zero, LinearMap.zero_apply, if_neg hQE, zero_smul,
      Finset.sum_const_zero]
  | succ f =>
    have hLP : (CL ++ [P]).map Finset.card = L ++ [1] := by simp [hL, hP]
    simp only [tripleSecondA, placed, stateOp_mul, LinearMap.comp_apply]
    have hE' : E.card = 1 + f := by omega
    have hu₁ : Fits (mergeWord L 1 1) ([CL ++ [P ∪ Q, T] ++ CR] ++ [CL ++ [P, Q, T] ++ CR]) := by
      have h := fits_mergeWord (L := L) (CL := CL) (CR := T :: CR) P Q hP hQ
      simpa [List.append_assoc] using h
    have hv₁ : Fits (splitWord L 1 (f + 1))
        ((CL ++ [P, E, A] ++ CR) :: [CL ++ [P ∪ E, A] ++ CR]) := by
      have h := fits_splitWord (L := L) (CL := CL) (CR := A :: CR) P E hP hE
      simpa [List.append_assoc] using h
    have h₁ := stateOp_squareToN (x := x) (R := R) (CR := CR) hLP (a := 1) (e := f) hEA hQT hu
      hE' hA hQ
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h₁
    by_cases hQE : Q ⊆ E
    swap
    · rw [if_neg hQE] at h₁
      have e₁ := stateOp_whisk_zero x hu₁ hv₁
        (T := [CL ++ [P, Q, T] ++ CR, CL ++ [P, E ∪ A] ++ CR, CL ++ [P, E, A] ++ CR]) rfl rfl
        (m := squareToN K (L ++ [1]) 1 1 f R) (by simpa [List.append_assoc] using h₁)
      simp only [List.cons_append, List.nil_append] at e₁
      rw [e₁]
      simp [hQE]
    rw [if_pos hQE] at h₁
    have e₁ := stateOp_whisk_single x hu₁ hv₁
      (T := [CL ++ [P, Q, T] ++ CR, CL ++ [P, E ∪ A] ++ CR, CL ++ [P, E, A] ++ CR]) rfl rfl
      (T' := [CL ++ [P, Q, T] ++ CR, CL ++ [P, Q, E \ Q, A] ++ CR, CL ++ [P, E, A] ++ CR]) rfl rfl
      (m := squareToN K (L ++ [1]) 1 1 f R) (by simpa [List.append_assoc] using h₁)
    simp only [List.cons_append, List.nil_append] at e₁
    rw [e₁]
    simp only [if_pos hQE]
    obtain rfl : T = E \ Q ∪ A := by
      rw [← sdiff_eq_of_union_eq hQT hu, Finset.union_sdiff_distrib,
        Finset.sdiff_eq_self_of_disjoint (hEA.symm.mono_right hQE)]
    set H := E \ Q with hHdef
    have hH : H.card = f := by
      rw [Finset.card_sdiff_of_subset hQE]
      omega
    have hQH : Disjoint Q H := Finset.disjoint_sdiff
    have hQH' : Q ∪ H = E := Finset.union_sdiff_of_subset hQE
    have hHA : Disjoint H A := hEA.mono_left Finset.sdiff_subset
    have hPQH : Disjoint (P ∪ Q) H :=
      Finset.disjoint_union_left.2 ⟨hPE.mono_right Finset.sdiff_subset, hQH⟩
    have hPQc : (P ∪ Q).card = 2 := by rw [Finset.card_union_of_disjoint hPQ, hP, hQ]
    have hall : P ∪ Q ∪ H = P ∪ E := by rw [Finset.union_assoc, hQH']
    -- the seam crossing
    have hu₂ : Fits (mergeWord L 1 1 ++ mergeWord (L ++ [1, 1]) f 1)
        ([CL ++ [P ∪ Q, H ∪ A] ++ CR, CL ++ [P, Q, H ∪ A] ++ CR] ++
          [CL ++ [P, Q, H, A] ++ CR]) := by
      refine Fits.append (U := [CL ++ [P ∪ Q, H ∪ A] ++ CR]) (a := CL ++ [P, Q, H ∪ A] ++ CR)
        hu₁ ?_
      have h := fits_mergeWord (L := L ++ [1, 1]) (CL := CL ++ [P, Q]) (CR := CR) H A hH hA
      simpa [List.append_assoc] using h
    have h₂ := stateOp_coassoc x (L := L) (R := 1 :: R) (CR := A :: CR) hL hPQ hPQH
    rw [hP, hQ, hH, hall, hQH'] at h₂
    have e₂ := stateOp_whisk_single x (v := []) (V := []) hu₂ (fits_nil _)
      (T := [CL ++ [P, Q, H, A] ++ CR, CL ++ [P, E, A] ++ CR, CL ++ [P ∪ E, A] ++ CR]) rfl rfl
      (T' := [CL ++ [P, Q, H, A] ++ CR, CL ++ [P ∪ Q, H, A] ++ CR, CL ++ [P ∪ E, A] ++ CR])
      rfl rfl (m := pieceCell K L (.coassoc 1 1 f) (1 :: R))
      (by simpa [List.append_assoc] using h₂)
    simp only [List.cons_append, List.nil_append] at e₂
    rw [e₂]
    -- the split moves above
    have hv₃ : Fits (splitWord L 2 f)
        ((CL ++ [P ∪ Q, H, A] ++ CR) :: [CL ++ [P ∪ E, A] ++ CR]) := by
      have h := fits_splitWord (L := L) (CL := CL) (CR := A :: CR) (P ∪ Q) H hPQc hH
      rw [hall] at h
      simpa [List.append_assoc] using h
    have h₃ := stateOp_interchangeInv_splitMerge x (R := R) (CR := CR) hL hPQ hHA
    rw [hP, hQ, hH, hA] at h₃
    have e₃ := stateOp_whisk_single x hu₁ hv₃
      (T := [CL ++ [P, Q, H ∪ A] ++ CR, CL ++ [P, Q, H, A] ++ CR, CL ++ [P ∪ Q, H, A] ++ CR])
      rfl rfl
      (T' := [CL ++ [P, Q, H ∪ A] ++ CR, CL ++ [P ∪ Q, H ∪ A] ++ CR, CL ++ [P ∪ Q, H, A] ++ CR])
      rfl rfl h₃
    simp only [List.cons_append, List.nil_append] at e₃
    rw [e₃]
    -- the digon disappears and appears
    have hv₄ : Fits (mergeWord (L ++ [2]) f 1 ++ splitWord L 2 f)
        ((CL ++ [P ∪ Q, H ∪ A] ++ CR) ::
          [CL ++ [P ∪ Q, H, A] ++ CR, CL ++ [P ∪ E, A] ++ CR]) := by
      refine Fits.append (U := [CL ++ [P ∪ Q, H ∪ A] ++ CR]) (a := CL ++ [P ∪ Q, H, A] ++ CR) ?_
        hv₃
      have h := fits_mergeWord (L := L ++ [2]) (CL := CL ++ [P ∪ Q]) (CR := CR) H A hH hA
      simpa [List.append_assoc] using h
    have e₄ := stateOp_whisk_smul x (u := []) (U := []) (fits_nil _) hv₄
      (T := [CL ++ [P ∪ Q, H ∪ A] ++ CR, CL ++ [P, Q, H ∪ A] ++ CR,
        CL ++ [P ∪ Q, H ∪ A] ++ CR]) rfl rfl (T' := [CL ++ [P ∪ Q, H ∪ A] ++ CR]) rfl rfl
      (m := pieceCell K L (.cap 1 1) ((f + 1) :: R)) (by
        have h := stateOp_cap x (L := L) (R := (f + 1) :: R) (CR := (H ∪ A) :: CR) hL hPQ
        rw [hP, hQ] at h
        simpa [List.append_assoc] using h)
    simp only [List.cons_append, List.nil_append] at e₄
    rw [e₄]
    simp only [map_smul]
    have e₅ := stateOp_whisk_sum x (u := []) (U := []) (fits_nil _) hv₄
      (T := [CL ++ [P ∪ Q, H ∪ A] ++ CR]) rfl rfl (I := (P ∪ Q).powersetCard 1)
      (T' := fun F => [CL ++ [P ∪ Q, H ∪ A] ++ CR, CL ++ [F, (P ∪ Q) \ F, H ∪ A] ++ CR,
        CL ++ [P ∪ Q, H ∪ A] ++ CR]) (fun _ _ => rfl) (fun _ _ => rfl)
      (m := pieceCell K L (.cup 1 1) ((f + 1) :: R)) (by
        have h := stateOp_cup x (L := L) (R := (f + 1) :: R) (CR := (H ∪ A) :: CR) hL (a := 1)
          (b := 1) hPQc
        simpa [List.append_assoc] using h)
    simp only [List.cons_append, List.nil_append] at e₅
    rw [e₅]
    simp only [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun F hF => ?_
    obtain ⟨hFS, hFc⟩ := Finset.mem_powersetCard.1 hF
    set G := (P ∪ Q) \ F with hGdef
    have hFG : Disjoint F G := Finset.disjoint_sdiff
    have hFG' : F ∪ G = P ∪ Q := Finset.union_sdiff_of_subset hFS
    have hG : G.card = 1 := by
      rw [Finset.card_sdiff_of_subset hFS]
      omega
    have hFGH : Disjoint (F ∪ G) H := by rwa [hFG']
    have hGH : Disjoint G H := hFGH.mono_left Finset.subset_union_right
    have hFH : Disjoint F H := hFGH.mono_left Finset.subset_union_left
    have hrest : (P ∪ E) \ F = G ∪ H :=
      sdiff_eq_of_union_eq (Finset.disjoint_union_right.2 ⟨hFG, hFH⟩)
        (by rw [← Finset.union_assoc, hFG', hall])
    have hu₆ : Fits (mergeWord L 1 1)
        ([CL ++ [P ∪ Q, H ∪ A] ++ CR] ++ [CL ++ [F, G, H ∪ A] ++ CR]) := by
      have h := fits_mergeWord (L := L) (CL := CL) (CR := (H ∪ A) :: CR) F G hFc hG
      rw [hFG'] at h
      simpa [List.append_assoc] using h
    have h₆ := stateOp_interchange_splitMerge x (R := R) (CR := CR) hL hFG hHA
    rw [hFc, hG, hH, hA, hFG'] at h₆
    have e₆ := stateOp_whisk_single x hu₆ hv₃
      (T := [CL ++ [F, G, H ∪ A] ++ CR, CL ++ [P ∪ Q, H ∪ A] ++ CR, CL ++ [P ∪ Q, H, A] ++ CR])
      rfl rfl
      (T' := [CL ++ [F, G, H ∪ A] ++ CR, CL ++ [F, G, H, A] ++ CR, CL ++ [P ∪ Q, H, A] ++ CR])
      rfl rfl h₆
    simp only [List.cons_append, List.nil_append] at e₆
    rw [e₆]
    -- the seam crossing
    have hu₇ : Fits (mergeWord L 1 1 ++ mergeWord (L ++ [1, 1]) f 1)
        ([CL ++ [P ∪ Q, H ∪ A] ++ CR, CL ++ [F, G, H ∪ A] ++ CR] ++
          [CL ++ [F, G, H, A] ++ CR]) := by
      refine Fits.append (U := [CL ++ [P ∪ Q, H ∪ A] ++ CR]) (a := CL ++ [F, G, H ∪ A] ++ CR)
        hu₆ ?_
      have h := fits_mergeWord (L := L ++ [1, 1]) (CL := CL ++ [F, G]) (CR := CR) H A hH hA
      simpa [List.append_assoc] using h
    have h₇ := stateOp_assoc x (L := L) (R := 1 :: R) (CR := A :: CR) hL hFG hFGH
    rw [hFc, hG, hH, hFG', hall] at h₇
    have e₇ := stateOp_whisk_single x (v := []) (V := []) hu₇ (fits_nil _)
      (T := [CL ++ [F, G, H, A] ++ CR, CL ++ [P ∪ Q, H, A] ++ CR, CL ++ [P ∪ E, A] ++ CR]) rfl rfl
      (T' := [CL ++ [F, G, H, A] ++ CR, CL ++ [F, G ∪ H, A] ++ CR, CL ++ [P ∪ E, A] ++ CR])
      rfl rfl (m := pieceCell K L (.assoc 1 1 f) (1 :: R))
      (by simpa [List.append_assoc] using h₇)
    simp only [List.cons_append, List.nil_append] at e₇
    rw [e₇]
    -- the thin edge joins the rest of the thick one
    have hLF : (CL ++ [F]).map Finset.card = L ++ [1] := by simp [hL, hFc]
    have hv₈ : Fits (splitWord L 1 (f + 1))
        ((CL ++ [F, G ∪ H, A] ++ CR) :: [CL ++ [P ∪ E, A] ++ CR]) := by
      have h := fits_splitWord (L := L) (CL := CL) (CR := A :: CR) F (G ∪ H) hFc
        (b := f + 1) (by rw [Finset.card_union_of_disjoint hGH, hG, hH, Nat.add_comm])
      rw [← Finset.union_assoc, hFG', hall] at h
      simpa [List.append_assoc] using h
    have h₈ := stateOp_squareToI (x := x) (R := R) (CR := CR) hLF hx hGH hHA hG hH hA
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h₈
    have e₈ := stateOp_whisk_smul x hu₆ hv₈
      (T := [CL ++ [F, G, H ∪ A] ++ CR, CL ++ [F, G, H, A] ++ CR, CL ++ [F, G ∪ H, A] ++ CR])
      rfl rfl
      (T' := [CL ++ [F, G, H ∪ A] ++ CR, CL ++ [F, G ∪ H ∪ A] ++ CR, CL ++ [F, G ∪ H, A] ++ CR])
      rfl rfl (m := squareToI K (L ++ [1]) 1 1 f R) (by simpa [List.append_assoc] using h₈)
    simp only [List.cons_append, List.nil_append] at e₈
    rw [e₈, smul_smul, hrest, ← Finset.union_assoc]

/-- **The relation `R3KLR1` holds on paths.** -/
theorem stateOp_tripleA (hx : Function.Injective x) (hP : P.card = 1) (hQ : Q.card = 1)
    (hA : A.card = 1) (hE : E.card = e) (hPQ : Disjoint P Q) (hQT : Disjoint Q T)
    (hPE : Disjoint P E) (hEA : Disjoint E A) (hu : Q ∪ T = E ∪ A) :
    stateOp (foamLoc x) (tripleFirstA K n L e R - tripleSecondA K L e R - 1)
        (single (pathOf [CL ++ [P ∪ Q, T] ++ CR, CL ++ [P, Q, T] ++ CR, CL ++ [P, E ∪ A] ++ CR,
          CL ++ [P, E, A] ++ CR, CL ++ [P ∪ E, A] ++ CR]) 1) = 0 := by
  have hne : P ≠ Q := fun e => by
    subst e
    rw [disjoint_self.1 hPQ] at hP
    simp at hP
  have hd : discriminant x Q P ≠ 0 := discriminant_ne_zero x hx hPQ.symm
  rw [map_sub, LinearMap.sub_apply, map_sub, LinearMap.sub_apply, stateOp_one, LinearMap.id_apply,
    stateOp_tripleFirstA hL hx hP hQ hA hE hPQ hQT hPE hEA hu,
    stateOp_tripleSecondA hL hx hP hQ hA hE hPQ hQT hPE hEA hu,
    powersetCard_one_union hP hQ, Finset.sum_pair hne, Finset.sum_pair hne,
    Finset.union_sdiff_cancel_left hPQ, Finset.union_sdiff_cancel_left hPE, hu,
    Finset.union_sdiff_cancel_right hPQ, if_pos Finset.subset_union_left]
  have hQiff : Q ⊆ P ∪ E ↔ Q ⊆ E :=
    ⟨fun h q hq => (Finset.mem_union.1 (h hq)).resolve_left
      fun hqP => Finset.disjoint_left.1 hPQ hqP hq, fun h => h.trans Finset.subset_union_right⟩
  by_cases hQE : Q ⊆ E
  · rw [if_pos (hQiff.2 hQE), if_pos hQE, if_pos hQE, mul_comm (discriminant x Q P)⁻¹]
    have hc : discriminant x A P * (discriminant x Q P)⁻¹ -
        discriminant x A Q * (discriminant x Q P)⁻¹ = 1 := by
      rw [← sub_mul, discriminant_sub_discriminant hA hP hQ, mul_inv_cancel₀ hd]
    rw [mul_comm (discriminant x Q P)⁻¹, add_sub_add_right_eq_sub, ← sub_smul, hc, one_smul,
      sub_self]
  · rw [if_neg (mt hQiff.1 hQE), if_neg hQE, if_neg hQE]
    obtain ⟨q, rfl⟩ := Finset.card_eq_one.1 hQ
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hA
    have hqa : q = a := by
      have h : q ∈ E ∪ ({a} : Finset (Fin n)) := hu ▸ Finset.mem_union_left T (by simp)
      simpa using (Finset.mem_union.1 h).resolve_left fun h => hQE (by simpa using h)
    subst hqa
    rw [mul_inv_cancel₀ hd]
    simp

end FoamCat.SymModel
