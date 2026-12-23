/-
The relations of decorations hold in the colouring model.
-/
import Canon.FoamCategories.Foam.Relations
import Canon.Lemmas.FoamCategories.SymModel.ColouredWord
import Canon.Lemmas.FoamCategories.SymModel.Digon
import Canon.Lemmas.FoamCategories.SymModel.ElemBlister
import Canon.Lemmas.FoamCategories.SymModel.SeamSound

/-!
# Decorations in the colouring model

* `FoamCat.SymModel.stateOp_decorationRel`: dot migration and the two blister relations vanish
  on the paths.
* `FoamCat.SymModel.stateOp_nilHeckeFoamRel`: so do the two thick nilHecke relations.
-/

namespace FoamCat.SymModel

open PresentedBicategory Finsupp JacobiTrudi

variable {n : ℕ} {K : Type*} [Field K] {x : Fin n → K}

/-- With a first row of full width, removing it takes one from every column. -/
theorem colLengths_succ {b : ℕ} (α : Fin (b + 1) → ℕ) (j : Fin (α 0)) :
    colLengths α (α 0) j = colLengths (Fin.tail α) (α 0) j + 1 := by
  simp only [colLengths, Finset.card_filter, Fin.sum_univ_succ, if_pos j.isLt, Fin.tail]
  rw [Nat.add_comm]
  simp
  rfl

variable {L R : List ℕ} {CL CR : List (Finset (Fin n))} (hL : CL.map Finset.card = L)
include hL

/-- Dot migration across a split. -/
theorem stateOp_dotMigration {A B : Finset (Fin n)} {a b : ℕ} (hAB : Disjoint A B)
    (hA : A.card = a) (hB : B.card = b) (j : Fin (a + b)) :
    stateOp (foamLoc x)
        (whisk K (splitWord L a b) [] (facetDecor K L (a + b) R (MvPolynomial.X j)) -
          ∑ i ∈ Finset.range ((j : ℕ) + 2),
            whisk K [] (splitWord L a b)
              (facetDecor K L a (b :: R) (elemSymm K a i) *
                facetDecor K (L ++ [a]) b R (elemSymm K b ((j : ℕ) + 1 - (i : ℤ)))))
        (single (pathOf [CL ++ [A, B] ++ CR, CL ++ [A ∪ B] ++ CR]) 1) = 0 := by
  have hS : (A ∪ B).card = a + b := by rw [Finset.card_union_of_disjoint hAB, hA, hB]
  have hs := fits_splitWord (L := L) (CL := CL) (CR := CR) A B hA hB
  rw [map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply, sub_eq_zero]
  have e₁ := stateOp_whisk_smul x (v := []) (U := [CL ++ [A, B] ++ CR]) (V := []) hs (fits_nil _)
    (T := [CL ++ [A ∪ B] ++ CR]) rfl rfl (T' := [CL ++ [A ∪ B] ++ CR]) rfl rfl
    (stateOp_facetDecor x (R := R) hL hS (MvPolynomial.X j))
  simp only [List.cons_append, List.nil_append] at e₁
  rw [e₁]
  have e₂ : ∀ i : ℕ, stateOp (foamLoc x) (whisk K [] (splitWord L a b)
      (facetDecor K L a (b :: R) (elemSymm K a i) *
        facetDecor K (L ++ [a]) b R (elemSymm K b ((j : ℕ) + 1 - (i : ℤ)))))
      (single (pathOf [CL ++ [A, B] ++ CR, CL ++ [A ∪ B] ++ CR]) 1) =
    (extend (elemOn x A) i * extend (elemOn x B) ((j : ℕ) + 1 - (i : ℤ))) •
      single (pathOf [CL ++ [A, B] ++ CR, CL ++ [A ∪ B] ++ CR]) (1 : K) := fun i => by
    have h := stateOp_whisk_smul x (u := []) (U := []) (V := [CL ++ [A ∪ B] ++ CR]) (fits_nil _)
      hs (T := [CL ++ [A, B] ++ CR]) rfl rfl (T' := [CL ++ [A, B] ++ CR]) rfl rfl
      (r := facetValue x A (elemSymm K a i) *
        facetValue x B (elemSymm K b ((j : ℕ) + 1 - (i : ℤ))))
      (m := facetDecor K L a (b :: R) (elemSymm K a i) *
        facetDecor K (L ++ [a]) b R (elemSymm K b ((j : ℕ) + 1 - (i : ℤ)))) (by
        rw [stateOp_mul, LinearMap.comp_apply, stateOp_facetDecor_fst hL hA, map_smul,
          stateOp_facetDecor_snd hL hA hB, smul_smul])
    rw [facetValue_elemSymm x hA, facetValue_elemSymm x hB] at h
    simpa using h
  rw [Finset.sum_congr rfl fun i _ => e₂ i, ← Finset.sum_smul]
  congr 1
  rw [facetValue, MvPolynomial.aeval_X, elemOn_union x hAB, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [show (j : ℕ) + 1 + 1 - 1 - i = (j : ℕ) + 1 - i by omega,
    show (j : ℕ) + 1 - ((j : ℕ) + 1 - i) = i by omega, extend_natCast,
    show ((j : ℕ) : ℤ) + 1 - (i : ℤ) = (((j : ℕ) + 1 - i : ℕ) : ℤ) by omega, extend_natCast]

/-- The first blister relation. -/
theorem stateOp_thinBlister (hx : Function.Injective x) {S : Finset (Fin n)} {b : ℕ}
    (hS : S.card = b + 1) (α : Fin (b + 1) → ℕ) :
    stateOp (foamLoc x)
        (facetDecor K L (b + 1) R (columnSchur K (b + 1) (colLengths α (α 0))) -
          placed K [] L (.cup b 1) R [] *
            whisk K (mergeWord L b 1) (splitWord L b 1)
              (facetDecor K (L ++ [b]) 1 R (MvPolynomial.X 0 ^ (b + α 0)) *
                facetDecor K L b (1 :: R) (columnSchur K b (colLengths (Fin.tail α) (α 0)))) *
            placed K [] L (.cap b 1) R [])
        (single (pathOf [CL ++ [S] ++ CR]) 1) = 0 := by
  rw [map_sub, LinearMap.sub_apply, stateOp_facetDecor x hL hS,
    stateOp_blister hL hS (fun A => facetValue x (S \ A) (MvPolynomial.X 0 ^ (b + α 0)) *
      facetValue x A (columnSchur K b (colLengths (Fin.tail α) (α 0)))) fun A hA => by
      obtain ⟨hAS, hAc⟩ := Finset.mem_powersetCard.1 hA
      rw [stateOp_mul, LinearMap.comp_apply, stateOp_facetDecor_snd hL hAc
        (by rw [Finset.card_sdiff_of_subset hAS]; omega), map_smul,
        stateOp_facetDecor_fst hL hAc, smul_smul],
    sub_eq_zero]
  congr 1
  rw [facetValue_columnSchur x hS, funext (colLengths_succ α),
    ← sum_pow_mul_jtDet_erase hx hS]
  refine Finset.sum_bij (fun p _ => S.erase p) (fun p hp => ?_) (fun p hp q hq e => ?_)
    (fun A hA => ?_) fun p hp => ?_
  · exact Finset.mem_powersetCard.2
      ⟨Finset.erase_subset _ _, by rw [Finset.card_erase_of_mem hp, hS, Nat.add_sub_cancel]⟩
  · by_contra h
    exact Finset.notMem_erase p S (e ▸ Finset.mem_erase.2 ⟨h, hp⟩)
  · obtain ⟨hAS, hAc⟩ := Finset.mem_powersetCard.1 hA
    obtain ⟨p, hp⟩ := Finset.card_eq_one.1
      (show (S \ A).card = 1 by rw [Finset.card_sdiff_of_subset hAS]; omega)
    refine ⟨p, ((Finset.mem_sdiff.1 (hp ▸ Finset.mem_singleton_self p)).1), ?_⟩
    rw [Finset.erase_eq, ← hp, Finset.sdiff_sdiff_eq_self hAS]
  · have hc : (S.erase p).card = b := by
      rw [Finset.card_erase_of_mem hp, hS, Nat.add_sub_cancel]
    rw [Finset.sdiff_erase_self hp, facetValue_columnSchur x hc, map_pow]
    have hX : facetValue x ({p} : Finset (Fin n)) (MvPolynomial.X (0 : Fin 1)) = x p := by
      rw [facetValue, MvPolynomial.aeval_X]
      exact elemOn_singleton x p
    rw [hX, discriminant, Finset.prod_singleton]
    ring

/-- The second blister relation. -/
theorem stateOp_symmetricBlister {S : Finset (Fin n)} {a b : ℕ} (hS : S.card = a + b)
    (f : MvPolynomial (Fin a) K) (g : MvPolynomial (Fin b) K) :
    stateOp (foamLoc x)
        (placed K [] L (.cup b a) R [] *
            whisk K (mergeWord L b a) (splitWord L b a)
              (facetDecor K L b (a :: R) g * facetDecor K (L ++ [b]) a R f) *
            placed K [] L (.cap b a) R [] -
          ((-1 : K) ^ (a * b)) •
            (placed K [] L (.cup a b) R [] *
              whisk K (mergeWord L a b) (splitWord L a b)
                (facetDecor K L a (b :: R) f * facetDecor K (L ++ [a]) b R g) *
              placed K [] L (.cap a b) R []))
        (single (pathOf [CL ++ [S] ++ CR]) 1) = 0 := by
  have hS' : S.card = b + a := by omega
  rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    stateOp_blister hL hS' (fun B => facetValue x B g * facetValue x (S \ B) f) fun B hB => by
      obtain ⟨hBS, hBc⟩ := Finset.mem_powersetCard.1 hB
      rw [stateOp_mul, LinearMap.comp_apply, stateOp_facetDecor_fst hL hBc, map_smul,
        stateOp_facetDecor_snd hL hBc (by rw [Finset.card_sdiff_of_subset hBS]; omega), smul_smul],
    stateOp_blister hL hS (fun A => facetValue x A f * facetValue x (S \ A) g) fun A hA => by
      obtain ⟨hAS, hAc⟩ := Finset.mem_powersetCard.1 hA
      rw [stateOp_mul, LinearMap.comp_apply, stateOp_facetDecor_fst hL hAc, map_smul,
        stateOp_facetDecor_snd hL hAc (by rw [Finset.card_sdiff_of_subset hAS]; omega), smul_smul],
    smul_smul, sub_eq_zero, Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun B _ => S \ B) (fun B hB => ?_) (fun B hB B' hB' e => ?_)
    (fun A hA => ?_) fun B hB => ?_
  · obtain ⟨hBS, hBc⟩ := Finset.mem_powersetCard.1 hB
    exact Finset.mem_powersetCard.2
      ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset hBS]; omega⟩
  · rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.1 hB).1, e,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.1 hB').1]
  · obtain ⟨hAS, hAc⟩ := Finset.mem_powersetCard.1 hA
    exact ⟨S \ A, Finset.mem_powersetCard.2
      ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset hAS]; omega⟩,
      Finset.sdiff_sdiff_eq_self hAS⟩
  · obtain ⟨hBS, hBc⟩ := Finset.mem_powersetCard.1 hB
    rw [Finset.sdiff_sdiff_eq_self hBS, discriminant_swap x (S \ B) B,
      show (S \ B).card = a by rw [Finset.card_sdiff_of_subset hBS]; omega, hBc, mul_inv,
      ← inv_pow, inv_neg, inv_one]
    have h : (-1 : K) ^ (a * b) * (-1) ^ (a * b) = 1 := by rw [← mul_pow]; simp
    linear_combination -(facetValue x B g * facetValue x (S \ B) f *
      (discriminant x (S \ B) B)⁻¹) * h

/-- The thick nilHecke relation. -/
theorem stateOp_thickNilHecke (hx : Function.Injective x) {S A : Finset (Fin n)} {a b : ℕ}
    (hS : S.card = a + b) (hA : A ∈ S.powersetCard a) :
    stateOp (foamLoc x)
        (1 - boxSum K b a fun P Q =>
          whisk K (mergeWord L a b) (splitWord L a b) (facetDecor K (L ++ [a]) b R P) *
            placed K [] L (.cap a b) R [] * placed K [] L (.cup a b) R [] *
            whisk K (mergeWord L a b) (splitWord L a b) (facetDecor K L a (b :: R) Q))
        (single (pathOf [CL ++ [S] ++ CR, CL ++ [A, S \ A] ++ CR, CL ++ [S] ++ CR]) 1) = 0 := by
  obtain ⟨hAS, hAc⟩ := Finset.mem_powersetCard.1 hA
  have hB : (S \ A).card = b := by
    rw [Finset.card_sdiff_of_subset hAS]
    omega
  have hd : Disjoint A (S \ A) := Finset.disjoint_sdiff
  rw [map_sub, LinearMap.sub_apply, stateOp_one, LinearMap.id_apply,
    stateOp_boxSum_sum (I := S.powersetCard a) (B := id) hB
      (fun A' hA' => (Finset.mem_powersetCard.1 hA').2) (discriminant x (S \ A) A)⁻¹ _
      (w := fun A' => single (pathOf [CL ++ [S] ++ CR, CL ++ [A', S \ A'] ++ CR,
        CL ++ [S] ++ CR]) (1 : K)) fun P Q => ?_,
    sub_eq_zero]
  · refine (Finset.sum_eq_single_of_mem A hA fun A' hA' hne => ?_).trans ?_ |>.symm
    · obtain ⟨hA'S, hA'c⟩ := Finset.mem_powersetCard.1 hA'
      rw [id, discriminant_eq_zero x (A := S \ A) (B := A'), mul_zero, zero_smul]
      intro h
      refine hne (Finset.eq_of_subset_of_card_le (fun q hq => ?_) (by omega))
      by_contra hqA
      exact Finset.disjoint_right.1 h hq (Finset.mem_sdiff.2 ⟨hA'S hq, hqA⟩)
    · rw [id, inv_mul_cancel₀ (discriminant_ne_zero x hx hd.symm), one_smul]
  · simp only [placed, stateOp_mul, LinearMap.comp_apply]
    obtain ⟨hu, hv⟩ := fits_digon (L := L) (CL := CL) (CR := CR) hAS hAc hS
    have e₁ := stateOp_whisk_smul x (U := [CL ++ [S] ++ CR]) (V := [CL ++ [S] ++ CR]) hu hv
      (T := [CL ++ [A, S \ A] ++ CR]) rfl rfl (T' := [CL ++ [A, S \ A] ++ CR]) rfl rfl
      (stateOp_facetDecor_snd (R := R) hL hAc hB P)
    simp only [List.cons_append, List.nil_append] at e₁
    rw [e₁]
    simp only [map_smul]
    have hc := stateOp_cap x (R := R) (CR := CR) hL hd
    rw [hAc, hB, Finset.union_sdiff_of_subset hAS] at hc
    have e₂ := stateOp_whisk_smul x (u := []) (v := []) (U := []) (V := []) (fits_nil _)
      (fits_nil _) (T := [CL ++ [S] ++ CR, CL ++ [A, S \ A] ++ CR, CL ++ [S] ++ CR]) rfl rfl
      (T' := [CL ++ [S] ++ CR]) rfl rfl hc
    simp only [List.nil_append, List.append_nil] at e₂
    rw [e₂]
    simp only [map_smul]
    have e₃ := stateOp_whisk_sum x (u := []) (v := []) (U := []) (V := []) (fits_nil _)
      (fits_nil _) (T := [CL ++ [S] ++ CR]) rfl rfl
      (T' := fun A' => [CL ++ [S] ++ CR, CL ++ [A', S \ A'] ++ CR, CL ++ [S] ++ CR])
      (fun _ _ => rfl) (fun _ _ => rfl) (stateOp_cup x (R := R) hL hS)
    simp only [List.nil_append, List.append_nil] at e₃
    rw [e₃, map_sum]
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun A' hA' => ?_
    obtain ⟨hA'S, hA'c⟩ := Finset.mem_powersetCard.1 hA'
    obtain ⟨hu', hv'⟩ := fits_digon (L := L) (CL := CL) (CR := CR) hA'S hA'c hS
    have e₄ := stateOp_whisk_smul x (U := [CL ++ [S] ++ CR]) (V := [CL ++ [S] ++ CR]) hu' hv'
      (T := [CL ++ [A', S \ A'] ++ CR]) rfl rfl (T' := [CL ++ [A', S \ A'] ++ CR]) rfl rfl
      (stateOp_facetDecor_fst (R := R) (b := b) hL hA'c Q)
    simp only [List.cons_append, List.nil_append] at e₄
    rw [e₄, smul_smul, smul_smul, id]
    congr 1
    ring

omit hL in
/-- **The relations of decorations hold.** -/
theorem stateOp_decorationRel (hx : Function.Injective x) {o : Option (List ℕ)}
    {u v : List WebStep} {ρ : FoamCell K} (hρ : ρ ∈ decorationRel K o u v)
    {c c' : List (Finset (Fin n))} {s : List (List (Finset (Fin n)))} (hc : webOk o c)
    (hs : IsPath (succStep webSucc) u c c' s) :
    stateOp (foamLoc x) ρ (single s 1) = 0 := by
  rcases hρ with ⟨L, a, b, R, j, rfl, rfl, -, rfl⟩ | ⟨L, b, R, α, -, rfl, rfl, -, rfl⟩ |
    ⟨L, a, b, R, f, g, -, -, rfl, rfl, -, rfl⟩
  all_goals obtain ⟨CL, CM, CR, hL, hM, hR, rfl⟩ := exists_of_webOk hc
  all_goals obtain ⟨S, rfl, hS⟩ := exists_of_map_card_singleton hM
  · obtain ⟨A, hA, -, rfl⟩ := (isPath_splitWord L hL hS _ _).1 hs
    obtain ⟨hAS, hAc⟩ := Finset.mem_powersetCard.1 hA
    have h := stateOp_dotMigration (x := x) (R := R) (CR := CR) hL
      (Finset.disjoint_sdiff : Disjoint A (S \ A)) hAc
      (by rw [Finset.card_sdiff_of_subset hAS]; omega) j
    rw [Finset.union_sdiff_of_subset hAS] at h
    exact h
  · obtain ⟨-, rfl⟩ := hs
    exact stateOp_thinBlister hL hx hS α
  · obtain ⟨-, rfl⟩ := hs
    exact stateOp_symmetricBlister hL hS f g

omit hL in
/-- **The thick nilHecke relations hold.** -/
theorem stateOp_nilHeckeFoamRel (hx : Function.Injective x) {o : Option (List ℕ)}
    {u v : List WebStep} {ρ : FoamCell K} (hρ : ρ ∈ nilHeckeFoamRel K o u v)
    {c c' : List (Finset (Fin n))} {s : List (List (Finset (Fin n)))} (hc : webOk o c)
    (hs : IsPath (succStep webSucc) u c c' s) :
    stateOp (foamLoc x) ρ (single s 1) = 0 := by
  rcases hρ with ⟨L, a, b, R, rfl, rfl, -, rfl⟩ | ⟨L, a, b, e, g, R, rfl, rfl, -, rfl⟩
  · obtain ⟨CL, CM, CR, hL, hM, hR, rfl⟩ := exists_of_webOk hc
    obtain ⟨S, rfl, hS⟩ := exists_of_map_card_singleton hM
    obtain ⟨d, s₁, s₂, h₁, h₂, rfl⟩ := exists_of_isPath_append hs
    obtain ⟨A, hA, rfl, rfl⟩ := (isPath_splitWord L hL hS _ _).1 h₂
    obtain ⟨hAS, hAc⟩ := Finset.mem_powersetCard.1 hA
    have hB : (S \ A).card = b := by
      rw [Finset.card_sdiff_of_subset hAS]
      omega
    subst hAc hB
    obtain ⟨-, -, rfl⟩ := (isPath_mergeWord L hL A (S \ A) _ _).1 h₁
    rw [Finset.union_sdiff_of_subset hAS,
      show pathOf [CL ++ [S] ++ CR, CL ++ [A, S \ A] ++ CR] =
        pathOf ([CL ++ [S] ++ CR] ++ [CL ++ [A, S \ A] ++ CR]) from rfl, ← pathOf_append_cons]
    exact stateOp_thickNilHecke hL hx hS hA
  · exact stateOp_pentagon hc hs

end FoamCat.SymModel
