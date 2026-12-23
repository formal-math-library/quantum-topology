/-
The relations between the two squares hold in the colouring model.
-/
import Canon.FoamCategories.Foam.Relations
import Canon.Lemmas.FoamCategories.SymModel.ColouredWord
import Canon.Lemmas.FoamCategories.SymModel.Digon
import Canon.Lemmas.FoamCategories.SymModel.Square

/-!
# The relations between squares

The composites of the two square foams and the box sums of decorations both multiply a path by
the product of the differences of the incoming right and the outgoing left facet.

* `FoamCat.SymModel.stateOp_squareSum`: the value of the box sum on a square.
* `FoamCat.SymModel.stateOp_squareToN_squareToI`, `FoamCat.SymModel.stateOp_overfullSquare`,
  `FoamCat.SymModel.stateOp_squareToI_squareToN`: the three relations.
-/

namespace FoamCat.SymModel

open PresentedBicategory Finsupp

variable {n : ℕ} {K : Type*} [Field K] {x : Fin n → K} {L R : List ℕ}
  {CL CR : List (Finset (Fin n))} (hL : CL.map Finset.card = L)
include hL

/-- **The box sum on a square**: the product of the differences of the incoming right and the
outgoing left facet. -/
theorem stateOp_squareSum {W : List WebStep} {M : List (List (Finset (Fin n)))}
    {S A C D : Finset (Fin n)} {a b c d : ℕ} (hS : S.card = b) (hA : A.card = a) (hC : C.card = c)
    (hW : Fits W ((CL ++ [C, D] ++ CR) :: M ++ [CL ++ [S, A] ++ CR])) :
    stateOp (foamLoc x) (squareSum K L a b c d R W)
        (single (pathOf ((CL ++ [C, D] ++ CR) :: M ++ [CL ++ [S, A] ++ CR])) 1) =
      discriminant x A C •
        single (pathOf ((CL ++ [C, D] ++ CR) :: M ++ [CL ++ [S, A] ++ CR])) (1 : K) := by
  refine stateOp_boxSum x hA hC _ fun P Q => ?_
  rw [stateOp_mul, LinearMap.comp_apply]
  have e₁ := stateOp_whisk_smul x (v := []) (U := (CL ++ [C, D] ++ CR) :: M) (V := []) hW
    (fits_nil _) (T := [CL ++ [S, A] ++ CR]) rfl rfl (T' := [CL ++ [S, A] ++ CR]) rfl rfl
    (stateOp_facetDecor_snd (R := R) hL hS hA P)
  simp only [List.append_nil] at e₁
  rw [e₁, map_smul]
  have e₂ := stateOp_whisk_smul x (u := []) (U := []) (V := M ++ [CL ++ [S, A] ++ CR]) (fits_nil _)
    (b := CL ++ [C, D] ++ CR) hW (T := [CL ++ [C, D] ++ CR]) rfl rfl
    (T' := [CL ++ [C, D] ++ CR]) rfl rfl (stateOp_facetDecor_fst (R := R) (b := d) hL hC Q)
  simp only [List.nil_append, List.cons_append] at e₂ ⊢
  rw [e₂, smul_smul]

omit hL in
/-- A part of a union larger than its first set meets the second one. -/
theorem not_disjoint_of_card_lt {S A C : Finset (Fin n)} (h : C ⊆ S ∪ A) (hc : S.card < C.card) :
    ¬ Disjoint A C := fun hd => absurd
  (Finset.card_le_card fun _ hq => (Finset.mem_union.1 (h hq)).resolve_right
    fun hqA => Finset.disjoint_left.1 hd hqA hq) (Nat.not_le.2 hc)

/-- **The first relation.** -/
theorem stateOp_squareToN_squareToI (hx : Function.Injective x) {S A C D : Finset (Fin n)}
    {a c e : ℕ} (hSA : Disjoint S A) (hCD : Disjoint C D) (hu : C ∪ D = S ∪ A)
    (hS : S.card = c + e) (hA : A.card = a) (hC : C.card = c) :
    stateOp (foamLoc x) (squareToN K L a c e R * squareToI K L a c e R -
        squareSum K L a (c + e) c (a + e) R (squareI L a c e))
        (single (pathOf [CL ++ [C, D] ++ CR, CL ++ [S ∪ A] ++ CR, CL ++ [S, A] ++ CR]) 1) = 0 := by
  have hD : D.card = a + e := by
    have h := congrArg Finset.card hu
    rw [Finset.card_union_of_disjoint hCD, Finset.card_union_of_disjoint hSA] at h
    omega
  have hsum := stateOp_squareSum (x := x) (R := R) hL (d := a + e) hS hA hC
    (M := [CL ++ [S ∪ A] ++ CR]) (fits_squareI (L := L) hu hS hA hC hD)
  simp only [List.cons_append, List.nil_append] at hsum
  rw [map_sub, LinearMap.sub_apply, hsum, stateOp_mul, LinearMap.comp_apply,
    stateOp_squareToN hL hSA hCD hu hS hA hC, sub_eq_zero]
  by_cases hCS : C ⊆ S
  · have hE : (S \ C).card = e := by
      rw [Finset.card_sdiff_of_subset hCS]
      omega
    have hCE : C ∪ S \ C = S := Finset.union_sdiff_of_subset hCS
    have hD' : D = S \ C ∪ A := by
      rw [← sdiff_eq_of_union_eq hCD hu, Finset.union_sdiff_distrib,
        Finset.sdiff_eq_self_of_disjoint (hSA.symm.mono_right hCS)]
    have h := stateOp_squareToI (x := x) (R := R) (CR := CR) hL hx
      (Finset.disjoint_sdiff : Disjoint C (S \ C)) (hSA.mono_left Finset.sdiff_subset) hC hE hA
    rw [hCE, ← hD'] at h
    rw [if_pos hCS, h]
  · rw [if_neg hCS, map_zero, discriminant_eq_zero x, zero_smul]
    intro hd
    refine hCS fun q hq => ?_
    exact (Finset.mem_union.1 (hu ▸ Finset.mem_union_left D hq)).resolve_right
      fun hqA => Finset.disjoint_left.1 hd hqA hq

/-- **The second relation.** -/
theorem stateOp_overfullSquare {S A C D : Finset (Fin n)} {a b c d : ℕ} (hbc : b < c)
    (hu : C ∪ D = S ∪ A) (hS : S.card = b) (hA : A.card = a) (hC : C.card = c) (hD : D.card = d) :
    stateOp (foamLoc x) (squareSum K L a b c d R (splitWord L c d ++ mergeWord L b a))
        (single (pathOf [CL ++ [C, D] ++ CR, CL ++ [S ∪ A] ++ CR, CL ++ [S, A] ++ CR]) 1) = 0 := by
  have hW : Fits (splitWord L c d ++ mergeWord L b a)
      [CL ++ [C, D] ++ CR, CL ++ [S ∪ A] ++ CR, CL ++ [S, A] ++ CR] := by
    refine Fits.append (U := [CL ++ [C, D] ++ CR]) (a := CL ++ [S ∪ A] ++ CR) ?_
      (fits_mergeWord S A hS hA)
    have h := fits_splitWord (L := L) (CL := CL) (CR := CR) C D hC hD
    rw [hu] at h
    exact h
  have hsum := stateOp_squareSum (x := x) (R := R) hL (d := d) hS hA hC
    (M := [CL ++ [S ∪ A] ++ CR]) hW
  simp only [List.cons_append, List.nil_append] at hsum
  rw [hsum, discriminant_eq_zero x, zero_smul]
  exact not_disjoint_of_card_lt (hu ▸ Finset.subset_union_left) (by omega)

/-- **The third relation.** -/
theorem stateOp_squareToI_squareToN (hx : Function.Injective x) {C E A : Finset (Fin n)}
    {a c e : ℕ} (hCE : Disjoint C E) (hEA : Disjoint E A) (hC : C.card = c) (hE : E.card = e)
    (hA : A.card = a) :
    stateOp (foamLoc x)
        ((if a + c + e ≤ n then squareToI K L a c e R * squareToN K L a c e R else 0) -
          squareSum K L a (c + e) c (a + e) R (squareN L a c e))
        (single (pathOf [CL ++ [C, E ∪ A] ++ CR, CL ++ [C, E, A] ++ CR,
          CL ++ [C ∪ E, A] ++ CR]) 1) = 0 := by
  have hS : (C ∪ E).card = c + e := by rw [Finset.card_union_of_disjoint hCE, hC, hE]
  have hsum := stateOp_squareSum (x := x) (R := R) hL (d := a + e) hS hA hC
    (M := [CL ++ [C, E, A] ++ CR]) (fits_squareN (L := L) hC hE hA)
  simp only [List.cons_append, List.nil_append] at hsum
  rw [map_sub, LinearMap.sub_apply, hsum, sub_eq_zero]
  split_ifs with hn
  · rw [stateOp_mul, LinearMap.comp_apply, stateOp_squareToI hL hx hCE hEA hC hE hA, map_smul]
    by_cases hd : Disjoint A C
    · rw [stateOp_squareToN hL (Finset.disjoint_union_left.2 ⟨hd.symm, hEA⟩)
        (Finset.disjoint_union_right.2 ⟨hCE, hd.symm⟩) (Finset.union_assoc C E A).symm hS hA hC,
        if_pos Finset.subset_union_left, Finset.union_sdiff_cancel_left hCE]
    · rw [discriminant_eq_zero x hd, zero_smul, zero_smul]
  · rw [map_zero, LinearMap.zero_apply, discriminant_eq_zero x, zero_smul]
    intro hd
    have h := (Finset.card_le_univ (C ∪ E ∪ A)).trans (Fintype.card_fin n).le
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hd.symm, hEA⟩), hS, hA] at h
    omega

end FoamCat.SymModel
