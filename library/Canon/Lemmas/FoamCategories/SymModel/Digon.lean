/-
Foams through a decorated digon in the colouring model.
-/
import Canon.Lemmas.FoamCategories.SymModel.FacetValue
import Canon.Lemmas.FoamCategories.SymModel.PlacedValue

/-!
# Decorated digons

* `FoamCat.SymModel.fits_digon`: the two sides of a digon fit its web.
* `FoamCat.SymModel.stateOp_blister`: a digon opened, decorated on both sides and closed
  multiplies by the sum over its colourings.
* `FoamCat.SymModel.stateOp_boxSum_sum`: a box sum of decorations on varying colourings.
-/

namespace FoamCat.SymModel

open PresentedBicategory Finsupp

variable {n : ℕ} {K : Type*} [Field K] {x : Fin n → K} {L R : List ℕ}
  {CL CR : List (Finset (Fin n))}

/-- A decoration of the back facet of two. -/
theorem stateOp_facetDecor_fst (hL : CL.map Finset.card = L) {A B : Finset (Fin n)} {a b : ℕ}
    (hA : A.card = a) (P : MvPolynomial (Fin a) K) :
    stateOp (foamLoc x) (facetDecor K L a (b :: R) P) (single (pathOf [CL ++ [A, B] ++ CR]) 1) =
      facetValue x A P • single (pathOf [CL ++ [A, B] ++ CR]) (1 : K) := by
  have h := stateOp_facetDecor x (R := b :: R) (CR := B :: CR) hL hA P
  simpa [List.append_assoc] using h

/-- A decoration of the front facet of two. -/
theorem stateOp_facetDecor_snd (hL : CL.map Finset.card = L) {A B : Finset (Fin n)} {a b : ℕ}
    (hA : A.card = a) (hB : B.card = b) (Q : MvPolynomial (Fin b) K) :
    stateOp (foamLoc x) (facetDecor K (L ++ [a]) b R Q)
        (single (pathOf [CL ++ [A, B] ++ CR]) 1) =
      facetValue x B Q • single (pathOf [CL ++ [A, B] ++ CR]) (1 : K) := by
  have h := stateOp_facetDecor x (L := L ++ [a]) (R := R) (CL := CL ++ [A]) (CR := CR)
    (by simp [hL, hA]) hB Q
  simpa [List.append_assoc] using h

/-- The two vertices of a digon fit. -/
theorem fits_digon {A S : Finset (Fin n)} {a b : ℕ} (hAS : A ⊆ S) (hA : A.card = a)
    (hS : S.card = a + b) :
    Fits (mergeWord L a b) [CL ++ [S] ++ CR, CL ++ [A, S \ A] ++ CR] ∧
      Fits (splitWord L a b) [CL ++ [A, S \ A] ++ CR, CL ++ [S] ++ CR] := by
  have hB : (S \ A).card = b := by
    rw [Finset.card_sdiff_of_subset hAS]
    omega
  have h₁ := fits_mergeWord (L := L) (CL := CL) (CR := CR) A (S \ A) hA hB
  have h₂ := fits_splitWord (L := L) (CL := CL) (CR := CR) A (S \ A) hA hB
  rw [Finset.union_sdiff_of_subset hAS] at h₁ h₂
  exact ⟨h₁, h₂⟩

variable (hL : CL.map Finset.card = L)
include hL

/-- **A blister**: the digon is opened, decorated and closed. -/
theorem stateOp_blister {S : Finset (Fin n)} {a b : ℕ} (hS : S.card = a + b) {m : FoamCell K}
    (f : Finset (Fin n) → K)
    (hm : ∀ A ∈ S.powersetCard a,
      stateOp (foamLoc x) m (single (pathOf [CL ++ [A, S \ A] ++ CR]) 1) =
        f A • single (pathOf [CL ++ [A, S \ A] ++ CR]) (1 : K)) :
    stateOp (foamLoc x) (placed K [] L (.cup a b) R [] *
        whisk K (mergeWord L a b) (splitWord L a b) m * placed K [] L (.cap a b) R [])
        (single (pathOf [CL ++ [S] ++ CR]) 1) =
      (∑ A ∈ S.powersetCard a, f A * (discriminant x (S \ A) A)⁻¹) •
        single (pathOf [CL ++ [S] ++ CR]) (1 : K) := by
  simp only [placed, stateOp_mul, LinearMap.comp_apply]
  have e₁ := stateOp_whisk_sum x (u := []) (v := []) (U := []) (V := []) (fits_nil _) (fits_nil _)
    (T := [CL ++ [S] ++ CR]) rfl rfl
    (T' := fun A => [CL ++ [S] ++ CR, CL ++ [A, S \ A] ++ CR, CL ++ [S] ++ CR])
    (fun _ _ => rfl) (fun _ _ => rfl) (stateOp_cup x (R := R) hL hS)
  simp only [List.nil_append, List.append_nil] at e₁
  rw [e₁, map_sum, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun A hA => ?_
  obtain ⟨hAS, hAc⟩ := Finset.mem_powersetCard.1 hA
  obtain ⟨hu, hv⟩ := fits_digon (L := L) (CL := CL) (CR := CR) hAS hAc hS
  have e₂ := stateOp_whisk_smul x (U := [CL ++ [S] ++ CR]) (V := [CL ++ [S] ++ CR]) hu hv
    (T := [CL ++ [A, S \ A] ++ CR]) rfl rfl (T' := [CL ++ [A, S \ A] ++ CR]) rfl rfl (hm A hA)
  simp only [List.cons_append, List.nil_append] at e₂
  rw [e₂, map_smul]
  have hd : Disjoint A (S \ A) := Finset.disjoint_sdiff
  have hc := stateOp_cap x (R := R) (CR := CR) hL hd
  rw [hAc, show (S \ A).card = b by rw [Finset.card_sdiff_of_subset hAS]; omega,
    Finset.union_sdiff_of_subset hAS] at hc
  have e₃ := stateOp_whisk_smul x (u := []) (v := []) (U := []) (V := []) (fits_nil _) (fits_nil _)
    (T := [CL ++ [S] ++ CR, CL ++ [A, S \ A] ++ CR, CL ++ [S] ++ CR]) rfl rfl
    (T' := [CL ++ [S] ++ CR]) rfl rfl hc
  simp only [List.nil_append, List.append_nil] at e₃
  rw [e₃, smul_smul]

omit hL in
/-- A box sum of decorations on varying colourings. -/
theorem stateOp_boxSum_sum {A : Finset (Fin n)} {a b : ℕ} (hA : A.card = a) {ι : Type*}
    {I : Finset ι} {B : ι → Finset (Fin n)} (hB : ∀ i ∈ I, (B i).card = b) (r : K)
    (f : MvPolynomial (Fin a) K → MvPolynomial (Fin b) K → FoamCell K)
    {v : List (List (Finset (Fin n))) →₀ K} {w : ι → (List (List (Finset (Fin n))) →₀ K)}
    (hf : ∀ P Q, stateOp (foamLoc x) (f P Q) v =
      ∑ i ∈ I, (r * (facetValue x A P * facetValue x (B i) Q)) • w i) :
    stateOp (foamLoc x) (boxSum K a b f) v = ∑ i ∈ I, (r * discriminant x A (B i)) • w i := by
  rw [boxSum, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, hf, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← sum_boxPartitions_eq_discriminant x hA (hB i hi), Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [facetValue_columnSchur x hA, facetValue_columnSchur x (hB i hi)]
  ring_nf

end FoamCat.SymModel
