/-
The differentials of Rickard complexes as morphisms of the completed categories.
-/
import Canon.FoamCategories.BlockCups
import Canon.Lemmas.KacMoody.DividedPowerObject

/-!
# The differentials of Rickard complexes

In the completed categories of 1-morphisms of `KacMoody.U`: the products of two divided powers
with a grading shift (`FoamCat.blocksObj`), the morphisms between them given by
`FoamCat.blocksCup` and `FoamCat.blocksCap` (`FoamCat.cupHom`, `FoamCat.capHom`), and the
vanishing of the composites of two of them.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X]
  (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ) [Fact (IsBubbleCompatible α h Q c)]
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

/-- The category of 1-morphisms from `lam` to its reflection `s_i lam = lam - ⟨h_i, lam⟩ α_i` of
the completed 2-category: the formal finite direct sums of shifted 1-morphisms of `U` with an
idempotent matrix of 2-morphisms of degree zero. -/
abbrev ReflectHom (i : I) (lam : X) : Type _ :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  Idempotents.Karoubi (Mat_ ((Shifted.mk (U.obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
    Shifted.mk (U.obj k α h Q c (lam - h i lam • α i))))

/-- The product of the divided powers of `(ε, i)` and `(-ε, i)` with exponents `a` and `b` with
`ε ⟨h_i, λ⟩ = b - a`, shifted by `t`, from `lam` to its reflection. -/
def blocksObj (ε : ℤˣ) (i : I) (lam : X) (a b : ℕ) (hab : (ε : ℤ) * h i lam = (b : ℤ) - a)
    (t : ℤ) : ReflectHom k α h Q c C hα hQ0 hQ i lam :=
  U.divPowObj k α h Q c C hα hQ0 hQ (twoBlock ε i a b) lam _ (add_wtDiv_twoBlock α h hab) t

variable {ε : ℤˣ} {i : I} {lam : X} {a b : ℕ}

include hα hQ0 hQ in
/-- The cup between the blocks has degree `d_i (1 + a + b)`. -/
theorem blocksCup_mem_deg (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) :
    blocksCup k α h Q c ε i lam a b hab ∈ (U.grading k α h Q c C hα hQ0 hQ).deg _ _
      ((C.d i : ℤ) * (1 + a + b)) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact Grading.mem_of_eq (by ring) (Grading.comp_mem
    (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ _ _ _)
    (Grading.comp_mem (mk_mem_grading_deg _ _ _ (Submodule.smul_mem _ _
      (cupDiagram_mem_homogeneousPart C hα lam ε i a b hab)))
      (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ _ _ _)))

include hα hQ0 hQ in
/-- The cap between the blocks has degree `d_i (1 - a - b)`. -/
theorem blocksCap_mem_deg (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) :
    blocksCap k α h Q c ε i lam a b hab ∈ (U.grading k α h Q c C hα hQ0 hQ).deg _ _
      ((C.d i : ℤ) * (1 - a - b)) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact Grading.mem_of_eq (by ring) (Grading.comp_mem
    (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ _ _ _)
    (Grading.comp_mem (mk_mem_grading_deg _ _ _ (Submodule.smul_mem _ _
      (capDiagram_mem_homogeneousPart C hα lam ε i a b hab)))
      (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ _ _ _)))

include hQ0 in
/-- The idempotents of the blocks fix the cup between them. -/
theorem divIdem_blocksCup_divIdem (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) :
    U.divIdem k α h Q c (twoBlock ε i a b) lam _ (add_wtDiv_twoBlock α h hab) ≫
      blocksCup k α h Q c ε i lam a b hab ≫
      U.divIdem k α h Q c (twoBlock ε i (a + 1) (b + 1)) lam _
        (add_wtDiv_twoBlock α h (succ_sub_succ h hab)) =
    blocksCup k α h Q c ε i lam a b hab := by
  exact idem_sandwich_idem _ (U.divIdem_comp_self k α h Q c hQ0 _ _ _ _)
    (U.divIdem_comp_self k α h Q c hQ0 _ _ _ _)

include hQ0 in
/-- The idempotents of the blocks fix the cap between them. -/
theorem divIdem_blocksCap_divIdem (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) :
    U.divIdem k α h Q c (twoBlock ε i (a + 1) (b + 1)) lam _
        (add_wtDiv_twoBlock α h (succ_sub_succ h hab)) ≫
      blocksCap k α h Q c ε i lam a b hab ≫
      U.divIdem k α h Q c (twoBlock ε i a b) lam _ (add_wtDiv_twoBlock α h hab) =
    blocksCap k α h Q c ε i lam a b hab := by
  exact idem_sandwich_idem _ (U.divIdem_comp_self k α h Q c hQ0 _ _ _ _)
    (U.divIdem_comp_self k α h Q c hQ0 _ _ _ _)

include hQ0 in
/-- Two cups between the blocks compose to zero. -/
theorem blocksCup_comp_blocksCup (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) :
    blocksCup k α h Q c ε i lam a b hab ≫
      blocksCup k α h Q c ε i lam (a + 1) (b + 1) (succ_sub_succ h hab) = 0 := by
  have : HasCoreRel α Q (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) :=
    ⟨fun _ _ _ => Set.subset_union_left⟩
  have : HasLeftRel α h Q c (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) :=
    ⟨fun _ _ _ => Set.subset_union_right⟩
  exact sandwich_comp_sandwich (U.divIdem_comp_self k α h Q c hQ0 _ _ _ _)
    (smul_comp_eq_zero (cupScale c ε i (wordAct (act α) (List.replicate b (-ε, i)) lam) : k)
      (cupScale c ε i (wordAct (act α) (List.replicate (b + 1) (-ε, i)) lam) : k)
      (cupCell_divIdem_cupCell (h := h) (c := c) (ε := ε) (lam := lam) (a := a) (b := b)
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) (hQ0 i)
      (add_wtDiv_twoBlock α h hab) (add_wtDiv_twoBlock α h (succ_sub_succ h hab))
      (add_wtDiv_twoBlock α h (succ_sub_succ h (succ_sub_succ h hab)))))

include hQ0 in
/-- Two caps between the blocks compose to zero. -/
theorem blocksCap_comp_blocksCap (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) :
    blocksCap k α h Q c ε i lam (a + 1) (b + 1) (succ_sub_succ h hab) ≫
      blocksCap k α h Q c ε i lam a b hab = 0 := by
  have : HasCoreRel α Q (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) :=
    ⟨fun _ _ _ => Set.subset_union_left⟩
  have : HasLeftRel α h Q c (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) :=
    ⟨fun _ _ _ => Set.subset_union_right⟩
  exact sandwich_comp_sandwich (U.divIdem_comp_self k α h Q c hQ0 _ _ _ _)
    (smul_comp_eq_zero (capScale c ε i (wordAct (act α) (List.replicate (b + 1) (-ε, i)) lam) : k)
      (capScale c ε i (wordAct (act α) (List.replicate b (-ε, i)) lam) : k)
      (capCell_divIdem_capCell (h := h) (c := c) (ε := ε) (lam := lam) (a := a) (b := b)
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) (hQ0 i)
      (add_wtDiv_twoBlock α h (succ_sub_succ h (succ_sub_succ h hab)))
      (add_wtDiv_twoBlock α h (succ_sub_succ h hab))
      (add_wtDiv_twoBlock α h hab)))

/-- The morphism given by a cup between the two blocks: it lowers the shift by `d_i`. -/
def cupHom (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) (t t' : ℤ) (ht : t - t' = (C.d i : ℤ)) :
    blocksObj k α h Q c C hα hQ0 hQ ε i lam a b hab t ⟶
      blocksObj k α h Q c C hα hQ0 hQ ε i lam (a + 1) (b + 1) (succ_sub_succ h hab) t' :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  idemMap (he := U.divIdem_comp_self k α h Q c hQ0 _ _ _ _)
    (hd := U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ _ _ _)
    (he' := U.divIdem_comp_self k α h Q c hQ0 _ _ _ _)
    (hd' := U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ _ _ _)
    (blocksCup k α h Q c ε i lam a b hab) (Grading.mem_of_eq (by
      rw [divShift_twoBlock, divShift_twoBlock, Nat.choose_succ_succ' a, Nat.choose_succ_succ' b,
        Nat.choose_one_right, Nat.choose_one_right]
      push_cast
      linear_combination -ht) (blocksCup_mem_deg k α h Q c C hα hQ0 hQ hab))
    (divIdem_blocksCup_divIdem k α h Q c hQ0 hab)

/-- The morphism that splits a strand off each block and closes the two by a cap: it lowers the
shift by `d_i`. -/
def capHom (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) (t t' : ℤ) (ht : t - t' = (C.d i : ℤ)) :
    blocksObj k α h Q c C hα hQ0 hQ ε i lam (a + 1) (b + 1) (succ_sub_succ h hab) t ⟶
      blocksObj k α h Q c C hα hQ0 hQ ε i lam a b hab t' :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  idemMap (he := U.divIdem_comp_self k α h Q c hQ0 _ _ _ _)
    (hd := U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ _ _ _)
    (he' := U.divIdem_comp_self k α h Q c hQ0 _ _ _ _)
    (hd' := U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ _ _ _)
    (blocksCap k α h Q c ε i lam a b hab) (Grading.mem_of_eq (by
      rw [divShift_twoBlock, divShift_twoBlock, Nat.choose_succ_succ' a, Nat.choose_succ_succ' b,
        Nat.choose_one_right, Nat.choose_one_right]
      push_cast
      linear_combination -ht) (blocksCap_mem_deg k α h Q c C hα hQ0 hQ hab))
    (divIdem_blocksCap_divIdem k α h Q c hQ0 hab)

/-- Two cups compose to zero. -/
theorem cupHom_comp_cupHom (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) (t t' t'' : ℤ)
    (ht : t - t' = (C.d i : ℤ)) (ht' : t' - t'' = (C.d i : ℤ)) :
    cupHom k α h Q c C hα hQ0 hQ hab t t' ht ≫
      cupHom k α h Q c C hα hQ0 hQ (succ_sub_succ h hab) t' t'' ht' = 0 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact idemMap_comp_eq_zero (blocksCup_comp_blocksCup k α h Q c hQ0 hab)

/-- Two caps compose to zero. -/
theorem capHom_comp_capHom (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) (t t' t'' : ℤ)
    (ht : t - t' = (C.d i : ℤ)) (ht' : t' - t'' = (C.d i : ℤ)) :
    capHom k α h Q c C hα hQ0 hQ (succ_sub_succ h hab) t t' ht ≫
      capHom k α h Q c C hα hQ0 hQ hab t' t'' ht' = 0 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact idemMap_comp_eq_zero (blocksCap_comp_blocksCap k α h Q c hQ0 hab)

end FoamCat

end
