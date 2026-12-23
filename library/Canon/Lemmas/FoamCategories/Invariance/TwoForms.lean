/-
The two orders of the blocks in the terms of a Rickard complex.
-/
import Canon.Lemmas.FoamCategories.Rickard.Differentials
import Canon.Lemmas.FoamCategories.Invariance.DivPowOperator
import Canon.Lemmas.FoamCategories.Invariance.SwapCells

/-!
# The two forms of the terms of a Rickard complex

For `⟨h_i, λ⟩ = s - q` the products `E_i^(q) F_i^(s) 1_λ` and `F_i^(s) E_i^(q) 1_λ` are isomorphic
by the full sideways crossings (`FoamCat.blocksSwapIso`), and these isomorphisms carry the cups
between the blocks to unit multiples of the cups (`FoamCat.exists_cupHom_blocksSwap`).  So a
Rickard complex may be written with its blocks in either order.

## Main results

* `FoamCat.blocksSwapIso`, `FoamCat.exists_cupHom_blocksSwap`.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)]
  {C : QuantumGroup.CartanDatum I} {hα : ∀ i j, h i (α j) = C.cartan i j}
  {hQ0 : ∀ i, Q i i = 0}
  {hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j))}
  {i : I} {lam : X} {q s : ℕ}

/-- Two morphisms between idempotents compose to the idempotent if their composite is that
idempotent up to a sign and one of them carries the sign. -/
theorem sandwich_comp_smul {D : Type*} [Category D] [Preadditive D] [Linear k D] {A B : D}
    {x : A ⟶ A} {p : B ⟶ B} {f : A ⟶ B} {g : B ⟶ A} {r : k} (hr : r * r = 1) (hp : p ≫ p = p)
    (e : x ≫ f ≫ p ≫ g ≫ x = r • x) : (x ≫ f ≫ p) ≫ p ≫ (r • g) ≫ x = x := by
  simp only [Category.assoc, reassoc_of% hp, Linear.smul_comp, Linear.comp_smul, e, smul_smul,
    hr, one_smul]

/-- The same with the sign on the first morphism. -/
theorem smul_sandwich_comp {D : Type*} [Category D] [Preadditive D] [Linear k D] {A B : D}
    {x : A ⟶ A} {p : B ⟶ B} {f : A ⟶ B} {g : B ⟶ A} {r : k} (hr : r * r = 1) (hx : x ≫ x = x)
    (e : p ≫ g ≫ x ≫ f ≫ p = r • p) : (p ≫ (r • g) ≫ x) ≫ x ≫ f ≫ p = p := by
  simp only [Category.assoc, reassoc_of% hx, Linear.smul_comp, Linear.comp_smul, e, smul_smul,
    hr, one_smul]

/-- The rearrangement of two cups and the crossings between idempotents. -/
theorem sandwich_smul_comm {D : Type*} [Category D] [Preadditive D] [Linear k D]
    {A A₁ B B₁ : D} {x : A ⟶ A} {y : A₁ ⟶ A₁} {w : B ⟶ B} {z : B₁ ⟶ B₁} {f : A ⟶ A₁}
    {f' : B ⟶ B₁} {g : A ⟶ B} {g₁ : A₁ ⟶ B₁} {a b r : k} (hy : y ≫ y = y) (hw : w ≫ w = w)
    (hb : b = 1) (e : x ≫ f ≫ y ≫ g₁ ≫ z = r • (x ≫ g ≫ w ≫ f' ≫ z)) :
    (x ≫ (a • f) ≫ y) ≫ y ≫ g₁ ≫ z = (a * r) • ((x ≫ g ≫ w) ≫ w ≫ (b • f') ≫ z) := by
  simp only [Category.assoc, reassoc_of% hy, reassoc_of% hw, hb, one_smul, Linear.smul_comp,
    Linear.comp_smul, e, smul_smul]

/-- The entry of a composite of morphisms between products of divided powers is the composite
of the entries. -/
theorem divEntry_comp {w w' w'' : List (ℤˣ × I × ℕ)} {mu : X}
    {hw : lam + QuantumGroup.Udot.wtDiv α w = mu} {hw' : lam + QuantumGroup.Udot.wtDiv α w' = mu}
    {hw'' : lam + QuantumGroup.Udot.wtDiv α w'' = mu} {t t' t'' : ℤ}
    (φ : U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw t ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ w' lam mu hw' t')
    (ψ : U.divPowObj k α h Q c C hα hQ0 hQ w' lam mu hw' t' ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ w'' lam mu hw'' t'') :
    divEntry (φ ≫ ψ) = divEntry φ ≫ divEntry ψ :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  singleEntry_comp φ ψ

variable (k h Q c) in
/-- The crossing of the two blocks, from one order to the other. -/
def swapBlocks (hw : lam + QuantumGroup.Udot.wtDiv α (twoBlock 1 i q s) = lam - h i lam • α i)
    (hw' : lam + QuantumGroup.Udot.wtDiv α (twoBlock (-1) i s q) = lam - h i lam • α i) :
    U.word k α h Q c (twoBlock 1 i q s) lam _ hw ⟶
      U.word k α h Q c (twoBlock (-1) i s q) lam _ hw' :=
  swapCell (k := k) i hw hw'

variable (k h Q c) in
/-- The crossing back of the two blocks, with its sign. -/
def swapBlocksBack (hw : lam + QuantumGroup.Udot.wtDiv α (twoBlock 1 i q s) = lam - h i lam • α i)
    (hw' : lam + QuantumGroup.Udot.wtDiv α (twoBlock (-1) i s q) = lam - h i lam • α i) :
    U.word k α h Q c (twoBlock (-1) i s q) lam _ hw' ⟶
      U.word k α h Q c (twoBlock 1 i q s) lam _ hw :=
  cell _ _ (((-1 : k) ^ (q * s)) • swapDiagBack k α i q s lam) (id (Submodule.smul_mem _ _ (by
    simpa only [U.obj, U.word, divHom, homMk_val, as_mk] using
      swapDiagBack_mem_cells (k := k) (α := α) i q s lam)))

/-- The crossing back with its sign is that multiple of the crossing back. -/
theorem swapBlocksBack_eq
    (hw : lam + QuantumGroup.Udot.wtDiv α (twoBlock 1 i q s) = lam - h i lam • α i)
    (hw' : lam + QuantumGroup.Udot.wtDiv α (twoBlock (-1) i s q) = lam - h i lam • α i) :
    swapBlocksBack k h Q c hw hw' = ((-1 : k) ^ (q * s)) • swapCellBack (k := k) i hw' hw :=
  cell_smul _ _

include hα hQ0 in
/-- The crossing between the idempotents of the blocks has degree zero. -/
theorem divIdem_swapBlocks_mem_deg
    (hw : lam + QuantumGroup.Udot.wtDiv α (twoBlock 1 i q s) = lam - h i lam • α i)
    (hw' : lam + QuantumGroup.Udot.wtDiv α (twoBlock (-1) i s q) = lam - h i lam • α i) :
    U.divIdem k α h Q c _ lam _ hw ≫ swapBlocks k h Q c hw hw' ≫
        U.divIdem k α h Q c _ lam _ hw' ∈
      (U.grading k α h Q c C hα hQ0 hQ).deg _ _ 0 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact Grading.mem_of_eq (by ring) (Grading.comp_mem
    (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ _ _ hw)
    (Grading.comp_mem (mk_mem_grading_deg _ _ _
      (swapDiag_mem_homogeneousPart (h := h) i C hα q s lam))
      (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ _ _ hw')))

include hα hQ0 in
/-- The crossing back between the idempotents of the blocks has degree zero. -/
theorem divIdem_swapBlocksBack_mem_deg
    (hw : lam + QuantumGroup.Udot.wtDiv α (twoBlock 1 i q s) = lam - h i lam • α i)
    (hw' : lam + QuantumGroup.Udot.wtDiv α (twoBlock (-1) i s q) = lam - h i lam • α i) :
    U.divIdem k α h Q c _ lam _ hw' ≫ swapBlocksBack k h Q c hw hw' ≫
        U.divIdem k α h Q c _ lam _ hw ∈
      (U.grading k α h Q c C hα hQ0 hQ).deg _ _ 0 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact Grading.mem_of_eq (by ring) (Grading.comp_mem
    (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ _ _ hw')
    (Grading.comp_mem (mk_mem_grading_deg _ _ _ (Submodule.smul_mem _ _
      (swapDiagBack_mem_homogeneousPart (h := h) i C hα q s lam)))
      (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ _ _ hw)))

/-- The shifts of the two orders are the same. -/
theorem divShift_twoBlock_swap (t : ℤ) :
    divShift C (twoBlock 1 i q s) + t = divShift C (twoBlock (-1) i s q) + t := by
  rw [divShift_twoBlock, divShift_twoBlock, add_comm (-((C.d i : ℤ) * (q.choose 2 : ℤ)))]

include hQ0 in
/-- The crossing and the crossing back, with their sign, are inverse between the idempotents. -/
theorem divIdem_swapBlocks_comp_back (hα2 : h i (α i) = 2)
    (hqs : h i lam + q ≤ s)
    (hw : lam + QuantumGroup.Udot.wtDiv α (twoBlock 1 i q s) = lam - h i lam • α i)
    (hw' : lam + QuantumGroup.Udot.wtDiv α (twoBlock (-1) i s q) = lam - h i lam • α i) :
    (U.divIdem k α h Q c _ lam _ hw ≫ swapBlocks k h Q c hw hw' ≫
        U.divIdem k α h Q c _ lam _ hw') ≫
      (U.divIdem k α h Q c _ lam _ hw' ≫ swapBlocksBack k h Q c hw hw' ≫
        U.divIdem k α h Q c _ lam _ hw) = U.divIdem k α h Q c _ lam _ hw := by
  have e := swapCell_swapCellBack (h := h) (Q := Q) (c := c) (k := k)
    (R := fun lam x y => coreRel (Ex := LeftGen I X) k α Q lam x y ∪ extendedRel k α h c lam x y)
    i (hQ0 i) hα2 hqs hw hw'
  rw [swapBlocksBack_eq]
  exact sandwich_comp_smul (by rw [← mul_pow, neg_one_mul, neg_neg, one_pow])
    (U.divIdem_comp_self k α h Q c hQ0 _ lam _ hw') e

include hQ0 in
/-- The crossing back and the crossing, with their sign, are inverse between the idempotents. -/
theorem divIdem_swapBlocksBack_comp (hα2 : h i (α i) = 2)
    (hqs : (s : ℤ) ≤ h i lam + q)
    (hw : lam + QuantumGroup.Udot.wtDiv α (twoBlock 1 i q s) = lam - h i lam • α i)
    (hw' : lam + QuantumGroup.Udot.wtDiv α (twoBlock (-1) i s q) = lam - h i lam • α i) :
    (U.divIdem k α h Q c _ lam _ hw' ≫ swapBlocksBack k h Q c hw hw' ≫
        U.divIdem k α h Q c _ lam _ hw) ≫
      (U.divIdem k α h Q c _ lam _ hw ≫ swapBlocks k h Q c hw hw' ≫
        U.divIdem k α h Q c _ lam _ hw') = U.divIdem k α h Q c _ lam _ hw' := by
  have e := swapCellBack_swapCell (h := h) (Q := Q) (c := c) (k := k)
    (R := fun lam x y => coreRel (Ex := LeftGen I X) k α Q lam x y ∪ extendedRel k α h c lam x y)
    i (hQ0 i) hα2 hqs hw hw'
  rw [swapBlocksBack_eq]
  exact smul_sandwich_comp (by rw [← mul_pow, neg_one_mul, neg_neg, one_pow])
    (U.divIdem_comp_self k α h Q c hQ0 _ lam _ hw) e

include hα in
/-- The simple coroot is `2` on its root. -/
theorem coroot_simpleRoot (i : I) : h i (α i) = 2 :=
  (hα i i).trans (C.cartan_diag i)

/-- The two orders of the blocks with `⟨h_i, λ⟩ = s - q` are isomorphic. -/
def blocksSwapIso (hab : ((1 : ℤˣ) : ℤ) * h i lam = (s : ℤ) - q)
    (hab' : ((-1 : ℤˣ) : ℤ) * h i lam = (q : ℤ) - s) (t : ℤ) :
    blocksObj k α h Q c C hα hQ0 hQ 1 i lam q s hab t ≅
      blocksObj k α h Q c C hα hQ0 hQ (-1) i lam s q hab' t :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  { hom := idemMap (he := U.divIdem_comp_self k α h Q c hQ0 _ _ _ _)
      (hd := U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ _ _ _)
      (he' := U.divIdem_comp_self k α h Q c hQ0 _ _ _ _)
      (hd' := U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ _ _ _)
      (U.divIdem k α h Q c _ lam _ (add_wtDiv_twoBlock α h hab) ≫
        swapBlocks k h Q c (add_wtDiv_twoBlock α h hab) (add_wtDiv_twoBlock α h hab') ≫
          U.divIdem k α h Q c _ lam _ (add_wtDiv_twoBlock α h hab'))
      (Grading.mem_of_eq (by rw [divShift_twoBlock_swap, sub_self])
        (divIdem_swapBlocks_mem_deg (hα := hα) (hQ0 := hQ0) (hQ := hQ) _ _))
      (idem_sandwich_idem _ (U.divIdem_comp_self k α h Q c hQ0 _ _ _ _)
        (U.divIdem_comp_self k α h Q c hQ0 _ _ _ _))
    inv := idemMap (he := U.divIdem_comp_self k α h Q c hQ0 _ _ _ _)
      (hd := U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ _ _ _)
      (he' := U.divIdem_comp_self k α h Q c hQ0 _ _ _ _)
      (hd' := U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ _ _ _)
      (U.divIdem k α h Q c _ lam _ (add_wtDiv_twoBlock α h hab') ≫
        swapBlocksBack k h Q c (add_wtDiv_twoBlock α h hab) (add_wtDiv_twoBlock α h hab') ≫
          U.divIdem k α h Q c _ lam _ (add_wtDiv_twoBlock α h hab))
      (Grading.mem_of_eq (by rw [divShift_twoBlock_swap, sub_self])
        (divIdem_swapBlocksBack_mem_deg (hα := hα) (hQ0 := hQ0) (hQ := hQ) _ _))
      (idem_sandwich_idem _ (U.divIdem_comp_self k α h Q c hQ0 _ _ _ _)
        (U.divIdem_comp_self k α h Q c hQ0 _ _ _ _))
    hom_inv_id := singleEntry_injective ((singleEntry_comp _ _).trans
      ((divIdem_swapBlocks_comp_back (hQ0 := hQ0) (coroot_simpleRoot (hα := hα) i)
        (by simp at hab; omega) _ _).trans singleEntry_id.symm))
    inv_hom_id := singleEntry_injective ((singleEntry_comp _ _).trans
      ((divIdem_swapBlocksBack_comp (hQ0 := hQ0) (coroot_simpleRoot (hα := hα) i)
        (by simp at hab; omega) _ _).trans singleEntry_id.symm)) }

/-- **The two forms and the cups**: the isomorphism of the two orders carries a cup to a unit
multiple of the cup in the other order. -/
theorem exists_cupHom_blocksSwap (hab : ((1 : ℤˣ) : ℤ) * h i lam = (s : ℤ) - q)
    (hab' : ((-1 : ℤˣ) : ℤ) * h i lam = (q : ℤ) - s) (t t' : ℤ) (ht : t - t' = (C.d i : ℤ)) :
    ∃ u : kˣ,
      divEntry (cupHom k α h Q c C hα hQ0 hQ hab t t' ht ≫
          (blocksSwapIso (succ_sub_succ h hab) (succ_sub_succ h hab') t').hom) =
        (u : k) • divEntry ((blocksSwapIso hab hab' t).hom ≫
          cupHom k α h Q c C hα hQ0 hQ hab' t t' ht) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have e := cupCell_swapCell (h := h) (Q := Q) (c := c) (k := k) (a := lam)
    (mu := lam - h i lam • α i)
    (R := fun lam x y => coreRel (Ex := LeftGen I X) k α Q lam x y ∪ extendedRel k α h c lam x y)
    i (hQ0 i) (coroot_simpleRoot (hα := hα) i)
    (fun μ => (Fact.out : IsBubbleCompatible α h Q c).1 μ i) (by simp at hab; omega)
    (add_wtDiv_twoBlock α h hab) (add_wtDiv_twoBlock α h hab')
    (add_wtDiv_twoBlock α h (succ_sub_succ h hab))
    (add_wtDiv_twoBlock α h (succ_sub_succ h hab'))
  have e₂ : ∀ {ε : ℤˣ} {a b : ℕ} (hb : (ε : ℤ) * h i lam = (b : ℤ) - a),
      blocksCup k α h Q c ε i lam a b hb =
        U.divIdem k α h Q c _ lam _ (add_wtDiv_twoBlock α h hb) ≫
          ((cupScale c ε i (wordAct (act α) (List.replicate b (-ε, i)) lam) : k) •
            cupCell (k := k) (R := fun lam x y =>
              coreRel (Ex := LeftGen I X) k α Q lam x y ∪ extendedRel k α h c lam x y)
              (add_wtDiv_twoBlock α h hb) (add_wtDiv_twoBlock α h (succ_sub_succ h hb))) ≫
            U.divIdem k α h Q c _ lam _ (add_wtDiv_twoBlock α h (succ_sub_succ h hb)) :=
    fun hb => congrArg (fun η => _ ≫ η ≫ _) (cell_smul _ _)
  refine ⟨cupScale c 1 i (wordAct (act α) (List.replicate s (-1, i)) lam) *
    ((-1) ^ (q + s + 1) * c lam i), ?_⟩
  have main : blocksCup k α h Q c 1 i lam q s hab ≫
      (U.divIdem k α h Q c _ lam _ (add_wtDiv_twoBlock α h (succ_sub_succ h hab)) ≫
        swapBlocks k h Q c (add_wtDiv_twoBlock α h (succ_sub_succ h hab))
          (add_wtDiv_twoBlock α h (succ_sub_succ h hab')) ≫
        U.divIdem k α h Q c _ lam _ (add_wtDiv_twoBlock α h (succ_sub_succ h hab'))) =
      ((cupScale c 1 i (wordAct (act α) (List.replicate s (-1, i)) lam) *
        ((-1) ^ (q + s + 1) * c lam i) : kˣ) : k) •
        ((U.divIdem k α h Q c _ lam _ (add_wtDiv_twoBlock α h hab) ≫
          swapBlocks k h Q c (add_wtDiv_twoBlock α h hab) (add_wtDiv_twoBlock α h hab') ≫
          U.divIdem k α h Q c _ lam _ (add_wtDiv_twoBlock α h hab')) ≫
          blocksCup k α h Q c (-1) i lam s q hab') := by
    rw [e₂ hab, e₂ hab']
    refine (sandwich_smul_comm
      (b := ((cupScale c (-1) i (wordAct (act α) (List.replicate q (- -1, i)) lam) : kˣ) : k))
      (U.divIdem_comp_self k α h Q c hQ0 _ _ _ _)
      (U.divIdem_comp_self k α h Q c hQ0 _ _ _ _) ?_ e).trans ?_
    · simp [cupScale]
    · push_cast
      rfl
  have h₁ := divEntry_comp (cupHom k α h Q c C hα hQ0 hQ hab t t' ht)
    (blocksSwapIso (succ_sub_succ h hab) (succ_sub_succ h hab') t').hom
  have h₂ := divEntry_comp (blocksSwapIso hab hab' t).hom
    (cupHom k α h Q c C hα hQ0 hQ hab' t t' ht)
  exact h₁.trans (main.trans (congrArg _ h₂.symm))

end FoamCat

end
