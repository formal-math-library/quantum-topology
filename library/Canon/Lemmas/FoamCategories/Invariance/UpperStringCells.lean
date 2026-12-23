/-
The contraction of the string `E F` next to a Rickard complex, as 2-morphisms.
-/
import Canon.Lemmas.FoamCategories.Invariance.StringCells
import Canon.Lemmas.FoamCategories.Invariance.UpperStringContraction

/-!
# The contracting homotopy of the string `E F`, as 2-morphisms

For `⟨h_i, λ⟩ = 1 - l + r`, `l` or `r` zero, the differentials `e ; cup ; e` between the divided
powers `E_i^(l + q) F_i^(r + q) 1_λ` have as contracting homotopy the caps of the inverse Rickard
complex, times `(-1) ^ (l + q) c(λ, i)⁻¹` (`FoamCat.cupCell_capCell_upperString_zero`,
`FoamCat.cupCell_capCell_upperString_succ`).

## Main results

* `FoamCat.cupCell_capCell_upperString_zero`, `FoamCat.cupCell_capCell_upperString_succ`,
  `FoamCat.capDiagram_upperString_mem_homogeneousPart`.
-/

universe u v w

open CategoryTheory PresentedBicategory KacMoody KLRAlgebra

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

variable (a : X) (i : I) (l r q : ℕ)

/-- The operator of the longest crossing of the strands `E_i`. -/
theorem P_mul_diagOp_signedLong_left_upper [HasCoreRel α Q R] (hQ0 : Q i i = 0) :
    (upperStringOps α R a i l r).P q *
        diagOp α R a (signedLong k α a 1 i (l + q) [] (List.replicate (r + q) (-1, i))) =
      (upperStringOps α R a i l r).P q * nilLong ((upperStringOps α R a i l r).T q) (l + q) := by
  have hS := (isStringData_upperStringOps R (α := α) a i l r hQ0).left q
  have hop : diagOp α R a (signedLong k α a 1 i (l + q) [] (List.replicate (r + q) (-1, i))) =
      (1 : k) ^ (l + q).choose 2 • ((List.range (l + q)).reverse.map fun j =>
        ((List.range j).map ((upperStringOps α R a i l r).T q)).prod).prod := by
    have e := whisk_longCross (k := k) (α := α) (Ex := LeftGen I X) (lam := a) 1 i (l + q) []
      (List.replicate (r + q) (-1, i)) [] [] rfl
    simp only [List.nil_append] at e
    rw [diagOp, signedLong, if_pos rfl, one_smul, one_pow, one_smul, ← e]
    change blockOp α R a [] (List.replicate (r + q) (-1, i))
      (KacMoody.longCross k α _ 1 i (l + q) [] []) = _
    rw [KacMoody.longCross, blockOp_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    rw [Function.comp_apply, blockOp_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    rw [Function.comp_apply, blockOp_strandCross_up]
    simp [upperStringOps]
  rw [hop]
  exact mul_listLong_eq hS (1 : k) (fun x => (one_smul k _).symm) le_rfl

/-- The operator of the signed longest crossing of the strands `F_i`. -/
theorem P_mul_diagOp_signedLong_right_upper [HasCoreRel α Q R] (hQ0 : Q i i = 0) :
    (upperStringOps α R a i l r).P q *
        diagOp α R a (signedLong k α a (-1) i (r + q) (List.replicate (l + q) (1, i)) []) =
      (upperStringOps α R a i l r).P q * nilLong ((upperStringOps α R a i l r).U q) (r + q) := by
  have hS := (isStringData_upperStringOps R (α := α) a i l r hQ0).right q
  have hop : diagOp α R a (signedLong k α a (-1) i (r + q) (List.replicate (l + q) (1, i)) []) =
      (-1 : k) ^ (r + q).choose 2 • ((List.range (r + q)).reverse.map fun j =>
        ((List.range j).map fun x => ZcrossF a
          (List.replicate x (-1, i) ++ List.replicate (l + q) (1, i)) i i
          (List.replicate (r + q - 2 - x) (-1, i))).prod).prod := by
    have e := whisk_longCross (k := k) (α := α) (Ex := LeftGen I X) (lam := a) (-1) i (r + q)
      (List.replicate (l + q) (1, i)) [] [] [] rfl
    simp only [List.append_nil] at e
    rw [diagOp, signedLong, if_neg (by decide), map_smul, ← e]
    rw [show List.replicate (l + q) ((1 : ℤˣ), i) =
      (List.replicate (l + q) ((1 : ℤˣ), i)).reverse from List.reverse_replicate.symm]
    change _ • blockOp α R a (List.replicate (l + q) (1, i)) []
      (KacMoody.longCross k α _ (-1) i (r + q) [] []) = _
    rw [KacMoody.longCross, blockOp_list_prod, List.map_map]
    congr 2
    refine List.map_congr_left fun j _ => ?_
    rw [Function.comp_apply, blockOp_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    rw [Function.comp_apply, blockOp_strandCross_down]
    simp
  rw [hop]
  exact mul_listLong_eq hS (-1 : k) (fun x => by
    ext f : 1
    simp [upperStringOps]) le_rfl

/-- The operator of the staircase of the strands `E_i`. -/
theorem diagOp_stairDots_left_upper [HasCoreRel α Q R] (hQ0 : Q i i = 0) :
    diagOp α R a (KacMoody.stairDots k α a 1 i (l + q) [] (List.replicate (r + q) (-1, i))) =
      nilStair ((upperStringOps α R a i l r).X q) (l + q) := by
  rw [← listStair_eq ((isStringData_upperStringOps R (α := α) a i l r hQ0).left q)]
  have e := whisk_stairDots (k := k) (α := α) (Ex := LeftGen I X) (lam := a) 1 i (l + q) []
    (List.replicate (r + q) (-1, i)) [] [] rfl
  simp only [List.nil_append] at e
  rw [diagOp, ← e]
  change blockOp α R a [] (List.replicate (r + q) (-1, i))
    (KacMoody.stairDots k α _ 1 i (l + q) [] []) = _
  rw [KacMoody.stairDots, blockOp_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  rw [Function.comp_apply, blockOp_pow, blockOp_strandDot_up]
  simp [upperStringOps]

/-- The operator of the staircase of the strands `F_i`. -/
theorem diagOp_stairDots_right_upper [HasCoreRel α Q R] (hQ0 : Q i i = 0) :
    diagOp α R a (KacMoody.stairDots k α a (-1) i (r + q) (List.replicate (l + q) (1, i)) []) =
      nilStair ((upperStringOps α R a i l r).Y q) (r + q) := by
  rw [← listStair_eq ((isStringData_upperStringOps R (α := α) a i l r hQ0).right q)]
  have e := whisk_stairDots (k := k) (α := α) (Ex := LeftGen I X) (lam := a) (-1) i (r + q)
    (List.replicate (l + q) (1, i)) [] [] [] rfl
  simp only [List.append_nil] at e
  rw [diagOp, ← e]
  rw [show List.replicate (l + q) ((1 : ℤˣ), i) =
    (List.replicate (l + q) ((1 : ℤˣ), i)).reverse from List.reverse_replicate.symm]
  change blockOp α R a (List.replicate (l + q) (1, i)) []
    (KacMoody.stairDots k α _ (-1) i (r + q) [] []) = _
  rw [KacMoody.stairDots, blockOp_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  rw [Function.comp_apply, blockOp_pow, blockOp_strandDot_down]
  simp [upperStringOps]

/-- The operator of the idempotent of two blocks. -/
theorem P_mul_diagOp_seqIdem_upper [HasCoreRel α Q R] (hQ0 : Q i i = 0) :
    (upperStringOps α R a i l r).P q *
        diagOp α R a (seqIdem k α a (twoBlock 1 i (l + q) (r + q)) []) =
      (upperStringOps α R a i l r).idem l r q := by
  have hS := isStringData_upperStringOps R (α := α) a i l r hQ0
  have cT : Commute ((upperStringOps α R a i l r).P q)
      (nilLong ((upperStringOps α R a i l r).T q) (l + q)) :=
    (hS.left q).nilLong_comm le_rfl
  have cX : Commute ((upperStringOps α R a i l r).P q)
      (nilStair ((upperStringOps α R a i l r).X q) (l + q)) :=
    ((hS.left q).isCut_nilStair le_rfl).comm
  rw [seqIdem_twoBlock, blockIdem_eq_signedLong_mul, blockIdem_eq_signedLong_mul,
    StringData.idem, StringData.long, StringData.stair]
  have eX := diagOp_stairDots_left_upper (R := R) (α := α) a i l r q hQ0
  have eY := diagOp_stairDots_right_upper (R := R) (α := α) a i l r q hQ0
  have eT := P_mul_diagOp_signedLong_left_upper (R := R) (α := α) a i l r q hQ0
  have eU := P_mul_diagOp_signedLong_right_upper (R := R) (α := α) a i l r q hQ0
  simp only [diagOp, map_mul] at eX eY eT eU ⊢
  rw [eX, eY]
  generalize rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
    (signedLong k α a 1 i (l + q) [] (List.replicate (r + q) (-1, i))) = L at eT ⊢
  generalize rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
    (signedLong k α a (-1) i (r + q) (List.replicate (l + q) (1, i)) []) = M at eU ⊢
  simp only [← mul_assoc]
  rw [eT, cT.eq, mul_assoc (nilLong _ _) _ (nilStair _ _), cX.eq, ← mul_assoc,
    mul_assoc _ ((upperStringOps α R a i l r).P q) M, eU]
  simp only [mul_assoc, cX.symm.left_comm, cT.symm.left_comm, (hS.commute_long_stair q).left_comm]

/-- The operator of the cup between the two blocks. -/
theorem diagOp_cupDiagram_upper :
    diagOp α R a (cupDiagram k α a 1 i (l + q) (r + q)) = (upperStringOps α R a i l r).cup q := by
  have e := rep_whisk_gen (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) (R := R) a a [] [] (List.replicate (l + q) ((1 : ℤˣ), i))
    (List.replicate (r + q) ((-1 : ℤˣ), i)) (Gen.lunit i) rfl
  simp only [whisk_nil, List.reverse_nil, List.append_nil, List.reverse_replicate] at e
  simp only [diagOp, cupDiagram, cupGen, if_true]
  exact e

/-- The operator of the cap diagram between the two blocks. -/
theorem P_mul_diagOp_capDiagram_upper [HasCoreRel α Q R] (hQ0 : Q i i = 0) :
    (upperStringOps α R a i l r).P (q + 1) * diagOp α R a (capDiagram k α a 1 i (l + q) (r + q)) =
      (upperStringOps α R a i l r).fall l r q := by
  have hS := isStringData_upperStringOps R (α := α) a i l r hQ0
  have cT : Commute ((upperStringOps α R a i l r).P (q + 1))
      (nilLong ((upperStringOps α R a i l r).T (q + 1)) (l + (q + 1))) :=
    (hS.left (q + 1)).nilLong_comm le_rfl
  have e := rep_whisk_gen (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) (R := R) a a [] [] (List.replicate (l + q) ((1 : ℤˣ), i))
    (List.replicate (r + q) ((-1 : ℤˣ), i)) (Gen.counit i) rfl
  simp only [whisk_nil, List.reverse_nil, List.append_nil, List.reverse_replicate] at e
  have eX := diagOp_stairDots_left_upper (R := R) (α := α) a i l r q hQ0
  have eY := diagOp_stairDots_right_upper (R := R) (α := α) a i l r q hQ0
  have eT := P_mul_diagOp_signedLong_left_upper (R := R) (α := α) a i l r (q + 1) hQ0
  have eU := P_mul_diagOp_signedLong_right_upper (R := R) (α := α) a i l r (q + 1) hQ0
  simp only [capDiagram, capGen, if_true,
    show l + q + 1 = l + (q + 1) by omega, show r + q + 1 = r + (q + 1) by omega, diagOp,
    map_mul] at eX eY eT eU ⊢
  rw [eX, eY, e, StringData.fall, StringData.long, StringData.stair]
  simp only [← mul_assoc]
  rw [eT, cT.eq, mul_assoc (nilLong _ _) _ (rep _ _ _ _ _ _ _ _), eU, ← mul_assoc]
  rfl

/-- The composite of the differential with the cap diagram between the idempotents, as
operators. -/
theorem P_mul_cup_cap_upper [HasCoreRel α Q R] (hQ0 : Q i i = 0) :
    (upperStringOps α R a i l r).P q *
        (diagOp α R a (seqIdem k α a (twoBlock 1 i (l + q) (r + q)) []) *
          (diagOp α R a (cupDiagram k α a 1 i (l + q) (r + q)) *
          (diagOp α R a (seqIdem k α a (twoBlock 1 i (l + q + 1) (r + q + 1)) []) *
          (diagOp α R a (capDiagram k α a 1 i (l + q) (r + q)) *
          diagOp α R a (seqIdem k α a (twoBlock 1 i (l + q) (r + q)) []))))) =
      (upperStringOps α R a i l r).rise l r q * (upperStringOps α R a i l r).fall l r q := by
  refine proj_mul_eq_rise_mul_fall (isStringData_upperStringOps R (α := α) a i l r hQ0) q
    (P_mul_diagOp_seqIdem_upper (R := R) (α := α) a i l r q hQ0) ?_
    (diagOp_cupDiagram_upper (R := R) a i l r q)
    (P_mul_diagOp_capDiagram_upper (R := R) (α := α) a i l r q hQ0)
  simpa only [← add_assoc] using P_mul_diagOp_seqIdem_upper (R := R) (α := α) a i l r (q + 1) hQ0

/-- The composite of the cap diagram with the differential between the idempotents, as
operators. -/
theorem P_mul_cap_cup_upper [HasCoreRel α Q R] (hQ0 : Q i i = 0) :
    (upperStringOps α R a i l r).P (q + 1) *
        (diagOp α R a (seqIdem k α a (twoBlock 1 i (l + q + 1) (r + q + 1)) []) *
          (diagOp α R a (capDiagram k α a 1 i (l + q) (r + q)) *
          (diagOp α R a (seqIdem k α a (twoBlock 1 i (l + q) (r + q)) []) *
          (diagOp α R a (cupDiagram k α a 1 i (l + q) (r + q)) *
          diagOp α R a (seqIdem k α a (twoBlock 1 i (l + q + 1) (r + q + 1)) []))))) =
      (upperStringOps α R a i l r).fall l r q * (upperStringOps α R a i l r).rise l r q := by
  refine proj_mul_eq_fall_mul_rise (isStringData_upperStringOps R (α := α) a i l r hQ0) q
    (P_mul_diagOp_seqIdem_upper (R := R) (α := α) a i l r q hQ0) ?_
    (diagOp_cupDiagram_upper (R := R) a i l r q)
    (P_mul_diagOp_capDiagram_upper (R := R) (α := α) a i l r q hQ0)
  simpa only [← add_assoc] using P_mul_diagOp_seqIdem_upper (R := R) (α := α) a i l r (q + 1) hQ0

/-- The cap diagram of the string has degree opposite to that of its cup. -/
theorem capDiagram_upperString_mem_homogeneousPart (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hn : h i a = 1 - (l : ℤ) + r) :
    capDiagram k α a 1 i (l + q) (r + q) ∈
      PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h))
      (-((C.d i : ℤ) * (l + r + 2 * q))) := by
  have hw := coroot_wordAct_replicate (α := α) C hα (-1) i (r + q) a
  have hg : gen k α a (List.replicate (l + q) (1, i)) (capGen 1 i)
      (List.replicate (r + q) (-1, i)) ∈
      PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) ((C.d i : ℤ) * (l + r + 2 * q)) := by
    refine mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _) ?_
    simp only [capGen, if_true, Gen.counit,
      Gen.deg]
    rw [hw, hn]
    push_cast
    ring
  refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
    (mul_mem_homogeneousPart
      (Submodule.smul_mem _ _
        (KacMoody.longCross_mem_homogeneousPart C _ hα a 1 i (l + q + 1) _ _))
      (Submodule.smul_mem _ _
        (KacMoody.longCross_mem_homogeneousPart C _ hα a (-1) i (r + q + 1) _ _))) hg)
    (mul_mem_homogeneousPart (KacMoody.stairDots_mem_homogeneousPart C _ hα a 1 i (l + q) _ _)
      (KacMoody.stairDots_mem_homogeneousPart C _ hα a (-1) i (r + q) _ _))) ?_
  simp only [Nat.choose_succ_succ', Nat.choose_one_right]
  push_cast
  ring

section Cells

variable [HasCoreRel α Q R] [HasLeftRel α h Q c R] {mu : X}

/-- **The first term of the string**: the differential followed by the cap diagram times
`(-1) ^ l c(a, i)⁻¹` is the idempotent of the divided powers. -/
theorem cupCell_capCell_upperString_zero (hQ0 : Q i i = 0) (hα2 : h i (α i) = 2)
    (hc : ∀ μ, c (μ + α i) i = c μ i) (hlr : l = 0 ∨ r = 0) (hn : h i a = 1 - (l : ℤ) + r)
    (hw₀ : a + QuantumGroup.Udot.wtDiv α (twoBlock 1 i l r) = mu)
    (hw₁ : a + QuantumGroup.Udot.wtDiv α (twoBlock 1 i (l + 1) (r + 1)) = mu) :
    divIdem _ a mu hw₀ ≫
      (cupCell (R := R) (k := k) (a := l) (b := r) hw₀ hw₁ ≫ divIdem _ a mu hw₁ ≫
        (((-1 : k) ^ l * (((c a i)⁻¹ : kˣ) : k)) •
          capCell (R := R) (k := k) (a := l) (b := r) hw₁ hw₀) ≫
          divIdem _ a mu hw₀) =
      divIdem _ a mu hw₀ := by
  refine cupCell_capCell_eq_divIdem a 1 _ hw₀ hw₁ ?_
  have key := rise_mul_upperFallBack_zero (R := R) (c := c) (α := α) (h := h) (Q := Q)
    a i l r hQ0 hα2 hc hlr hn
  have eC := P_mul_cup_cap_upper (R := R) (α := α) a i l r 0 hQ0
  have eE := P_mul_diagOp_seqIdem_upper (R := R) (α := α) a i l r 0 hQ0
  have hP : (P a [] (plainWord (twoBlock 1 i l r)) : Module.End k (UFam k α R a)) =
      (upperStringOps α R a i l r).P 0 := by
    simp [upperStringOps, plainWord_twoBlock]
  simp only [add_zero] at eC eE
  rw [hP, eE, ← key]
  simp only [mul_smul_comm, smul_mul_assoc, eC, upperFallBack, smul_smul]
  simp

/-- **The step of the string**: the cap diagrams times `(-1) ^ (l + q) c(a, i)⁻¹` contract the
differential on the divided powers. -/
theorem cupCell_capCell_upperString_succ (hQ0 : Q i i = 0) (hα2 : h i (α i) = 2)
    (hc : ∀ μ, c (μ + α i) i = c μ i) (hn : h i a = 1 - (l : ℤ) + r)
    (hw₀ : a + QuantumGroup.Udot.wtDiv α (twoBlock 1 i (l + q) (r + q)) = mu)
    (hw₁ : a + QuantumGroup.Udot.wtDiv α (twoBlock 1 i (l + q + 1) (r + q + 1)) = mu)
    (hw₂ : a + QuantumGroup.Udot.wtDiv α
      (twoBlock 1 i (l + q + 1 + 1) (r + q + 1 + 1)) = mu) :
    divIdem _ a mu hw₁ ≫
        (cupCell (R := R) (k := k) (a := l + q + 1) (b := r + q + 1) hw₁ hw₂ ≫
          divIdem _ a mu hw₂ ≫
            (((-1 : k) ^ (l + q + 1) * (((c a i)⁻¹ : kˣ) : k)) •
              capCell (R := R) (k := k) (a := l + q + 1) (b := r + q + 1) hw₂ hw₁) ≫
              divIdem _ a mu hw₁) +
      divIdem _ a mu hw₁ ≫
        ((((-1 : k) ^ (l + q) * (((c a i)⁻¹ : kˣ) : k)) •
            capCell (R := R) (k := k) (a := l + q) (b := r + q) hw₁ hw₀) ≫
          divIdem _ a mu hw₀ ≫
            cupCell (R := R) (k := k) (a := l + q) (b := r + q) hw₀ hw₁ ≫
            divIdem _ a mu hw₁) =
      divIdem _ a mu hw₁ := by
  refine cupCell_capCell_add_eq_divIdem a 1 _ _ hw₀ hw₁ hw₂ ?_
  have key := rise_mul_upperFallBack_succ (R := R) (c := c) (α := α) (h := h) (Q := Q)
    a i l r hQ0 hα2 hc hn q
  have eC := P_mul_cup_cap_upper (R := R) (α := α) a i l r (q + 1) hQ0
  have eC' := P_mul_cap_cup_upper (R := R) (α := α) a i l r q hQ0
  have eE := P_mul_diagOp_seqIdem_upper (R := R) (α := α) a i l r (q + 1) hQ0
  have hP : (P a [] (plainWord (twoBlock 1 i (l + q + 1) (r + q + 1))) :
      Module.End k (UFam k α R a)) = (upperStringOps α R a i l r).P (q + 1) := by
    simp [upperStringOps, plainWord_twoBlock, show l + (q + 1) = l + q + 1 by omega,
      show r + (q + 1) = r + q + 1 by omega]
  simp only [show l + (q + 1) = l + q + 1 by omega, show r + (q + 1) = r + q + 1 by omega] at eC eE
  rw [hP, eE, ← key]
  simp only [mul_smul_comm, smul_mul_assoc, eC, eC', upperFallBack, smul_smul,
    show l + (q + 1) = l + q + 1 by omega]
  simp

end Cells

end FoamCat
