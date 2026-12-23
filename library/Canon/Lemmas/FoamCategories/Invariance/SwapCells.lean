/-
The full sideways crossings as 2-morphisms between divided powers.
-/
import Canon.Lemmas.FoamCategories.Invariance.SwapCurl
import Canon.Lemmas.FoamCategories.Invariance.SwapDiagrams
import Canon.Lemmas.FoamCategories.Invariance.UpperStringCells

/-!
# The two forms `E_i^(q) F_i^(s)` and `F_i^(s) E_i^(q)`

The full sideways crossings as 2-morphisms `FoamCat.swapCell` and `FoamCat.swapCellBack` between
`E_i^q F_i^s 1_λ` and `F_i^s E_i^q 1_λ`.  They are homogeneous of degree zero, and for
`q - s + ⟨h_i, λ⟩ = 0` they are inverse to each other between the idempotents of the divided powers
up to the sign `(-1) ^ (q s)` (`FoamCat.swapCell_swapCellBack`, `FoamCat.swapCellBack_swapCell`)
and commute with the cups between the blocks up to the unit `(-1) ^ (q + s + 1) c(λ, i)`
(`FoamCat.cupCell_swapCell`).

## Main results

* `FoamCat.swapCell_swapCellBack`, `FoamCat.swapCellBack_swapCell`, `FoamCat.cupCell_swapCell`.
-/

universe u v w

open CategoryTheory PresentedBicategory KacMoody KLRAlgebra

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

section StringData

/-- The idempotents of a string absorb the smaller idempotent before the cup. -/
theorem idem_mul_cup_mul_idem {A : Type*} [Ring A] {S : StringData A} {l r : ℕ}
    (hS : IsStringData S l r) (q : ℕ) :
    S.idem l r q * (S.cup q * S.idem l r (q + 1)) = S.cup q * S.idem l r (q + 1) := by
  rw [StringData.idem, StringData.idem, ← mul_assoc (S.cup q), hS.cup_mul_long]
  simp only [← mul_assoc]
  rw [hS.long_stair_long]

end StringData

variable (k α) (i : I)

/-- The diagram of the full sideways crossing from `E_i^q F_i^s` to `F_i^s E_i^q`. -/
noncomputable def swapDiag (q s : ℕ) (lam : X) : PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  rectDiag α (1, i) (-1, i) (fun μ => KacMoody.sigma k α μ i i) q s lam

/-- The diagram of the full sideways crossing from `F_i^s E_i^q` to `E_i^q F_i^s`. -/
noncomputable def swapDiagBack (q s : ℕ) (lam : X) :
    PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  rectDiag α (-1, i) (1, i) (fun μ => KacMoody.sigma' k α μ i i) s q lam

variable {k α}

/-- The diagram of the crossing, in the spans between the words of the blocks. -/
theorem swapDiag_mem_cells (q s : ℕ) (lam : X) :
    swapDiag k α i q s lam ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam (plainWord (twoBlock 1 i q s)) (plainWord (twoBlock (-1) i s q)) := by
  rw [plainWord_twoBlock, plainWord_twoBlock, neg_neg]
  exact rectDiag_mem_cells (fun μ => KacMoody.sigma_mem_cells μ i i) q s lam

/-- The diagram of the crossing back, in the spans between the words of the blocks. -/
theorem swapDiagBack_mem_cells (q s : ℕ) (lam : X) :
    swapDiagBack k α i q s lam ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam (plainWord (twoBlock (-1) i s q)) (plainWord (twoBlock 1 i q s)) := by
  rw [plainWord_twoBlock, plainWord_twoBlock, neg_neg]
  exact rectDiag_mem_cells (fun μ => KacMoody.sigma'_mem_cells μ i i) s q lam

/-- The diagram of the crossing has degree zero. -/
theorem swapDiag_mem_homogeneousPart (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (q s : ℕ) (lam : X) :
    swapDiag k α i q s lam ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) 0 :=
  rectDiag_mem_homogeneousPart (fun μ => KacMoody.sigma_mem_homogeneousPart _ hα μ i i) q s lam

/-- The diagram of the crossing back has degree zero. -/
theorem swapDiagBack_mem_homogeneousPart (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (q s : ℕ) (lam : X) :
    swapDiagBack k α i q s lam ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) 0 :=
  rectDiag_mem_homogeneousPart (fun μ => KacMoody.sigma'_mem_homogeneousPart hα μ i i) s q lam

/-- The 2-morphism of the full sideways crossing from `E_i^q F_i^s` to `F_i^s E_i^q`. -/
noncomputable def swapCell {lam mu : X} {q s : ℕ}
    (hw : lam + QuantumGroup.Udot.wtDiv α (twoBlock 1 i q s) = mu)
    (hw' : lam + QuantumGroup.Udot.wtDiv α (twoBlock (-1) i s q) = mu) :
    (divHom _ lam mu hw : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
      (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ PresentedBicategory.mk mu) ⟶
      divHom _ lam mu hw' :=
  cell _ _ (swapDiag k α i q s lam) (id (by
    simpa only [divHom, homMk_val, as_mk] using swapDiag_mem_cells (k := k) (α := α) i q s lam))

/-- The 2-morphism of the full sideways crossing from `F_i^s E_i^q` to `E_i^q F_i^s`. -/
noncomputable def swapCellBack {lam mu : X} {q s : ℕ}
    (hw' : lam + QuantumGroup.Udot.wtDiv α (twoBlock (-1) i s q) = mu)
    (hw : lam + QuantumGroup.Udot.wtDiv α (twoBlock 1 i q s) = mu) :
    (divHom _ lam mu hw' : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
      (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ PresentedBicategory.mk mu) ⟶
      divHom _ lam mu hw :=
  cell _ _ (swapDiagBack k α i q s lam) (id (by
    simpa only [divHom, homMk_val, as_mk] using
      swapDiagBack_mem_cells (k := k) (α := α) i q s lam))

section Operators

variable (a : X)

variable [HasCoreRel α Q R]

/-- The idempotent of `E_i^(l + q) F_i^(r + q)` as an operator of the crossing data. -/
theorem swapUp_idem_eq (l r q : ℕ) :
    (blockSwapUp k α R h c a i).idem (l + q) (r + q) = (upperStringOps α R a i l r).idem l r q := by
  have hA : (blockSwapUp k α R h c a i).crossesA [] ((blockSwapUp k α R h c a i).wb (r + q))
      (l + q) =
      (upperStringOps α R a i l r).T q := funext fun x => by
    simp [SwapData.crossesA, SwapData.wa, SwapData.wb, blockSwapUp, upperStringOps]
  have hB : (blockSwapUp k α R h c a i).crossesB ((blockSwapUp k α R h c a i).wa (l + q)) []
      (r + q) =
      (upperStringOps α R a i l r).U q := funext fun x => by
    simp [SwapData.crossesB, SwapData.wa, SwapData.wb, blockSwapUp, upperStringOps]
  have hX : (blockSwapUp k α R h c a i).dotsA [] ((blockSwapUp k α R h c a i).wb (r + q)) (l + q) =
      (upperStringOps α R a i l r).X q := funext fun x => by
    simp [SwapData.dotsA, SwapData.wa, SwapData.wb, blockSwapUp, upperStringOps]
  have hY : (blockSwapUp k α R h c a i).dotsB ((blockSwapUp k α R h c a i).wa (l + q)) [] (r + q) =
      (upperStringOps α R a i l r).Y q := funext fun x => by
    simp [SwapData.dotsB, SwapData.wa, SwapData.wb, blockSwapUp, upperStringOps]
  rw [SwapData.idem, SwapData.long, SwapData.stair, StringData.idem, StringData.long,
    StringData.stair, hA, hB, hX, hY]
  rfl

/-- The idempotent of `F_i^(l + q) E_i^(r + q)` as an operator of the crossing data. -/
theorem swapDown_idem_eq (l r q : ℕ) :
    (blockSwapDown k α R h c a i).idem (l + q) (r + q) = (stringOps α R a i l r).idem l r q := by
  have hA : (blockSwapDown k α R h c a i).crossesA [] ((blockSwapDown k α R h c a i).wb (r + q))
      (l + q) =
      (stringOps α R a i l r).T q := funext fun x => by
    simp [SwapData.crossesA, SwapData.wa, SwapData.wb, blockSwapDown, stringOps]
  have hB : (blockSwapDown k α R h c a i).crossesB ((blockSwapDown k α R h c a i).wa (l + q)) []
      (r + q) =
      (stringOps α R a i l r).U q := funext fun x => by
    simp [SwapData.crossesB, SwapData.wa, SwapData.wb, blockSwapDown, stringOps]
  have hX : (blockSwapDown k α R h c a i).dotsA [] ((blockSwapDown k α R h c a i).wb (r + q))
      (l + q) =
      (stringOps α R a i l r).X q := funext fun x => by
    simp [SwapData.dotsA, SwapData.wa, SwapData.wb, blockSwapDown, stringOps]
  have hY : (blockSwapDown k α R h c a i).dotsB ((blockSwapDown k α R h c a i).wa (l + q)) []
      (r + q) =
      (stringOps α R a i l r).Y q := funext fun x => by
    simp [SwapData.dotsB, SwapData.wa, SwapData.wb, blockSwapDown, stringOps]
  rw [SwapData.idem, SwapData.long, SwapData.stair, StringData.idem, StringData.long,
    StringData.stair, hA, hB, hX, hY]
  rfl

/-- The operator of the idempotent diagram of `E_i^(q) F_i^(s)`. -/
theorem P_mul_diagOp_seqIdem_swapUp (hQ0 : Q i i = 0) (q s : ℕ) :
    P a [] ((blockSwapUp k α R h c a i).wa q ++ (blockSwapUp k α R h c a i).wb s) *
        diagOp α R a (seqIdem k α a (twoBlock 1 i q s) []) =
      (blockSwapUp k α R h c a i).idem q s := by
  have e := P_mul_diagOp_seqIdem_upper (R := R) (α := α) a i q s 0 hQ0
  have e' := swapUp_idem_eq (R := R) (h := h) (c := c) (α := α) i a q s 0
  simp only [add_zero] at e e'
  rw [e', ← e]
  simp [blockSwapUp, upperStringOps]

/-- The operator of the idempotent diagram of `F_i^(s) E_i^(q)`. -/
theorem P_mul_diagOp_seqIdem_swapDown (hQ0 : Q i i = 0) (s q : ℕ) :
    P a [] ((blockSwapDown k α R h c a i).wa s ++ (blockSwapDown k α R h c a i).wb q) *
        diagOp α R a (seqIdem k α a (twoBlock (-1) i s q) []) =
      (blockSwapDown k α R h c a i).idem s q := by
  have e := P_mul_diagOp_seqIdem (R := R) (α := α) a i s q 0 hQ0
  have e' := swapDown_idem_eq (R := R) (h := h) (c := c) (α := α) i a s q 0
  simp only [add_zero] at e e'
  rw [e', ← e]
  simp [blockSwapDown, stringOps]

variable [HasLeftRel α h Q c R]

/-- The operator of the diagram of the crossing. -/
theorem P_mul_diagOp_swapDiag (hQ0 : Q i i = 0) (q s : ℕ) :
    P a [] ((blockSwapUp k α R h c a i).wa q ++ (blockSwapUp k α R h c a i).wb s) *
        diagOp α R a (swapDiag k α i q s a) =
      (blockSwapUp k α R h c a i).rect [] q s [] := by
  have e := (isSwapData_blockSwapUp (α := α) (R := R) (h := h)
      (c := c) a i hQ0).rect_nil_eq_P_mul_rep
    (σc := fun μ => KacMoody.sigma k α μ i i) (fun ur v => by
      rw [rep_whisk_sigma k α a _ ur.reverse v _ _ rfl, List.reverse_reverse]; rfl) q s
  exact e.symm

/-- The operator of the diagram of the crossing back. -/
theorem P_mul_diagOp_swapDiagBack (hQ0 : Q i i = 0) (q s : ℕ) :
    P a [] ((blockSwapDown k α R h c a i).wa s ++ (blockSwapDown k α R h c a i).wb q) *
        diagOp α R a (swapDiagBack k α i q s a) =
      (blockSwapDown k α R h c a i).rect [] s q [] := by
  have e := (isSwapData_blockSwapDown (α := α) (R := R) (h := h)
      (c := c) a i hQ0).rect_nil_eq_P_mul_rep
    (σc := fun μ => KacMoody.sigma' k α μ i i) (fun ur v => by
      rw [rep_whisk_sigma' k α a _ ur.reverse v _ _ rfl, List.reverse_reverse]; rfl) s q
  exact e.symm

end Operators

/-- An idempotent, a map, an idempotent, a map back and the idempotent, evaluated on the words. -/
theorem eval_sandwich {A : Type*} [Ring A] {p p' e f e' g oe of oe' og : A} (he : p * oe = e)
    (hf : p * of = f) (he' : p' * oe' = e') (hg : p' * og = g) (hep : e * p = e)
    (hfp : f * p' = f) (he'p : e' * p' = e') (hgp : g * p = g) :
    p * (oe * (of * (oe' * (og * oe)))) = e * (f * e' * (g * e)) := by
  have e₁ : f * oe' = f * e' := by rw [← hfp, mul_assoc, he', hfp]
  have e₂ : e' * og = e' * g := by rw [← he'p, mul_assoc, hg, he'p]
  have e₃ : g * oe = g * e := by rw [← hgp, mul_assoc, he, hgp]
  calc p * (oe * (of * (oe' * (og * oe)))) = p * oe * of * oe' * og * oe := by
        simp only [mul_assoc]
    _ = e * p * of * oe' * og * oe := by rw [he, hep]
    _ = e * (f * oe') * og * oe := by rw [mul_assoc e p, hf, mul_assoc e f]
    _ = e * f * (e' * og) * oe := by rw [e₁]; simp only [mul_assoc]
    _ = e * f * e' * (g * oe) := by rw [e₂]; simp only [mul_assoc]
    _ = _ := by rw [e₃]; simp only [mul_assoc]

namespace IsSwapData

variable {a : X} {S : SwapData k α R a} {sA sB : k} (hS : IsSwapData S sA sB)

include hS

/-- The idempotent of the divided powers only sees its word. -/
theorem idem_mul_P (n s : ℕ) : S.idem n s * P a [] (S.wa n ++ S.wb s) = S.idem n s := by
  have c₁ : Commute (P a [] (S.wa n ++ S.wb s) : Module.End k (UFam k α R a))
      (nilStair (S.dotsA [] (S.wb s) n) n) := ((hS.leftBlock n s).isCut_nilStair le_rfl).comm
  have c₂ : Commute (P a [] (S.wa n ++ S.wb s) : Module.End k (UFam k α R a))
      (nilStair (S.dotsB (S.wa n) [] s) s) := ((hS.rightBlock n s).isCut_nilStair le_rfl).comm
  have c₃ : Commute (P a [] (S.wa n ++ S.wb s) : Module.End k (UFam k α R a))
      (nilLong (S.crossesA [] (S.wb s) n) n) := (hS.leftBlock n s).nilLong_comm le_rfl
  have c₄ : Commute (P a [] (S.wa n ++ S.wb s) : Module.End k (UFam k α R a))
      (nilLong (S.crossesB (S.wa n) [] s) s) := (hS.rightBlock n s).nilLong_comm le_rfl
  rw [SwapData.idem, SwapData.long, SwapData.stair]
  simp only [mul_assoc, ← c₂.eq, c₁.symm.left_comm, c₄.symm.left_comm, c₃.symm.left_comm]
  rw [← mul_assoc (P a _ _) (P a _ _), (hS.leftBlock n s).idem]

/-- A full crossing only sees the word where it ends. -/
theorem rect_mul_P (n s : ℕ) :
    S.rect [] n s [] * P a [] (S.wb s ++ S.wa n) = S.rect [] n s [] := by
  have e := span_mul_P (hS.span_rect n s) [] ([] : List (Letter I))
  simpa using e

end IsSwapData

section Cells

variable [HasCoreRel α Q R] [hleft : HasLeftRel α h Q c R] {a mu : X}

include hleft

/-- **The full sideways crossings compose to a sign** on `E_i^(q) F_i^(s) 1_λ`. -/
theorem swapCell_swapCellBack (hQ0 : Q i i = 0) (hα2 : h i (α i) = 2) {q s : ℕ}
    (hqs : h i a + q ≤ s) (hw : a + QuantumGroup.Udot.wtDiv α (twoBlock 1 i q s) = mu)
    (hw' : a + QuantumGroup.Udot.wtDiv α (twoBlock (-1) i s q) = mu) :
    divIdem _ a mu hw ≫ swapCell (R := R) (k := k) i hw hw' ≫ divIdem _ a mu hw' ≫
        swapCellBack (R := R) (k := k) i hw' hw ≫ divIdem _ a mu hw =
      ((-1 : k) ^ (q * s)) • divIdem _ a mu hw := by
  have hU := isSwapData_blockSwapUp (α := α) (R := R) (h := h) (c := c) a i hQ0
  have hD := isSwapData_blockSwapDown (α := α) (R := R) (h := h) (c := c) a i hQ0
  have key : P a [] (plainWord (twoBlock 1 i q s)) *
      (diagOp α R a (seqIdem k α a (twoBlock 1 i q s) []) * (diagOp α R a (swapDiag k α i q s a) *
        (diagOp α R a (seqIdem k α a (twoBlock (-1) i s q) []) *
          (diagOp α R a (swapDiagBack k α i q s a) *
            diagOp α R a (seqIdem k α a (twoBlock 1 i q s) []))))) =
      P a [] (plainWord (twoBlock 1 i q s)) *
        ((-1 : k) ^ (q * s) • diagOp α R a (seqIdem k α a (twoBlock 1 i q s) [])) := by
    rw [plainWord_twoBlock, mul_smul_comm]
    change P a [] ((blockSwapUp k α R h c a i).wa q ++ (blockSwapUp k α R h c a i).wb s) * _ =
      _ • (P a [] ((blockSwapUp k α R h c a i).wa q ++ (blockSwapUp k α R h c a i).wb s) * _)
    rw [eval_sandwich (P_mul_diagOp_seqIdem_swapUp i a hQ0 q s)
        (P_mul_diagOp_swapDiag i a hQ0 q s) (P_mul_diagOp_seqIdem_swapDown i a hQ0 s q)
        (P_mul_diagOp_swapDiagBack i a hQ0 q s) (hU.idem_mul_P q s) (hU.rect_mul_P q s)
        (hD.idem_mul_P s q) (hD.rect_mul_P s q),
      swapUp_rect_idem_mul_rect_idem a i hQ0 hα2 hqs, P_mul_diagOp_seqIdem_swapUp i a hQ0 q s,
      mul_smul_comm, hU.idem_mul_idem, ← Int.cast_smul_eq_zsmul k]
    norm_num
  unfold KacMoody.divIdem swapCell swapCellBack
  simp only [cell_comp_cell, ← cell_smul]
  refine cell_eq_cell_iff.2 (mem_ideal_of_P_mul_diagOp a
    (x := plainWord (twoBlock 1 i q s)) (y := plainWord (twoBlock 1 i q s))
    (sub_mem (mul_mem_cells (seqIdem_mem_cells_twoBlock a 1 q s)
      (mul_mem_cells (swapDiag_mem_cells i q s a)
        (mul_mem_cells (seqIdem_mem_cells_twoBlock a (-1) s q)
          (mul_mem_cells (swapDiagBack_mem_cells i q s a)
            (seqIdem_mem_cells_twoBlock a 1 q s)))))
      (Submodule.smul_mem _ _ (seqIdem_mem_cells_twoBlock a 1 q s))) ?_)
  simp only [diagOp] at key ⊢
  simp only [map_sub, map_mul, map_smul, mul_sub, key, sub_self]

/-- **The full sideways crossings compose to a sign** on `F_i^(s) E_i^(q) 1_λ`. -/
theorem swapCellBack_swapCell (hQ0 : Q i i = 0) (hα2 : h i (α i) = 2) {q s : ℕ}
    (hqs : (s : ℤ) ≤ h i a + q) (hw : a + QuantumGroup.Udot.wtDiv α (twoBlock 1 i q s) = mu)
    (hw' : a + QuantumGroup.Udot.wtDiv α (twoBlock (-1) i s q) = mu) :
    divIdem _ a mu hw' ≫ swapCellBack (R := R) (k := k) i hw' hw ≫ divIdem _ a mu hw ≫
        swapCell (R := R) (k := k) i hw hw' ≫ divIdem _ a mu hw' =
      ((-1 : k) ^ (q * s)) • divIdem _ a mu hw' := by
  have hU := isSwapData_blockSwapUp (α := α) (R := R) (h := h) (c := c) a i hQ0
  have hD := isSwapData_blockSwapDown (α := α) (R := R) (h := h) (c := c) a i hQ0
  have key : P a [] (plainWord (twoBlock (-1) i s q)) *
      (diagOp α R a (seqIdem k α a (twoBlock (-1) i s q) []) *
        (diagOp α R a (swapDiagBack k α i q s a) *
          (diagOp α R a (seqIdem k α a (twoBlock 1 i q s) []) *
            (diagOp α R a (swapDiag k α i q s a) *
              diagOp α R a (seqIdem k α a (twoBlock (-1) i s q) []))))) =
      P a [] (plainWord (twoBlock (-1) i s q)) *
        ((-1 : k) ^ (q * s) • diagOp α R a (seqIdem k α a (twoBlock (-1) i s q) [])) := by
    rw [plainWord_twoBlock, neg_neg, mul_smul_comm]
    change P a [] ((blockSwapDown k α R h c a i).wa s ++ (blockSwapDown k α R h c a i).wb q) * _ =
      _ • (P a [] ((blockSwapDown k α R h c a i).wa s ++ (blockSwapDown k α R h c a i).wb q) * _)
    rw [eval_sandwich (P_mul_diagOp_seqIdem_swapDown i a hQ0 s q)
        (P_mul_diagOp_swapDiagBack i a hQ0 q s) (P_mul_diagOp_seqIdem_swapUp i a hQ0 q s)
        (P_mul_diagOp_swapDiag i a hQ0 q s) (hD.idem_mul_P s q) (hD.rect_mul_P s q)
        (hU.idem_mul_P q s) (hU.rect_mul_P q s),
      swapDown_rect_idem_mul_rect_idem a i hQ0 hα2 hqs,
      P_mul_diagOp_seqIdem_swapDown i a hQ0 s q, mul_smul_comm, hD.idem_mul_idem,
      ← Int.cast_smul_eq_zsmul k, mul_comm q s]
    norm_num
  unfold KacMoody.divIdem swapCell swapCellBack
  simp only [cell_comp_cell, ← cell_smul]
  refine cell_eq_cell_iff.2 (mem_ideal_of_P_mul_diagOp a
    (x := plainWord (twoBlock (-1) i s q)) (y := plainWord (twoBlock (-1) i s q))
    (sub_mem (mul_mem_cells (seqIdem_mem_cells_twoBlock a (-1) s q)
      (mul_mem_cells (swapDiagBack_mem_cells i q s a)
        (mul_mem_cells (seqIdem_mem_cells_twoBlock a 1 q s)
          (mul_mem_cells (swapDiag_mem_cells i q s a)
            (seqIdem_mem_cells_twoBlock a (-1) s q)))))
      (Submodule.smul_mem _ _ (seqIdem_mem_cells_twoBlock a (-1) s q))) ?_)
  simp only [diagOp] at key ⊢
  simp only [map_sub, map_mul, map_smul, mul_sub, key, sub_self]

/-- **The two forms and the differentials**: the cup of `E_i^(q) F_i^(s)` followed by the
crossing is `(-1) ^ (q + s + 1) c(λ, i)` times the crossing followed by the cup of
`F_i^(s) E_i^(q)`. -/
theorem cupCell_swapCell (hQ0 : Q i i = 0) (hα2 : h i (α i) = 2)
    (hc : ∀ μ, c (μ + α i) i = c μ i) {q s : ℕ} (hqs : h i a + q = s)
    (hw : a + QuantumGroup.Udot.wtDiv α (twoBlock 1 i q s) = mu)
    (hw' : a + QuantumGroup.Udot.wtDiv α (twoBlock (-1) i s q) = mu)
    (hw₁ : a + QuantumGroup.Udot.wtDiv α (twoBlock 1 i (q + 1) (s + 1)) = mu)
    (hw₁' : a + QuantumGroup.Udot.wtDiv α (twoBlock (-1) i (s + 1) (q + 1)) = mu) :
    divIdem _ a mu hw ≫ cupCell (R := R) (k := k) (a := q) (b := s) hw hw₁ ≫
        divIdem _ a mu hw₁ ≫ swapCell (R := R) (k := k) i hw₁ hw₁' ≫ divIdem _ a mu hw₁' =
      ((-1 : k) ^ (q + s + 1) * (c a i : k)) • (divIdem _ a mu hw ≫
        swapCell (R := R) (k := k) i hw hw' ≫ divIdem _ a mu hw' ≫
          cupCell (R := R) (k := k) (a := s) (b := q) hw' hw₁' ≫ divIdem _ a mu hw₁') := by
  have hU := isSwapData_blockSwapUp (α := α) (R := R) (h := h) (c := c) a i hQ0
  have hD := isSwapData_blockSwapDown (α := α) (R := R) (h := h) (c := c) a i hQ0
  have cupU := diagOp_cupDiagram_upper (R := R) (α := α) (k := k) a i q s 0
  have cupD := diagOp_cupDiagram (R := R) (α := α) (k := k) a i s q 0
  simp only [add_zero] at cupU cupD
  have habs : (blockSwapDown k α R h c a i).idem s q *
      (Zunit a (List.replicate s (-1, i)) i (List.replicate q (1, i)) *
        (blockSwapDown k α R h c a i).idem (s + 1) (q + 1)) =
      Zunit a (List.replicate s (-1, i)) i (List.replicate q (1, i)) *
        (blockSwapDown k α R h c a i).idem (s + 1) (q + 1) := by
    have e := idem_mul_cup_mul_idem (isStringData_stringOps R (α := α) a i s q hQ0) 0
    rw [← swapDown_idem_eq (R := R) (h := h) (c := c) (α := α) i a s q 0,
      ← swapDown_idem_eq (R := R) (h := h) (c := c) (α := α) i a s q (0 + 1)] at e
    exact e
  have key : P a [] (plainWord (twoBlock 1 i q s)) *
      (diagOp α R a (seqIdem k α a (twoBlock 1 i q s) []) *
        (diagOp α R a (cupDiagram k α a 1 i q s) *
          (diagOp α R a (seqIdem k α a (twoBlock 1 i (q + 1) (s + 1)) []) *
            (diagOp α R a (swapDiag k α i (q + 1) (s + 1) a) *
              diagOp α R a (seqIdem k α a (twoBlock (-1) i (s + 1) (q + 1)) []))))) =
      P a [] (plainWord (twoBlock 1 i q s)) *
        (((-1 : k) ^ (q + s + 1) * (c a i : k)) •
          (diagOp α R a (seqIdem k α a (twoBlock 1 i q s) []) *
            (diagOp α R a (swapDiag k α i q s a) *
              (diagOp α R a (seqIdem k α a (twoBlock (-1) i s q) []) *
                (diagOp α R a (cupDiagram k α a (-1) i s q) *
                  diagOp α R a (seqIdem k α a (twoBlock (-1) i (s + 1) (q + 1)) [])))))) := by
    rw [plainWord_twoBlock, mul_smul_comm, cupU, cupD]
    change P a [] ((blockSwapUp k α R h c a i).wa q ++ (blockSwapUp k α R h c a i).wb s) * _ =
      _ • (P a [] ((blockSwapUp k α R h c a i).wa q ++ (blockSwapUp k α R h c a i).wb s) * _)
    set u := Zlunit (k := k) (α := α) (R := R) a (List.replicate q (1, i)) i
      (List.replicate s (-1, i)) with hu
    set u' := Zunit (k := k) (α := α) (R := R) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) a (List.replicate s (-1, i)) i (List.replicate q (1, i)) with hu'
    set e := (blockSwapUp k α R h c a i).idem q s with he
    set f := (blockSwapUp k α R h c a i).rect [] q s []
    set e₁ := (blockSwapUp k α R h c a i).idem (q + 1) (s + 1)
    set f₁ := (blockSwapUp k α R h c a i).rect [] (q + 1) (s + 1) []
    set e' := (blockSwapDown k α R h c a i).idem s q
    set e₁' := (blockSwapDown k α R h c a i).idem (s + 1) (q + 1)
    have h₁ : u * diagOp α R a (seqIdem k α a (twoBlock 1 i (q + 1) (s + 1)) []) = u * e₁ := by
      have hp := span_mul_P (isCellOp_lunit (α := α) (R := R) a i).isSpanOp
        (List.replicate q (1, i)) (List.replicate s (-1, i))
      rw [show (P a (List.replicate q (1, i)) ([(1, i), (-1, i)] ++ List.replicate s (-1, i)) :
          Module.End k (UFam k α R a)) =
          P a [] ((blockSwapUp k α R h c a i).wa (q + 1) ++ (blockSwapUp k α R h c a i).wb
              (s + 1)) by
        simp [P, blockSwapUp, List.replicate_succ, replicate_cons]] at hp
      rw [hu, ← hp, mul_assoc, P_mul_diagOp_seqIdem_swapUp i a hQ0, hp]
    have h₁' : u' * diagOp α R a (seqIdem k α a (twoBlock (-1) i (s + 1) (q + 1)) []) =
        u' * e₁' := by
      have hp := span_mul_P (isCellOp_unit (α := α) (R := R) (regEx := leftReg) (domEx := leftDom)
        (codEx := leftCod) a i).isSpanOp (List.replicate s (-1, i)) (List.replicate q (1, i))
      rw [show (P a (List.replicate s (-1, i)) ([(-1, i), (1, i)] ++ List.replicate q (1, i)) :
          Module.End k (UFam k α R a)) =
          P a [] ((blockSwapDown k α R h c a i).wa (s + 1) ++ (blockSwapDown k α R h c a i).wb
              (q + 1)) by
        simp [P, blockSwapDown, List.replicate_succ, replicate_cons]] at hp
      rw [hu', ← hp, mul_assoc, P_mul_diagOp_seqIdem_swapDown i a hQ0, hp]
    have h₂ : e₁ * diagOp α R a (swapDiag k α i (q + 1) (s + 1) a) = e₁ * f₁ :=
      (congrArg (· * _) (hU.idem_mul_P _ _).symm).trans
        ((mul_assoc _ _ _).trans (congrArg _ (P_mul_diagOp_swapDiag i a hQ0 _ _)))
    have h₃ : f₁ * diagOp α R a (seqIdem k α a (twoBlock (-1) i (s + 1) (q + 1)) []) =
        f₁ * e₁' :=
      (congrArg (· * _) (hU.rect_mul_P _ _).symm).trans
        ((mul_assoc _ _ _).trans (congrArg _ (P_mul_diagOp_seqIdem_swapDown i a hQ0 _ _)))
    have h₄ : e * diagOp α R a (swapDiag k α i q s a) = e * f :=
      (congrArg (· * _) (hU.idem_mul_P _ _).symm).trans
        ((mul_assoc _ _ _).trans (congrArg _ (P_mul_diagOp_swapDiag i a hQ0 _ _)))
    have h₅ : f * diagOp α R a (seqIdem k α a (twoBlock (-1) i s q) []) = f * e' :=
      (congrArg (· * _) (hU.rect_mul_P _ _).symm).trans
        ((mul_assoc _ _ _).trans (congrArg _ (P_mul_diagOp_seqIdem_swapDown i a hQ0 _ _)))
    have hin := hU.idem_mul_rect_mul_idem (T := blockSwapDown k α R h c a i)
      (isMirror_swapUp_swapDown a i) (q + 1) (s + 1)
    have hmain := swapUp_cup_mul_rect_mul_idem (R := R) (h := h) (c := c) a i hQ0 hα2 hc hqs
    rw [← hu, ← hu'] at hmain
    rw [show (upperStringOps α R a i q s).cup 0 = u from rfl,
      show (stringOps α R a i s q).cup 0 = u' from rfl]
    simp only [← mul_assoc (P a [] _), P_mul_diagOp_seqIdem_swapUp i a hQ0 q s, ← he]
    calc _ = e * (u * (e₁ * (f₁ * e₁'))) := by
          rw [← h₃, ← mul_assoc e₁ f₁, ← h₂]
          simp only [← mul_assoc]
          rw [mul_assoc e u e₁, ← h₁]
          simp only [mul_assoc]
      _ = _ := by
          rw [hin, hmain, mul_smul_comm]
          congr 1
          rw [← habs, ← h₁']
          simp only [← mul_assoc]
          rw [h₄, mul_assoc e f (diagOp α R a (seqIdem k α a (twoBlock (-1) i s q) [])), h₅,
            ← mul_assoc e f e']
  unfold KacMoody.divIdem swapCell cupCell
  simp only [cell_comp_cell, ← cell_smul]
  refine cell_eq_cell_iff.2 (mem_ideal_of_P_mul_diagOp a
    (x := plainWord (twoBlock 1 i q s)) (y := plainWord (twoBlock (-1) i (s + 1) (q + 1)))
    (sub_mem (mul_mem_cells (seqIdem_mem_cells_twoBlock a 1 q s)
      (mul_mem_cells (cupDiagram_mem_cells_twoBlock a 1 q s)
        (mul_mem_cells (seqIdem_mem_cells_twoBlock a 1 (q + 1) (s + 1))
          (mul_mem_cells (swapDiag_mem_cells i (q + 1) (s + 1) a)
            (seqIdem_mem_cells_twoBlock a (-1) (s + 1) (q + 1))))))
      (Submodule.smul_mem _ _ (mul_mem_cells (seqIdem_mem_cells_twoBlock a 1 q s)
        (mul_mem_cells (swapDiag_mem_cells i q s a)
          (mul_mem_cells (seqIdem_mem_cells_twoBlock a (-1) s q)
            (mul_mem_cells (cupDiagram_mem_cells_twoBlock a (-1) s q)
              (seqIdem_mem_cells_twoBlock a (-1) (s + 1) (q + 1)))))))) ?_)
  simp only [diagOp] at key ⊢
  simp only [map_sub, map_mul, map_smul, mul_sub, key, sub_self]

end Cells

end FoamCat
