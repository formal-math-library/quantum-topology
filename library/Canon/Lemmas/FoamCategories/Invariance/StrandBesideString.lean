/-
A string of divided powers beside a strand.
-/
import Canon.Lemmas.FoamCategories.Invariance.SlideSquare
import Canon.Lemmas.FoamCategories.Invariance.UpperStringCells

/-!
# A string of divided powers beside a strand

Writing a strand `E_j` on the left of `E_i^(m) F_i^(m')` carries the identities of the cups and
caps between the blocks to identities of the whiskered ones: two cups compose to zero
(`FoamCat.strandCup_comp_strandCup`), and for `⟨h_i, λ⟩ = 1 - m + m'` the signed caps are maps
back of a contraction (`FoamCat.strandCup_strandCap_zero`,
`FoamCat.strandCup_strandCap_succ`).

## Main definitions

* `FoamCat.strandWord`, `FoamCat.strandCup`, `FoamCat.strandCap`.
-/

universe u v w

open CategoryTheory PresentedBicategory KacMoody KLRAlgebra

noncomputable section

namespace FoamCat

/-- The word `E_j E_i^(m) F_i^(m')`. -/
abbrev strandWord {I : Type u} (i j : I) (m m' : ℕ) : List (ℤˣ × I × ℕ) :=
  ((1 : ℤˣ), j, 1) :: twoBlock 1 i m m'

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}

/-- The weight added by the word `E_j E_i^(m) F_i^(m')`. -/
theorem wtDiv_strandWord (i j : I) (m m' : ℕ) :
    QuantumGroup.Udot.wtDiv α (strandWord i j m m') = α j + ((m : ℤ) - m') • α i := by
  simp [strandWord, twoBlock, QuantumGroup.Udot.wtDiv, sub_smul, ← sub_eq_add_neg]

/-- The plain word of `E_j E_i^(m) F_i^(m')`. -/
theorem plainWord_strandWord (i j : I) (m m' : ℕ) :
    plainWord (strandWord i j m m') = [(1, j)] ++ plainWord (twoBlock 1 i m m') :=
  rfl

/-- The idempotent of `E_j E_i^(m) F_i^(m')` is that of the blocks beside the strand. -/
theorem seqIdem_strandWord (lam : X) (i j : I) (m m' : ℕ) :
    (seqIdem k α lam (strandWord i j m m') [] : PreCell k (Letter I) (Gen I X (LeftGen I X))) =
      whisk k [(1, j)] [] (seqIdem k α lam (twoBlock 1 i m m') []) := by
  rw [whisk_seqIdem]
  simp [twoBlock, seqIdem, blockIdem_one]

variable (k α)

/-- The cup between the blocks beside the strand. -/
abbrev strandCup (lam : X) (i j : I) (m m' : ℕ) : PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  whisk k [(1, j)] [] (cupDiagram k α lam 1 i m m')

/-- The cap between the blocks beside the strand. -/
abbrev strandCap (lam : X) (i j : I) (m m' : ℕ) : PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  whisk k [(1, j)] [] (capDiagram k α lam 1 i m m')

variable {k α}

/-- The cup beside the strand leads from one word to the next. -/
theorem strandCup_mem_cells (lam : X) (i j : I) (m m' : ℕ) :
    strandCup k α lam i j m m' ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam (plainWord (strandWord i j m m'))
        (plainWord (strandWord i j (m + 1) (m' + 1))) := by
  rw [plainWord_strandWord, plainWord_strandWord]
  simpa using whisk_mem_cells (a := lam) [(1, j)] ([] : List (Letter I))
    (cupDiagram_mem_cells_twoBlock (k := k) (α := α) lam (j := i) 1 m m')

/-- The cap beside the strand leads back. -/
theorem strandCap_mem_cells (lam : X) (i j : I) (m m' : ℕ) :
    strandCap k α lam i j m m' ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam (plainWord (strandWord i j (m + 1) (m' + 1)))
        (plainWord (strandWord i j m m')) := by
  rw [plainWord_strandWord, plainWord_strandWord, plainWord_twoBlock, plainWord_twoBlock]
  simpa using whisk_mem_cells (a := lam) [(1, j)] ([] : List (Letter I))
    (capDiagram_mem_cells (k := k) (α := α) lam 1 i m m')

/-- The cup of a string is homogeneous. -/
theorem strandCup_mem_homogeneousPart {h : I → X →+ ℤ} (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X) (i j : I) {m m' : ℕ}
    (hn : h i lam = 1 - (m : ℤ) + m') :
    strandCup k α lam i j m m' ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h))
      ((C.d i : ℤ) * (m + m')) := by
  refine whisk_mem_homogeneousPart _ _ (mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _) ?_)
  have hw := coroot_wordAct_replicate (α := α) C hα (-1) i m' lam
  simp only [cupGen, if_true, Gen.lunit, Gen.extra, Gen.deg, leftDeg]
  rw [hw, hn]
  push_cast
  ring

/-- The cap of a string is homogeneous. -/
theorem strandCap_mem_homogeneousPart {h : I → X →+ ℤ} (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X) (i j : I) {m m' : ℕ}
    (hn : h i lam = 1 - (m : ℤ) + m') :
    strandCap k α lam i j m m' ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h))
      (-((C.d i : ℤ) * (m + m'))) := by
  refine whisk_mem_homogeneousPart _ _ ?_
  simpa using capDiagram_upperString_mem_homogeneousPart (k := k) (α := α) (a := lam) (i := i)
    (l := m) (r := m') (q := 0) C hα hn

section Cells

variable {lam mu' : X} {i j : I} {m m' : ℕ}

/-- The 2-morphism of the cup beside the strand. -/
abbrev strandCupCell (hv : lam + QuantumGroup.Udot.wtDiv α (strandWord i j m m') = mu')
    (hv₁ : lam + QuantumGroup.Udot.wtDiv α (strandWord i j (m + 1) (m' + 1)) = mu') :
    (divHom _ lam mu' hv : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
      (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ PresentedBicategory.mk mu') ⟶
      divHom _ lam mu' hv₁ :=
  cell _ _ (strandCup k α lam i j m m') (strandCup_mem_cells lam i j m m')

/-- The 2-morphism of the cap beside the strand. -/
abbrev strandCapCell (hv₁ : lam + QuantumGroup.Udot.wtDiv α (strandWord i j (m + 1) (m' + 1)) = mu')
    (hv : lam + QuantumGroup.Udot.wtDiv α (strandWord i j m m') = mu') :
    (divHom _ lam mu' hv₁ : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
      (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ PresentedBicategory.mk mu') ⟶
      divHom _ lam mu' hv :=
  cell _ _ (strandCap k α lam i j m m') (strandCap_mem_cells lam i j m m')

/-- Two blocks lead from a weight to the one with their weight added. -/
theorem add_wtDiv_twoBlock_add (a b : ℕ) (d : ℕ) :
    lam + QuantumGroup.Udot.wtDiv α (twoBlock 1 i (a + d) (b + d)) =
      lam + ((a : ℤ) - b) • α i := by
  simp [twoBlock, QuantumGroup.Udot.wtDiv, sub_smul, add_smul]
  abel

variable {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} [HasCoreRel α Q R] {c : X → I → kˣ}
  [hleft : HasLeftRel α h Q c R]

include hleft in
/-- Two cups beside the strand compose to zero. -/
theorem strandCup_comp_strandCup (hQ0 : Q i i = 0)
    (hv : lam + QuantumGroup.Udot.wtDiv α (strandWord i j m m') = mu')
    (hv₁ : lam + QuantumGroup.Udot.wtDiv α (strandWord i j (m + 1) (m' + 1)) = mu')
    (hv₂ : lam + QuantumGroup.Udot.wtDiv α (strandWord i j (m + 2) (m' + 2)) = mu') :
    (strandCupCell (R := R) (k := k) hv hv₁) ≫ divIdem _ lam mu' hv₁ ≫
      strandCupCell (m := m + 1) (m' := m' + 1) hv₁ hv₂ ≫ divIdem _ lam mu' hv₂ = 0 := by
  have e := cupCell_divIdem_cupCell (hcore := ‹_›) (hleft := hleft) (R := R) (k := k) (lam := lam)
    (a := m) (b := m') (ε := 1) hQ0 (add_wtDiv_twoBlock_add m m' 0) (add_wtDiv_twoBlock_add m m' 1)
    (add_wtDiv_twoBlock_add m m' 2)
  unfold KacMoody.divIdem cupCell at e
  unfold KacMoody.divIdem strandCupCell
  simp only [cell_comp_cell] at e ⊢
  refine cell_eq_zero_iff.2 ?_
  have h0 := cell_eq_zero_iff.1 e
  have h1 : _ ∈ ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
      (plainWord (twoBlock 1 i m m')) (plainWord (twoBlock 1 i (m + 2) (m' + 2))) := h0
  have h2 := whisk_mem_ideal (a := lam) [(1, j)] ([] : List (Letter I)) h1
  simp only [List.append_nil, map_mul] at h2
  simp only [seqIdem_strandWord]
  exact h2

/-- The first term of a string beside a strand: the cup, then the signed cap, is the
idempotent. -/
theorem strandCup_strandCap_zero (hQ0 : Q i i = 0) (hα2 : h i (α i) = 2)
    (hc : ∀ μ, c (μ + α i) i = c μ i) (hmm : m = 0 ∨ m' = 0)
    (hn : h i lam = 1 - (m : ℤ) + m')
    (hv : lam + QuantumGroup.Udot.wtDiv α (strandWord i j m m') = mu')
    (hv₁ : lam + QuantumGroup.Udot.wtDiv α (strandWord i j (m + 1) (m' + 1)) = mu') :
    divIdem _ lam mu' hv ≫
      (strandCupCell (R := R) (k := k) hv hv₁ ≫ divIdem _ lam mu' hv₁ ≫
        (((-1 : k) ^ m * (((c lam i)⁻¹ : kˣ) : k)) • strandCapCell hv₁ hv) ≫
          divIdem _ lam mu' hv) =
      divIdem _ lam mu' hv := by
  have e := cupCell_capCell_upperString_zero (R := R) (k := k) (c := c) (h := h) (Q := Q)
    lam i m m' (mu := _) hQ0 hα2 hc hmm hn (add_wtDiv_twoBlock_add m m' 0)
    (add_wtDiv_twoBlock_add m m' 1)
  unfold KacMoody.divIdem cupCell capCell at e
  unfold KacMoody.divIdem strandCupCell strandCapCell
  simp only [← cell_smul, cell_comp_cell] at e ⊢
  refine cell_eq_cell_iff.2 ?_
  have h0 := cell_eq_cell_iff.1 e
  have h1 : _ ∈ ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
      (plainWord (twoBlock 1 i m m')) (plainWord (twoBlock 1 i m m')) := h0
  have h2 := whisk_mem_ideal (a := lam) [(1, j)] ([] : List (Letter I)) h1
  simp only [List.append_nil, map_sub, map_mul, map_smul] at h2
  simp only [seqIdem_strandWord]
  exact h2

/-- Further on, the cup then the cap plus the cap then the cup is the idempotent. -/
theorem strandCup_strandCap_succ (hQ0 : Q i i = 0) (hα2 : h i (α i) = 2)
    (hc : ∀ μ, c (μ + α i) i = c μ i) (hn : h i lam = 1 - (m : ℤ) + m')
    (hv₀ : lam + QuantumGroup.Udot.wtDiv α (strandWord i j m m') = mu')
    (hv₁ : lam + QuantumGroup.Udot.wtDiv α (strandWord i j (m + 1) (m' + 1)) = mu')
    (hv₂ : lam + QuantumGroup.Udot.wtDiv α (strandWord i j (m + 1 + 1) (m' + 1 + 1)) = mu') :
    divIdem _ lam mu' hv₁ ≫
        (strandCupCell (R := R) (k := k) (m := m + 1) (m' := m' + 1) hv₁ hv₂ ≫
          divIdem _ lam mu' hv₂ ≫
            (((-1 : k) ^ (m + 1) * (((c lam i)⁻¹ : kˣ) : k)) •
              strandCapCell (m := m + 1) (m' := m' + 1) hv₂ hv₁) ≫ divIdem _ lam mu' hv₁) +
      divIdem _ lam mu' hv₁ ≫
        ((((-1 : k) ^ m * (((c lam i)⁻¹ : kˣ) : k)) • strandCapCell hv₁ hv₀) ≫
          divIdem _ lam mu' hv₀ ≫ strandCupCell hv₀ hv₁ ≫ divIdem _ lam mu' hv₁) =
      divIdem _ lam mu' hv₁ := by
  have e := cupCell_capCell_upperString_succ (R := R) (k := k) (c := c) (h := h) (Q := Q)
    lam i m m' 0 (mu := _) hQ0 hα2 hc hn (add_wtDiv_twoBlock_add m m' 0)
    (add_wtDiv_twoBlock_add m m' 1) (add_wtDiv_twoBlock_add m m' 2)
  unfold KacMoody.divIdem cupCell capCell at e
  unfold KacMoody.divIdem strandCupCell strandCapCell
  simp only [← cell_smul, cell_comp_cell, ← cell_add, Nat.add_zero] at e ⊢
  refine cell_eq_cell_iff.2 ?_
  have h0 := cell_eq_cell_iff.1 e
  have h1 : _ ∈ ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
      (plainWord (twoBlock 1 i (m + 1) (m' + 1))) (plainWord (twoBlock 1 i (m + 1) (m' + 1))) := h0
  have h2 := whisk_mem_ideal (a := lam) [(1, j)] ([] : List (Letter I)) h1
  simp only [List.append_nil, map_sub, map_add, map_mul, map_smul] at h2
  simp only [seqIdem_strandWord]
  exact h2

end Cells

end FoamCat

end
