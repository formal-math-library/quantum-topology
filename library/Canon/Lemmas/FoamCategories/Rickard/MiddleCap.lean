/-
The cup and the cap between two blocks without the idempotents of the blocks.
-/
import Canon.Lemmas.FoamCategories.Invariance.ReflectBlocks
import Canon.Lemmas.FoamCategories.Rickard.Differentials

/-!
# The cup and the cap between two blocks

The cups and caps of Rickard complexes without the idempotents of the blocks, between words of thin
strands from `λ` to any weight that the words reach.

* `FoamCat.midCup`, `FoamCat.midCap`: the cup and the cap on the two strands in the middle.
* `FoamCat.blocksCup_eq`, `FoamCat.blocksCap_eq`: the cups and caps of Rickard complexes from them.
* `FoamCat.cupHomTo`, `FoamCat.capHomTo`: the morphisms of the completed categories.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)] {lam mu : X} {ε : ℤˣ} {i : I} {a b : ℕ}

/-- The cup on two new strands between the two blocks is a diagram between the words of the
blocks. -/
theorem midCup_mem_cells (s : k) (lam : X) (ε : ℤˣ) (i : I) (a b : ℕ) :
    s • cupDiagram k α lam ε i a b ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam (plainWord (twoBlock ε i a b))
      (plainWord (twoBlock ε i (a + 1) (b + 1))) := by
  rw [plainWord_twoBlock, plainWord_twoBlock]
  exact Submodule.smul_mem _ _ (cupDiagram_mem_cells lam ε i a b)

/-- The cap on the two strands in the middle is a diagram between the words of the blocks. -/
theorem midCap_mem_cells (s : k) (lam : X) (ε : ℤˣ) (i : I) (a b : ℕ) :
    s • gen k α lam (List.replicate a (ε, i)) (capGen ε i) (List.replicate b (-ε, i)) ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        (plainWord (twoBlock ε i (a + 1) (b + 1))) (plainWord (twoBlock ε i a b)) := by
  have h := gen_capGen_mem_cells (k := k) (α := α) lam ε i (List.replicate a (ε, i))
    (List.replicate b (-ε, i))
  rw [replicate_pair, List.append_nil] at h
  rw [plainWord_twoBlock, plainWord_twoBlock]
  exact Submodule.smul_mem _ _ h

/-- The cup on two new strands between the two blocks. -/
def midCup (hw : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i a b) = mu)
    (hw' : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i (a + 1) (b + 1)) = mu) :
    U.word k α h Q c (twoBlock ε i a b) lam mu hw ⟶
      U.word k α h Q c (twoBlock ε i (a + 1) (b + 1)) lam mu hw' :=
  cell _ _ _ (midCup_mem_cells
    (cupScale c ε i (wordAct (act α) (List.replicate b (-ε, i)) lam) : k) lam ε i a b)

/-- The cap on the two strands in the middle, one of each block. -/
def midCap (hw' : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i (a + 1) (b + 1)) = mu)
    (hw : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i a b) = mu) :
    U.word k α h Q c (twoBlock ε i (a + 1) (b + 1)) lam mu hw' ⟶
      U.word k α h Q c (twoBlock ε i a b) lam mu hw :=
  cell _ _ _ (midCap_mem_cells
    (capScale c ε i (wordAct (act α) (List.replicate b (-ε, i)) lam) : k) lam ε i a b)

section Reflected

variable (hab : (ε : ℤ) * h i lam = (b : ℤ) - a)

/-- The cup of a Rickard complex is the cup in the middle between the idempotents. -/
theorem blocksCup_eq : blocksCup k α h Q c ε i lam a b hab =
    U.divIdem k α h Q c _ lam _ (add_wtDiv_twoBlock α h hab) ≫
      midCup (add_wtDiv_twoBlock α h hab) (add_wtDiv_twoBlock α h (succ_sub_succ h hab)) ≫
        U.divIdem k α h Q c _ lam _ (add_wtDiv_twoBlock α h (succ_sub_succ h hab)) := rfl

/-- The cap of a Rickard complex is the crossings of the longer blocks, the cap in the middle and
the staircases of the shorter blocks, between the idempotents. -/
theorem blocksCap_eq : blocksCap k α h Q c ε i lam a b hab =
    U.divIdem k α h Q c _ lam _ (add_wtDiv_twoBlock α h (succ_sub_succ h hab)) ≫
      (wordLong _ (add_wtDiv_twoBlock α h (succ_sub_succ h hab)) ≫
        midCap (add_wtDiv_twoBlock α h (succ_sub_succ h hab)) (add_wtDiv_twoBlock α h hab) ≫
          wordStair _ (add_wtDiv_twoBlock α h hab)) ≫
        U.divIdem k α h Q c _ lam _ (add_wtDiv_twoBlock α h hab) := by
  refine congrArg (_ ≫ ·) (congrArg (· ≫ _) ?_)
  rw [← Category.assoc]
  refine (cell_congr (n := seqOf (KacMoody.signedLong k α) lam
      (twoBlock ε i (a + 1) (b + 1)) [] *
        ((capScale c ε i (wordAct (act α) (List.replicate b (-ε, i)) lam) : k) •
          gen k α lam (List.replicate a (ε, i)) (capGen ε i) (List.replicate b (-ε, i))) *
        seqOf (stairDots k α) lam (twoBlock ε i a b) []) ?_).trans rfl
  simp [capDiagram, seqOf, twoBlock, plainWord, mul_assoc, ← signedLong_eq]

end Reflected

section Completed

variable {C : QuantumGroup.CartanDatum I} (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (hP : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i a b) = mu)
  (hP' : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i (a + 1) (b + 1)) = mu)
  (hab : (ε : ℤ) * h i lam = (b : ℤ) - a)

include hα hQ0 hQ hab

/-- The degree of the cup between two blocks from `λ` to `μ`. -/
theorem sandwich_midCup_mem_deg :
    (U.divIdem k α h Q c _ lam mu hP ≫ midCup hP hP' ≫ U.divIdem k α h Q c _ lam mu hP') ∈
      (U.grading k α h Q c C hα hQ0 hQ).deg _ _ ((C.d i : ℤ) * (1 + a + b)) := by
  obtain rfl : lam - h i lam • α i = mu := (add_wtDiv_twoBlock α h hab).symm.trans hP
  exact blocksCup_mem_deg k α h Q c C hα hQ0 hQ hab

/-- The degree of the cap between two blocks from `λ` to `μ`. -/
theorem sandwich_midCap_mem_deg :
    (U.divIdem k α h Q c _ lam mu hP' ≫ (wordLong _ hP' ≫ midCap hP' hP ≫ wordStair _ hP) ≫
      U.divIdem k α h Q c _ lam mu hP) ∈
      (U.grading k α h Q c C hα hQ0 hQ).deg _ _ ((C.d i : ℤ) * (1 - a - b)) := by
  obtain rfl : lam - h i lam • α i = mu := (add_wtDiv_twoBlock α h hab).symm.trans hP
  have hd := blocksCap_mem_deg k α h Q c C hα hQ0 hQ hab
  rwa [blocksCap_eq] at hd

omit hab

/-- The morphism given by the cup between two blocks from `λ` to `μ`. -/
def cupHomTo (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) (t t' : ℤ) (ht : t - t' = (C.d i : ℤ)) :
    U.divPowObj k α h Q c C hα hQ0 hQ (twoBlock ε i a b) lam mu hP t ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ (twoBlock ε i (a + 1) (b + 1)) lam mu hP' t' :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  idemMap (he := U.divIdem_comp_self k α h Q c hQ0 _ _ _ _)
    (hd := U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ _ _ _)
    (he' := U.divIdem_comp_self k α h Q c hQ0 _ _ _ _)
    (hd' := U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ _ _ _)
    (U.divIdem k α h Q c _ lam mu hP ≫ midCup hP hP' ≫ U.divIdem k α h Q c _ lam mu hP')
    (Grading.mem_of_eq (by
      rw [divShift_twoBlock, divShift_twoBlock, Nat.choose_succ_succ' a, Nat.choose_succ_succ' b,
        Nat.choose_one_right, Nat.choose_one_right]
      push_cast
      linear_combination -ht) (sandwich_midCup_mem_deg hα hQ0 hQ hP hP' hab))
    (idem_sandwich_idem _ (U.divIdem_comp_self k α h Q c hQ0 _ _ _ _)
      (U.divIdem_comp_self k α h Q c hQ0 _ _ _ _))

/-- The morphism given by the cap between two blocks from `λ` to `μ`. -/
def capHomTo (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) (t t' : ℤ) (ht : t - t' = (C.d i : ℤ)) :
    U.divPowObj k α h Q c C hα hQ0 hQ (twoBlock ε i (a + 1) (b + 1)) lam mu hP' t ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ (twoBlock ε i a b) lam mu hP t' :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  idemMap (he := U.divIdem_comp_self k α h Q c hQ0 _ _ _ _)
    (hd := U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ _ _ _)
    (he' := U.divIdem_comp_self k α h Q c hQ0 _ _ _ _)
    (hd' := U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ _ _ _)
    (U.divIdem k α h Q c _ lam mu hP' ≫ (wordLong _ hP' ≫ midCap hP' hP ≫ wordStair _ hP) ≫
      U.divIdem k α h Q c _ lam mu hP)
    (Grading.mem_of_eq (by
      rw [divShift_twoBlock, divShift_twoBlock, Nat.choose_succ_succ' a, Nat.choose_succ_succ' b,
        Nat.choose_one_right, Nat.choose_one_right]
      push_cast
      linear_combination -ht) (sandwich_midCap_mem_deg hα hQ0 hQ hP hP' hab))
    (idem_sandwich_idem _ (U.divIdem_comp_self k α h Q c hQ0 _ _ _ _)
      (U.divIdem_comp_self k α h Q c hQ0 _ _ _ _))

/-- The cup of a Rickard complex in the completed category has the reflected weight for its
target. -/
theorem cupHom_eq (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) (t t' : ℤ) (ht : t - t' = (C.d i : ℤ)) :
    cupHom k α h Q c C hα hQ0 hQ hab t t' ht = cupHomTo hα hQ0 hQ (add_wtDiv_twoBlock α h hab)
      (add_wtDiv_twoBlock α h (succ_sub_succ h hab)) hab t t' ht := rfl

/-- The cap of a Rickard complex in the completed category has the reflected weight for its
target. -/
theorem capHom_eq (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) (t t' : ℤ) (ht : t - t' = (C.d i : ℤ)) :
    capHom k α h Q c C hα hQ0 hQ hab t t' ht = capHomTo hα hQ0 hQ (add_wtDiv_twoBlock α h hab)
      (add_wtDiv_twoBlock α h (succ_sub_succ h hab)) hab t t' ht := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  unfold capHom capHomTo
  congr 1
  exact blocksCap_eq hab

end Completed

end FoamCat

end
