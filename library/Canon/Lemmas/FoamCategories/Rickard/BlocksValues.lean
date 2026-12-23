/-
The cap and the cup between two blocks in the 2-category of Khovanov and Lauda.
-/
import Canon.FoamCategories.BlockCups
import Canon.Lemmas.FoamCategories.Rickard.CapsBesideWords
import Canon.Lemmas.FoamCategories.Rickard.SplitChains

/-!
# The cap and the cup between two blocks

* The idempotents around the middle of `FoamCat.blocksCap` can be left out
  (`FoamCat.blocksCap_eq_capCell`), or its crossings of all the strands replaced by those of the
  two strands that are split off (`FoamCat.blocksCap_eq_innerPass`).
* In `sl₂`, for any exponents, the cap and the cup between two blocks are not zero
  (`FoamCat.SlTwoModel.blocksCap_ne_zero`, `FoamCat.SlTwoModel.blocksCup_ne_zero`).
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

/-- A multiple between two morphisms is the multiple of the composite. -/
theorem smul_between {D : Type u} [Category.{v} D] [Preadditive D] {k : Type w} [CommRing k]
    [Linear k D] {A A' B' B : D} (r : k) (e : A ⟶ A') (x : A' ⟶ B') (e' : B' ⟶ B) :
    e ≫ (r • x) ≫ e' = r • (e ≫ x ≫ e') := by
  rw [Linear.smul_comp, Linear.comp_smul]

section Generic

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {Q : I → I → MvPolynomial (Fin 2) k} [hcore : HasCoreRel α Q R] {ε : ℤˣ} {i : I} {lam mu : X}
  {a b : ℕ} (hQ0 : Q i i = 0)
  (hw₁ : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i (a + 1) (b + 1)) = mu)
  (hw₀ : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i a b) = mu)

include hQ0

/-- The idempotents of the blocks fix the middle part of a differential with a cap. -/
theorem divIdem_capCell_divIdem :
    divIdem _ lam mu hw₁ ≫ capCell (R := R) (k := k) hw₁ hw₀ ≫ divIdem _ lam mu hw₀ =
      capCell hw₁ hw₀ := by
  rw [divIdem_eq_toEnd, divIdem_eq_toEnd]
  exact seqIdem_capDiagram_seqIdem (R := R) hQ0 (plainWord_twoBlock ..) (plainWord_twoBlock ..) _

/-- The middle part of a differential with a cap is, between the idempotents of the blocks, the
two strands carried across their blocks and closed by a cap. -/
theorem divIdem_innerPass_divIdem
    (hm : innerPassLeft k α lam ε i a (List.replicate (b + 1) (-ε, i)) *
        innerPassRight k α lam (-ε) i b (List.replicate (a + 1) (ε, i)) *
        gen k α lam (List.replicate a (ε, i)) (capGen ε i) (List.replicate b (-ε, i)) ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        (plainWord (twoBlock ε i (a + 1) (b + 1))) (plainWord (twoBlock ε i a b))) :
    divIdem _ lam mu hw₁ ≫
        (cell _ _ _ hm : (divHom _ lam mu hw₁ : (PresentedBicategory.mk lam :
          PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶
            PresentedBicategory.mk mu) ⟶ divHom _ lam mu hw₀) ≫ divIdem _ lam mu hw₀ =
      capCell hw₁ hw₀ := by
  set f : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg leftReg)
    (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ PresentedBicategory.mk mu := divHom _ lam mu hw₁
  set f' : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg leftReg)
    (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ PresentedBicategory.mk mu := divHom _ lam mu hw₀
  have hf : f.1 = List.replicate (a + 1) (ε, i) ++ List.replicate (b + 1) (-ε, i) :=
    plainWord_twoBlock ..
  have hf' : f'.1 = List.replicate a (ε, i) ++ List.replicate b (-ε, i) := plainWord_twoBlock ..
  have hg : gen k α lam (List.replicate a (ε, i)) (capGen ε i) (List.replicate b (-ε, i)) ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam f.1 f'.1 := by
    have h1 := gen_capGen_mem_cells (k := k) (α := α) lam ε i (List.replicate a (ε, i))
      (List.replicate b (-ε, i))
    rw [replicate_pair, List.append_nil] at h1
    rwa [hf, hf']
  obtain ⟨hcl, -⟩ := innerPassLeft_eq (R := R) f ε i a (List.replicate (b + 1) (-ε, i)) hf
  obtain ⟨hcr, -⟩ := innerPassRight_eq (R := R) f (-ε) i b (List.replicate (a + 1) (ε, i))
    (by rw [hf, List.append_nil])
  rw [divIdem_eq_toEnd, divIdem_eq_toEnd]
  refine Eq.trans ?_ (seqIdem_innerPass_capGen_seqIdem (R := R) (p := a) (q := b) hQ0 hf hf' hg _)
  simp only [toEnd_of_mem f (mul_mem_cells hcl hcr)]
  rw [← Category.assoc (cell f f _ (mul_mem_cells hcl hcr)), cell_comp_cell]

/-- If the middle part of a differential with a cap is zero, the cap between the words of the
blocks is a relation. -/
theorem capGen_mem_of_capCell_eq_zero (h0 : capCell (R := R) (k := k) hw₁ hw₀ = 0) :
    gen k α lam (List.replicate a (ε, i)) (capGen ε i) (List.replicate b (-ε, i)) ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
        (List.replicate a (ε, i) ++ [(ε, i), (-ε, i)] ++ List.replicate b (-ε, i))
        (List.replicate a (ε, i) ++ List.replicate b (-ε, i)) := by
  set f : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg leftReg)
    (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ PresentedBicategory.mk mu := divHom _ lam mu hw₁
  set f' : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg leftReg)
    (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ PresentedBicategory.mk mu := divHom _ lam mu hw₀
  have hf : f.1 = List.replicate (a + 1) (ε, i) ++ List.replicate (b + 1) (-ε, i) :=
    plainWord_twoBlock ..
  have hf' : f'.1 = List.replicate a (ε, i) ++ List.replicate b (-ε, i) := plainWord_twoBlock ..
  have hg : gen k α lam (List.replicate a (ε, i)) (capGen ε i) (List.replicate b (-ε, i)) ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam f.1 f'.1 := by
    have h1 := gen_capGen_mem_cells (k := k) (α := α) lam ε i (List.replicate a (ε, i))
      (List.replicate b (-ε, i))
    rw [replicate_pair, List.append_nil] at h1
    rwa [hf, hf']
  have h2 := cell_eq_zero_iff.1
    (cap_eq_zero_of_capDiagram_eq_zero (R := R) hf hf' hg hQ0 _ h0)
  rw [hf, hf', ← replicate_pair] at h2
  exact h2

/-- If the cup between two blocks vanishes against their idempotents, it is a relation. -/
theorem cupGen_mem_of_cupCell_eq_zero
    (h0 : divIdem _ lam mu hw₀ ≫ cupCell (R := R) (k := k) hw₀ hw₁ ≫ divIdem _ lam mu hw₁ = 0) :
    gen k α lam (List.replicate a (ε, i)) (cupGen ε i) (List.replicate b (-ε, i)) ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
        (List.replicate a (ε, i) ++ List.replicate b (-ε, i))
        (List.replicate a (ε, i) ++ [(ε, i), (-ε, i)] ++ List.replicate b (-ε, i)) := by
  set f : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg leftReg)
    (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ PresentedBicategory.mk mu := divHom _ lam mu hw₀
  set f' : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg leftReg)
    (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ PresentedBicategory.mk mu := divHom _ lam mu hw₁
  have hf : f.1 = List.replicate a (ε, i) ++ List.replicate b (-ε, i) := plainWord_twoBlock ..
  have hf' : f'.1 = List.replicate (a + 1) (ε, i) ++ List.replicate (b + 1) (-ε, i) :=
    plainWord_twoBlock ..
  have hm : cupDiagram k α lam ε i a b ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam f.1 f'.1 := by rw [hf, hf']; exact cupDiagram_mem_cells lam ε i a b
  rw [divIdem_eq_toEnd, divIdem_eq_toEnd] at h0
  have h3 := (idem_cup_absorb (R := R) hQ0 hf hf' hm).symm.trans h0
  have h2 := cell_eq_zero_iff.1 (cup_eq_zero_of_cup_idem_eq_zero (R := R) hf hf' hm hQ0 h3)
  rw [hf, hf', ← replicate_pair] at h2
  exact h2

end Generic

section General

variable {I : Type u} {X : Type v} [AddCommGroup X]
  (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ) [Fact (IsBubbleCompatible α h Q c)]
  {ε : ℤˣ} {i : I} {lam : X} {a b : ℕ}

/-- A diagram between the words of the blocks as a 2-morphism. -/
abbrev blocksCell (hab : (ε : ℤ) * h i lam = (b : ℤ) - a)
    (m : PreCell k (Letter I) (Gen I X (LeftGen I X)))
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
      (List.replicate (a + 1) (ε, i) ++ List.replicate (b + 1) (-ε, i))
      (List.replicate a (ε, i) ++ List.replicate b (-ε, i))) :
    U.word k α h Q c (twoBlock ε i (a + 1) (b + 1)) lam _
        (add_wtDiv_twoBlock α h (succ_sub_succ h hab)) ⟶
      U.word k α h Q c (twoBlock ε i a b) lam _ (add_wtDiv_twoBlock α h hab) :=
  PresentedBicategory.cell _ _ m (id (by
    simpa only [U.obj, U.word, divHom, homMk_val, as_mk, plainWord_twoBlock] using hm))

/-- The cup on two new strands between the words of the blocks as a 2-morphism. -/
abbrev blocksCupCell (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) :
    U.word k α h Q c (twoBlock ε i a b) lam _ (add_wtDiv_twoBlock α h hab) ⟶
      U.word k α h Q c (twoBlock ε i (a + 1) (b + 1)) lam _
        (add_wtDiv_twoBlock α h (succ_sub_succ h hab)) :=
  cupCell _ _

variable (hQ0 : Q i i = 0) (hab : (ε : ℤ) * h i lam = (b : ℤ) - a)

include hQ0

/-- The cap between the blocks is the crossings of all the strands, the cap and the staircases
of the remaining strands, times its scalar: the idempotents around them change nothing. -/
theorem blocksCap_eq_capCell :
    blocksCap k α h Q c ε i lam a b hab =
      (capScale c ε i (wordAct (act α) (List.replicate b (-ε, i)) lam) : k) •
        blocksCell k α h Q c hab (capDiagram k α lam ε i a b)
          (capDiagram_mem_cells lam ε i a b) := by
  have : HasCoreRel α Q (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) :=
    ⟨fun _ _ _ => Set.subset_union_left⟩
  exact (smul_between (capScale c ε i (wordAct (act α) (List.replicate b (-ε, i)) lam) : k)
    (U.divIdem k α h Q c _ _ _ _)
    (blocksCell k α h Q c hab (capDiagram k α lam ε i a b) (capDiagram_mem_cells lam ε i a b))
    (U.divIdem k α h Q c _ _ _ _)).trans (congrArg _ (divIdem_capCell_divIdem
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) hQ0
      (add_wtDiv_twoBlock α h (succ_sub_succ h hab)) (add_wtDiv_twoBlock α h hab)))

/-- The cup between the blocks is the cup on two new strands followed by the idempotents of the
longer blocks, times its scalar: the idempotents before it change nothing. -/
theorem blocksCup_eq_cupCell :
    blocksCup k α h Q c ε i lam a b hab =
      (cupScale c ε i (wordAct (act α) (List.replicate b (-ε, i)) lam) : k) •
        (blocksCupCell k α h Q c hab ≫ U.divIdem k α h Q c _ _ _ _) := by
  have : HasCoreRel α Q (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) :=
    ⟨fun _ _ _ => Set.subset_union_left⟩
  refine (smul_between (cupScale c ε i (wordAct (act α) (List.replicate b (-ε, i)) lam) : k)
    (U.divIdem k α h Q c _ _ _ _) (blocksCupCell k α h Q c hab)
    (U.divIdem k α h Q c _ _ _ _)).trans (congrArg _ ?_)
  have h1 := idem_cup_absorb (R := fun lam x y => coreRel k α Q lam x y ∪
      extendedRel k α h c lam x y) (a := PresentedBicategory.mk lam)
    (b := PresentedBicategory.mk _) hQ0
    (f := divHom _ lam _ (add_wtDiv_twoBlock α h hab))
    (f' := divHom _ lam _ (add_wtDiv_twoBlock α h (succ_sub_succ h hab)))
    (plainWord_twoBlock ε i a b) (plainWord_twoBlock ε i (a + 1) (b + 1))
    (by simpa only [divHom, homMk_val, as_mk, plainWord_twoBlock] using
      cupDiagram_mem_cells (k := k) (α := α) lam ε i a b)
  rw [← divIdem_eq_toEnd, ← divIdem_eq_toEnd] at h1
  exact h1

/-- The cap between the blocks is the idempotents of the blocks around the crossings that carry
the strand of each block next to the other block across the rest of its block, followed by the
cap on these two strands, times its scalar. -/
theorem blocksCap_eq_innerPass
    (hm : innerPassLeft k α lam ε i a (List.replicate (b + 1) (-ε, i)) *
        innerPassRight k α lam (-ε) i b (List.replicate (a + 1) (ε, i)) *
        gen k α lam (List.replicate a (ε, i)) (capGen ε i) (List.replicate b (-ε, i)) ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        (List.replicate (a + 1) (ε, i) ++ List.replicate (b + 1) (-ε, i))
        (List.replicate a (ε, i) ++ List.replicate b (-ε, i))) :
    blocksCap k α h Q c ε i lam a b hab =
      (capScale c ε i (wordAct (act α) (List.replicate b (-ε, i)) lam) : k) •
        (U.divIdem k α h Q c _ _ _ _ ≫ blocksCell k α h Q c hab _ hm ≫
          U.divIdem k α h Q c _ _ _ _) := by
  have : HasCoreRel α Q (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) :=
    ⟨fun _ _ _ => Set.subset_union_left⟩
  rw [blocksCap_eq_capCell k α h Q c hQ0 hab]
  exact congrArg _ (divIdem_innerPass_divIdem
    (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) hQ0
    (add_wtDiv_twoBlock α h (succ_sub_succ h hab)) (add_wtDiv_twoBlock α h hab)
    (by simpa only [plainWord_twoBlock] using hm)).symm

end General

namespace SlTwoModel

/-- In `sl₂` the cap between blocks of any exponents is not zero. -/
theorem blocksCap_ne_zero (r : ℚˣ) (ε : ℤˣ) (lam : ℤ) (a b : ℕ)
    (hab : (ε : ℤ) * coroot 0 lam = (b : ℤ) - a) :
    blocksCap ℚ root coroot zeroQ (fun _ _ => r) ε 0 lam a b hab ≠ 0 := by
  intro h0
  rw [blocksCap_eq_capCell ℚ root coroot zeroQ (fun _ _ => r) rfl hab] at h0
  have : HasCoreRel root zeroQ (fun lam x y => coreRel ℚ root zeroQ lam x y ∪
      extendedRel ℚ root coroot (fun _ _ => r) lam x y) := ⟨fun _ _ _ => Set.subset_union_left⟩
  exact capGen_notMem r ε lam _ _ (capGen_mem_of_capCell_eq_zero
    (R := fun lam x y => coreRel ℚ root zeroQ lam x y ∪
      extendedRel ℚ root coroot (fun _ _ => r) lam x y) (Q := zeroQ) rfl
    (add_wtDiv_twoBlock root coroot (succ_sub_succ coroot hab))
    (add_wtDiv_twoBlock root coroot hab) ((smul_eq_zero.1 h0).resolve_left (Units.ne_zero _)))

/-- In `sl₂` the cup between blocks of any exponents is not zero. -/
theorem blocksCup_ne_zero (r : ℚˣ) (ε : ℤˣ) (lam : ℤ) (a b : ℕ)
    (hab : (ε : ℤ) * coroot 0 lam = (b : ℤ) - a) :
    blocksCup ℚ root coroot zeroQ (fun _ _ => r) ε 0 lam a b hab ≠ 0 := by
  intro h0
  have : HasCoreRel root zeroQ (fun lam x y => coreRel ℚ root zeroQ lam x y ∪
      extendedRel ℚ root coroot (fun _ _ => r) lam x y) := ⟨fun _ _ _ => Set.subset_union_left⟩
  refine cupGen_notMem r ε lam _ _ (cupGen_mem_of_cupCell_eq_zero
    (R := fun lam x y => coreRel ℚ root zeroQ lam x y ∪
      extendedRel ℚ root coroot (fun _ _ => r) lam x y) (Q := zeroQ) rfl
    (add_wtDiv_twoBlock root coroot (succ_sub_succ coroot hab))
    (add_wtDiv_twoBlock root coroot hab) ?_)
  refine ((smul_eq_zero (r := (cupScale (fun _ _ => r) ε (0 : Fin 1)
    (wordAct (act root) (List.replicate b (-ε, 0)) lam) : ℚ))).1 ?_).resolve_left (Units.ne_zero _)
  exact (smul_between _ _ _ _).symm.trans h0

end SlTwoModel

end FoamCat

end
