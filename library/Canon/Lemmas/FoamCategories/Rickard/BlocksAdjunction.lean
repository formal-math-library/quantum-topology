/-
The products of two divided powers in a Rickard complex and their left adjoints.
-/
import Canon.Lemmas.FoamCategories.Rickard.BlocksMate
import Canon.Lemmas.FoamCategories.Rickard.IdempotentAdjunction
import Canon.Lemmas.FoamCategories.Rickard.LeftDualityDegree
import Canon.Lemmas.FoamCategories.Rickard.LongMate

/-!
# Adjunctions between products of two divided powers

The terms of a Rickard complex and those of its inverse are products of two divided powers of `E i`
and `F i`, in opposite order. Between the weights `λ` and `μ = s_i λ` they are adjoint, and the caps
of one complex are conjugate to the cups of the other.

* `FoamCat.wordAdj`: the adjunction between the words of thin strands.
* `FoamCat.conjugateEquiv_wordLong`, `FoamCat.conjugateEquiv_midCap`: the mates of the crossings of
  two blocks and of the cap between them.
* `FoamCat.blocksAdjunction`: the adjunction between the products of divided powers.
* `FoamCat.conjugateEquiv_capHomTo`: the cap between two blocks is conjugate to the cup between the
  adjoint blocks.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)]

/-- The mate of the crossing of two neighbouring strands of a block is the crossing of two
neighbouring strands of the dual block. -/
theorem conjugateEquiv_blockCross {p q : PresentedBicategory k (act α) (Gen.reg leftReg)
    (Gen.dom leftDom) (Gen.cod leftCod) (relU α h Q c)} {l : p ⟶ q} {r : q ⟶ p}
    (hlr : l.1 = dualWord r.1) {ε : ℤˣ} {i : I} {u v u' v' : List (Letter I)} {m s : ℕ}
    (hs : s + 1 < m) (hl : l.1 = u ++ List.replicate m (ε, i) ++ v)
    (hr : r.1 = v' ++ List.replicate m (-ε, i) ++ u') (hu : u = dualWord u')
    (hv : v = dualWord v') :
    conjugateEquiv (leftAdj l r hlr) (leftAdj l r hlr) (blockCross l ε i u v m s) =
      blockCross r (-ε) i v' u' m (m - 2 - s) := by
  rw [blockCross_eq_cell l ε i u v m hl hs, blockCross_eq_cell r (-ε) i v' u' m hr (by omega)]
  have hd := fun n => (dualWord_replicate (-ε) i n).trans (by rw [neg_neg])
  have hw : r.1 = v' ++ List.replicate (m - 2 - s) (-ε, i) ++ [(-ε, i), (-ε, i)] ++
      (List.replicate s (-ε, i) ++ u') := by
    rw [hr, show m = m - 2 - s + 2 + s by omega, List.replicate_add, List.replicate_add]
    simp [show m - 2 - s + 2 + s - 2 - s = m - 2 - s by omega]
  have e₁ : u ++ List.replicate s (ε, i) = dualWord (List.replicate s (-ε, i) ++ u') := by
    rw [dualWord_append, hd, hu]
  have e₂ : List.replicate (m - 2 - s) (ε, i) ++ v =
      dualWord (v' ++ List.replicate (m - 2 - s) (-ε, i)) := by
    rw [dualWord_append, hd, hv]
  have e₃ : m - 2 - (m - 2 - s) = s := by omega
  have key := conjugateEquiv_strandCross (f := l) (g := r) (-ε) i _ _ hw hlr
  simp only [← e₁, ← e₂, neg_neg] at key
  have hn := strandCross_mem_of_eq r (-ε) i v' u' m hr (r := m - 2 - s) (by omega)
  simp only [e₃] at hn ⊢
  exact key (strandCross_mem_of_eq l ε i u v m hl hs) hn

variable {C : QuantumGroup.CartanDatum I} (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

variable {lam mu : X} {ε : ℤˣ} {i : I} {a b : ℕ}
  (hP : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i a b) = mu)
  (hL : mu + QuantumGroup.Udot.wtDiv α (twoBlock ε i b a) = lam)

/-- The words of two blocks in opposite order are dual. -/
theorem plainWord_twoBlock_eq_dualWord (ε : ℤˣ) (i : I) (a b : ℕ) :
    plainWord (twoBlock ε i b a) = dualWord (plainWord (twoBlock ε i a b)) := by
  simp [plainWord_twoBlock, dualWord, dualLetter, List.map_replicate]

/-- The adjunction between the words of two blocks. -/
def wordAdj : U.word k α h Q c (twoBlock ε i b a) mu lam hL ⊣
    U.word k α h Q c (twoBlock ε i a b) lam mu hP :=
  leftAdj _ _ (plainWord_twoBlock_eq_dualWord ε i a b)

include hQ0 in
/-- The mate of the longest crossings of two blocks is, up to a sign, that of the dual blocks. -/
theorem conjugateEquiv_wordLong : conjugateEquiv (wordAdj hP hL) (wordAdj hP hL)
    (wordLong (k := k) (h := h) (Q := Q) (c := c) _ hL) =
      ((-1) ^ (a.choose 2 + b.choose 2) : k) •
        (wordLong _ hP : U.word k α h Q c _ lam mu hP ⟶ U.word k α h Q c _ lam mu hP) := by
  have hcore : HasCoreRel α Q (relU α h Q c) := ⟨fun _ _ _ => Set.subset_union_left⟩
  have hl := plainWord_twoBlock ε i b a
  have hr := plainWord_twoBlock ε i a b
  refine conjugateEquiv_cell_seqOf (R := relU α h Q c) (wordAdj hP hL) (hQ0 i) hl hr
    (fun s hs => conjugateEquiv_blockCross _ hs hl (hr.trans (List.append_nil _).symm) rfl
      (dualWord_replicate ε i a).symm) (fun s hs => ?_) _ _
  have key := conjugateEquiv_blockCross (h := h) (Q := Q) (c := c)
    (l := U.word k α h Q c _ mu lam hL) (r := U.word k α h Q c _ lam mu hP)
    (plainWord_twoBlock_eq_dualWord ε i a b) (ε := -ε) (i := i) (u := List.replicate b (ε, i))
    (v := []) (u' := List.replicate b (-ε, i)) (v' := []) hs (hl.trans (List.append_nil _).symm)
    (by rw [neg_neg]; exact hr) (by rw [dualWord_replicate, neg_neg]) rfl
  rw [neg_neg] at key
  exact key

/-- The unit and the counit of the adjunction between the words of two blocks have degree zero. -/
theorem wordAdj_mem (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    (wordAdj (k := k) (h := h) (Q := Q) (c := c) hP hL).unit ∈ Grading.deg _ _ 0 ∧
      (wordAdj (k := k) (h := h) (Q := Q) (c := c) hP hL).counit ∈ Grading.deg _ _ 0 :=
  have hw := plainWord_twoBlock ε i a b
  ⟨leftAdj_unit_mem C hα hQ0 hQ _ hw hab, leftAdj_counit_mem C hα hQ0 hQ _ hw hab⟩

/-- The mate of the cap between two blocks of thin strands is the cup between the dual blocks. -/
theorem conjugateEquiv_midCap
    {hP' : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i (a + 1) (b + 1)) = mu}
    {hL' : mu + QuantumGroup.Udot.wtDiv α (twoBlock ε i (b + 1) (a + 1)) = lam} :
    conjugateEquiv (wordAdj hP hL) (wordAdj hP' hL') (midCap hL' hL) =
      (midCup hP hP' : U.word k α h Q c _ lam mu hP ⟶ U.word k α h Q c _ lam mu hP') := by
  have key := conjugateEquiv_cap (h := h) (Q := Q) (c := c)
    (f₁ := U.word k α h Q c _ mu lam hL) (f₂ := U.word k α h Q c _ mu lam hL')
    (g₁ := U.word k α h Q c _ lam mu hP) (g₂ := U.word k α h Q c _ lam mu hP') ε i
    (List.replicate a (ε, i)) (List.replicate b (-ε, i)) (plainWord_twoBlock ε i a b)
    ((plainWord_twoBlock ε i (a + 1) (b + 1)).trans (replicate_pair ε i a b).symm)
    (plainWord_twoBlock_eq_dualWord ε i a b)
    (plainWord_twoBlock_eq_dualWord ε i (a + 1) (b + 1))
  simp only [dualWord_replicate, neg_neg] at key
  exact key (midCap_mem_cells _ mu ε i b a) (midCup_mem_cells _ lam ε i a b)

/-- The mate on the left adjoints of a 2-morphism of degree `n` between right adjoints. -/
theorem conjugateEquiv_symm_mem {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    [Grading B] {a b : B} {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    {p q n : ℤ} (hη : adj₁.unit ∈ Grading.deg (𝟙 a) (l₁ ≫ r₁) p)
    (hε : adj₂.counit ∈ Grading.deg (r₂ ≫ l₂) (𝟙 b) q) {x : r₁ ⟶ r₂}
    (hx : x ∈ Grading.deg r₁ r₂ n) :
    (conjugateEquiv adj₁ adj₂).symm x ∈ Grading.deg l₂ l₁ (p + n + q) := by
  rw [conjugateEquiv_symm_apply']
  exact Grading.mem_of_eq (by ring)
    (Grading.comp_mem (Grading.leftUnitor_inv_mem l₂)
      (Grading.comp_mem (Grading.whiskerRight_mem l₂ hη)
        (Grading.comp_mem (Grading.associator_hom_mem l₁ r₁ l₂)
          (Grading.comp_mem (Grading.whiskerLeft_mem l₁ (Grading.whiskerRight_mem l₂ hx))
            (Grading.comp_mem (Grading.whiskerLeft_mem l₁ hε)
              (Grading.rightUnitor_hom_mem l₁))))))

/-- The mate of the idempotent of two blocks followed by the staircases of the adjoint blocks. -/
def mateStair : U.word k α h Q c _ mu lam hL ⟶ U.word k α h Q c _ mu lam hL :=
  (conjugateEquiv (wordAdj hP hL) (wordAdj hP hL)).symm (U.divIdem k α h Q c _ lam mu hP) ≫
    wordStair _ hL

/-- The degree of `FoamCat.mateStair`. -/
theorem mateStair_mem (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) :
    mateStair (k := k) (h := h) (Q := Q) (c := c) hP hL ∈
      (U.grading k α h Q c C hα hQ0 hQ).deg _ _ (-(2 * divShift C (twoBlock ε i b a))) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  obtain ⟨hu, hc⟩ := wordAdj_mem (c := c) hα hQ0 hQ hP hL hab
  exact Grading.mem_of_eq (by ring) (Grading.comp_mem
    (conjugateEquiv_symm_mem (wordAdj hP hL) (wordAdj hP hL) hu hc
      (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ lam mu hP))
    (wordStair_mem_deg hα hQ0 hQ _ hL))

include hQ0 in
/-- The longest crossings followed by `FoamCat.mateStair` are the idempotent of the blocks. -/
theorem wordLong_comp_mateStair : wordLong _ hL ≫ mateStair hP hL =
    (U.divIdem k α h Q c _ mu lam hL : _ ⟶ U.word k α h Q c (twoBlock ε i b a) mu lam hL) :=
  wordLong_comp_mate_comp_wordStair hQ0 hP hL (wordAdj hP hL) (conjugateEquiv_wordLong hQ0 hP hL)

include hQ0 in
/-- The mate of `FoamCat.mateStair` followed by the longest crossings is the idempotent of the dual
blocks. -/
theorem conjugateEquiv_mateStair_comp_wordLong : conjugateEquiv (wordAdj hP hL) (wordAdj hP hL)
    (mateStair hP hL ≫ wordLong _ hL) =
      (U.divIdem k α h Q c _ lam mu hP : _ ⟶ U.word k α h Q c (twoBlock ε i a b) lam mu hP) := by
  rw [← Equiv.eq_symm_apply]
  exact mate_comp_wordStair_comp_wordLong hQ0 hP hL (wordAdj hP hL)
    (by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]) (conjugateEquiv_wordLong hQ0 hP hL)

/-- The shift of the product of two divided powers does not depend on their order. -/
theorem divShift_twoBlock_comm (C : QuantumGroup.CartanDatum I) (ε : ℤˣ) (i : I) (a b : ℕ) :
    divShift C (twoBlock ε i a b) = divShift C (twoBlock ε i b a) := by
  rw [divShift_twoBlock, divShift_twoBlock, add_comm]

/-- The product of the divided powers of `(ε, i)` and `(-ε, i)` with exponents `b` and `a` from
`μ` to `λ` is left adjoint to the one with exponents `a` and `b` from `λ` to `μ`. -/
def blocksAdjunction (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) {t t' : ℤ} (ht : t + t' = 0) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    Bicategory.Adjunction (B := LocalIdempotentCompletion (FormalSums (Shifted (U k α h Q c))))
      (a := (Shifted.mk (U.obj k α h Q c mu) : Shifted (U k α h Q c)))
      (b := (Shifted.mk (U.obj k α h Q c lam) : Shifted (U k α h Q c)))
      (U.divPowObj k α h Q c C hα hQ0 hQ (twoBlock ε i b a) mu lam hL t)
      (U.divPowObj k α h Q c C hα hQ0 hQ (twoBlock ε i a b) lam mu hP t') :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  idemAdjunction (wordAdj hP hL) (n := 0) (d := 2 * divShift C (twoBlock ε i b a))
    (wordAdj_mem hα hQ0 hQ hP hL hab).1 (wordAdj_mem hα hQ0 hQ hP hL hab).2
    (U.divIdem_comp_self k α h Q c hQ0 _ mu lam hL)
    (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ mu lam hL)
    (U.divIdem_comp_self k α h Q c hQ0 _ lam mu hP)
    (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ lam mu hP)
    (wordLong_mem_deg hα hQ0 hQ _ hL) (mateStair_mem hα hQ0 hQ hP hL hab)
    (wordLong_comp_mateStair hQ0 hP hL) (conjugateEquiv_mateStair_comp_wordLong hQ0 hP hL)
    (by rw [divShift_twoBlock_comm C ε i a b]; linarith)

variable {hP' : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i (a + 1) (b + 1)) = mu}
  {hL' : mu + QuantumGroup.Udot.wtDiv α (twoBlock ε i (b + 1) (a + 1)) = lam}

/-- **The cap between two blocks is conjugate to the cup between the adjoint blocks.** -/
theorem conjugateEquiv_capHomTo (hab : (ε : ℤ) * h i lam = (b : ℤ) - a)
    (hba : (ε : ℤ) * h i mu = (a : ℤ) - b) {t₁ t₂ t₁' t₂' : ℤ} (ht₁ : t₁ + t₁' = 0)
    (ht₂ : t₂ + t₂' = 0) (ht : t₂ - t₁ = (C.d i : ℤ)) (ht' : t₁' - t₂' = (C.d i : ℤ)) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    conjugateEquiv (blocksAdjunction (c := c) hα hQ0 hQ hP hL hab ht₁)
        (blocksAdjunction (c := c) hα hQ0 hQ hP' hL' (succ_sub_succ h hab) ht₂)
        (capHomTo hα hQ0 hQ hL hL' hba t₂ t₁ ht) =
      cupHomTo hα hQ0 hQ hP hP' hab t₁' t₂' ht' := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact conjugateEquiv_idemAdjunction (adj₁ := wordAdj hP hL) (adj₂ := wordAdj hP' hL')
    (hz := Equiv.apply_symm_apply _ _)
    (h := wordLong_comp_mate_cup hQ0 _ _ (conjugateEquiv_wordLong hQ0 hP hL)
      (conjugateEquiv_wordLong hQ0 hP' hL') (conjugateEquiv_midCap hP hL)) ..

end FoamCat

end
