/-
The reflection of the cups between two blocks.
-/
import Canon.FoamCategories.BlockCups
import Canon.Lemmas.KacMoody.Canonical.ReflectionDivided

/-!
# The reflection of the cups between two blocks

The crossings and the staircases of two blocks compose to the idempotent of the blocks and, in
the other order, to its reflection.  They carry the reflection of a cup between two blocks to a
non-zero multiple of the cap (`FoamCat.exists_reflect_blocksCup`).

## Main results

* `FoamCat.wordLong`, `FoamCat.wordStair`, `FoamCat.exists_reflect_blocksCup`.
-/

universe u v w

open CategoryTheory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

/-- The signed crossing of a block used in Rickard complexes is that of the reflection of divided
powers. -/
theorem signedLong_eq : signedLong (I := I) k α = KacMoody.signedLong k α :=
  rfl

variable (h c) in
/-- The crossings and the staircases of the blocks compose to `e_w`, and the reflection fixes
both. -/
theorem seqOf_signedLong_comp_stairDots (hQ0 : ∀ i, Q i i = 0) (w : List (ℤˣ × I × ℕ))
    (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu)
    (hmL : seqOf (KacMoody.signedLong k α) lam w [] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) lam (plainWord w) (plainWord w))
    (hmS : seqOf (stairDots k α) lam w [] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) lam (plainWord w) (plainWord w)) :
    let f : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod) (relU α h Q c)) ⟶ PresentedBicategory.mk mu :=
      divHom w lam mu hw
    cell f f _ hmL ≫ cell f f _ hmS = (KacMoody.divIdem w lam mu hw : f ⟶ f) ∧
      endFlip f (cell f f _ hmL) = cell f f _ hmL ∧
        endFlip f (cell f f _ hmS) = cell f f _ hmS := by
  intro f
  have hf : f.1 = [] ++ plainWord w := (List.nil_append _).symm
  have hL := isBlockFamily_signedLong (k := k) (α := α)
  have hS := isBlockFamily_stairDots (k := k) (α := α)
  let x : f ⟶ f := cell f f _ hmL
  let y : f ⟶ f := cell f f _ hmS
  refine ⟨?_, ?_, ?_⟩
  · show x ≫ y = _
    have h1 := hS.toEnd_seqOf_mul hL f w [] hf
    have h2 := (hL.mul hS).toEnd_seqOf_congr (R := relU α h Q c) isBlockFamily_blockIdem f
      (fun ε i m u v _ => congrArg (toEnd f) (blockIdem_eq_signedLong_mul _ ε i m u v).symm) w [] hf
    rw [h2, ← seqIdem_eq_seqOf] at h1
    change toEnd f (seqOf (stairDots k α) lam w []) *
      toEnd f (seqOf (KacMoody.signedLong k α) lam w []) = toEnd f (seqIdem k α lam w []) at h1
    rw [toEnd_of_mem f hmL, toEnd_of_mem f hmS,
      toEnd_of_mem f (seqIdem_mem_cells lam w [])] at h1
    exact h1
  · show endFlip f x = x
    have h1 := toEnd_flipU_seqOf f hL
      (fun ε i m u v hf' => toEnd_flipU_signedLong f ε i u v m (hQ0 i) hf') w [] hf
    change toEnd f (flipU (seqOf (KacMoody.signedLong k α) lam w [])) =
      toEnd f (seqOf (KacMoody.signedLong k α) lam w []) at h1
    rwa [← endFlip_toEnd f hmL, toEnd_of_mem f hmL] at h1
  · show endFlip f y = y
    have h1 := toEnd_flipU_seqOf f hS
      (fun ε i m u v hf' => toEnd_flipU_stairDots f ε i u v m hf') w [] hf
    change toEnd f (flipU (seqOf (stairDots k α) lam w [])) =
      toEnd f (seqOf (stairDots k α) lam w []) at h1
    rwa [← endFlip_toEnd f hmS, toEnd_of_mem f hmS] at h1

variable (h c Q) in
/-- The crossings of all the strands of the blocks have twice the degree of the shift. -/
theorem seqOf_signedLong_mem_degree (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (w : List (ℤˣ × I × ℕ)) (lam : X)
    (hm : seqOf (KacMoody.signedLong k α) lam w [] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) lam (plainWord w) (plainWord w)) :
    Hom₂.mk (relU α h Q c) _ hm ∈ Hom₂.degree (Gen.deg C h (leftDeg C h)) (relU α h Q c) lam
      (plainWord w) (plainWord w) (2 * divShift C w) := by
  refine Hom₂.mk_mem_degree hm ?_
  rw [← (sum_map_divShift C w).1]
  refine seqOf_mem_homogeneousPart (A := KacMoody.signedLong k α)
    (d := fun _ i m => (m.choose 2 : ℤ) * -(2 * (C.d i : ℤ)))
    (fun lam ε i m u v => Submodule.smul_mem _ _ ?_) lam w []
  rw [← sum_range_long]
  exact list_prod_mem_homogeneousPart _ _ _ fun j _ =>
    list_prod_mem_homogeneousPart _ _ _ fun r _ =>
      strandCross_mem_homogeneousPart C (leftDeg C h) hα lam ε i _ _

variable (h c Q) in
/-- The staircases of dots on the blocks have minus twice the degree of the shift. -/
theorem seqOf_stairDots_mem_degree (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (w : List (ℤˣ × I × ℕ)) (lam : X)
    (hm : seqOf (stairDots k α) lam w [] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) lam (plainWord w) (plainWord w)) :
    Hom₂.mk (relU α h Q c) _ hm ∈ Hom₂.degree (Gen.deg C h (leftDeg C h)) (relU α h Q c) lam
      (plainWord w) (plainWord w) (-(2 * divShift C w)) := by
  refine Hom₂.mk_mem_degree hm ?_
  rw [← (sum_map_divShift C w).2]
  refine seqOf_mem_homogeneousPart (A := stairDots k α)
    (d := fun _ i m => (m.choose 2 : ℤ) * (2 * (C.d i : ℤ)))
    (fun lam ε i m u v => ?_) lam w []
  rw [← sum_range_stair]
  exact list_prod_mem_homogeneousPart _ _ _ fun r _ =>
    pow_mem_homogeneousPart (strandDot_mem_homogeneousPart C (leftDeg C h) hα lam ε i _ _) _

variable [Fact (IsBubbleCompatible α h Q c)] {lam mu : X}

/-- The crossings of all the strands of each block of a sequence of divided powers. -/
def wordLong (w : List (ℤˣ × I × ℕ)) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    U.word k α h Q c w lam mu hw ⟶ U.word k α h Q c w lam mu hw :=
  cell _ _ (seqOf (KacMoody.signedLong k α) lam w [])
    (id (isBlockFamily_signedLong.seqOf_mem_cells lam w []))

/-- The staircases of dots on each block of a sequence of divided powers. -/
def wordStair (w : List (ℤˣ × I × ℕ)) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    U.word k α h Q c w lam mu hw ⟶ U.word k α h Q c w lam mu hw :=
  cell _ _ (seqOf (stairDots k α) lam w [])
    (id (isBlockFamily_stairDots.seqOf_mem_cells lam w []))

omit [Fact (IsBubbleCompatible α h Q c)] in
/-- The class of the reflection of a span of diagrams. -/
theorem endFlip_cell {p q : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
    (Gen.cod leftCod) (relU α h Q c)} (f : p ⟶ q)
    {m : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) p.as f.1 f.1) :
    endFlip f (cell f f m hm) =
      cell f f (flipU m) ((isReflection_gen α h Q c).mem_cells hm) := rfl

/-- The reflection of a class is the class of the reflection. -/
theorem reflect_cell {p q : U k α h Q c} {f g : p ⟶ q}
    {m : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) p.as f.1 g.1) :
    U.reflect (cell f g m hm) = cell g f (flipU m) ((isReflection_gen α h Q c).mem_cells hm) :=
  rfl

section Degrees

variable {C : QuantumGroup.CartanDatum I} (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (w : List (ℤˣ × I × ℕ)) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu)

/-- The crossings of the blocks have twice the degree of the shift of the divided powers. -/
theorem wordLong_mem_deg : wordLong (k := k) (h := h) (Q := Q) (c := c) w hw ∈
    (U.grading k α h Q c C hα hQ0 hQ).deg _ _ (2 * divShift C w) :=
  seqOf_signedLong_mem_degree h Q c C hα w lam _

/-- The staircases have minus that degree. -/
theorem wordStair_mem_deg : wordStair (k := k) (h := h) (Q := Q) (c := c) w hw ∈
    (U.grading k α h Q c C hα hQ0 hQ).deg _ _ (-(2 * divShift C w)) :=
  seqOf_stairDots_mem_degree h Q c C hα w lam _

end Degrees

variable (hQ0 : ∀ i, Q i i = 0) (w : List (ℤˣ × I × ℕ))
  (hw : lam + QuantumGroup.Udot.wtDiv α w = mu)

include hQ0

/-- The crossings and then the staircases are the idempotent. -/
theorem wordLong_comp_wordStair :
    wordLong (k := k) (h := h) (Q := Q) (c := c) w hw ≫ wordStair w hw =
      U.divIdem k α h Q c w lam mu hw :=
  (seqOf_signedLong_comp_stairDots h c hQ0 w lam mu hw _ _).1

/-- The reflection fixes the crossings of the blocks. -/
theorem reflect_wordLong :
    U.reflect (wordLong (k := k) (h := h) (Q := Q) (c := c) w hw) = wordLong w hw :=
  (reflect_cell _).trans ((endFlip_cell _ _).symm.trans
    (seqOf_signedLong_comp_stairDots h c hQ0 w lam mu hw
      (isBlockFamily_signedLong.seqOf_mem_cells lam w [])
      (isBlockFamily_stairDots.seqOf_mem_cells lam w [])).2.1)

/-- The reflection fixes the staircases of the blocks. -/
theorem reflect_wordStair :
    U.reflect (wordStair (k := k) (h := h) (Q := Q) (c := c) w hw) = wordStair w hw :=
  (reflect_cell _).trans ((endFlip_cell _ _).symm.trans
    (seqOf_signedLong_comp_stairDots h c hQ0 w lam mu hw
      (isBlockFamily_signedLong.seqOf_mem_cells lam w [])
      (isBlockFamily_stairDots.seqOf_mem_cells lam w [])).2.2)

/-- The staircases and then the crossings are the reflection of the idempotent. -/
theorem wordStair_comp_wordLong :
    wordStair (k := k) (h := h) (Q := Q) (c := c) w hw ≫ wordLong w hw =
      U.reflect (U.divIdem k α h Q c w lam mu hw) := by
  rw [← wordLong_comp_wordStair hQ0 w hw, U.reflect_comp, reflect_wordLong hQ0 w hw,
    reflect_wordStair hQ0 w hw]

/-- The reflection of a span between the idempotents of two sequences, read through the
crossings and the staircases. -/
theorem reflect_sandwich (w' : List (ℤˣ × I × ℕ))
    (hw' : lam + QuantumGroup.Udot.wtDiv α w' = mu)
    {m : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
      (plainWord w) (plainWord w')) :
    U.divIdem k α h Q c w' lam mu hw' ≫ wordLong w' hw' ≫
        U.reflect (U.divIdem k α h Q c w lam mu hw ≫
          (cell _ _ m (id hm) : U.word k α h Q c w lam mu hw ⟶ U.word k α h Q c w' lam mu hw') ≫
            U.divIdem k α h Q c w' lam mu hw') ≫
          wordStair w hw ≫ U.divIdem k α h Q c w lam mu hw =
      U.divIdem k α h Q c w' lam mu hw' ≫
        (cell _ _ (seqOf (KacMoody.signedLong k α) lam w' [] * flipU m *
            seqOf (stairDots k α) lam w [])
          (id (mul_mem_cells (mul_mem_cells (isBlockFamily_signedLong.seqOf_mem_cells lam w' [])
            ((isReflection_gen α h Q c).mem_cells hm))
            (isBlockFamily_stairDots.seqOf_mem_cells lam w []))) :
          U.word k α h Q c w' lam mu hw' ⟶ U.word k α h Q c w lam mu hw) ≫
          U.divIdem k α h Q c w lam mu hw := by
  have he := U.divIdem_comp_self k α h Q c hQ0 w lam mu hw
  have he' := U.divIdem_comp_self k α h Q c hQ0 w' lam mu hw'
  have hL := wordLong_comp_wordStair (k := k) (h := h) (Q := Q) (c := c) hQ0 w hw
  have hL' := wordLong_comp_wordStair (k := k) (h := h) (Q := Q) (c := c) hQ0 w' hw'
  have key : ∀ M : U.word k α h Q c w lam mu hw ⟶ U.word k α h Q c w' lam mu hw',
      U.divIdem k α h Q c w' lam mu hw' ≫ wordLong w' hw' ≫
          U.reflect (U.divIdem k α h Q c w lam mu hw ≫ M ≫ U.divIdem k α h Q c w' lam mu hw') ≫
            wordStair w hw ≫ U.divIdem k α h Q c w lam mu hw =
        U.divIdem k α h Q c w' lam mu hw' ≫ (wordLong w' hw' ≫ U.reflect M ≫ wordStair w hw) ≫
          U.divIdem k α h Q c w lam mu hw := fun M => by
    simp only [U.reflect_comp, ← wordStair_comp_wordLong hQ0, Category.assoc]
    rw [reassoc_of% hL, he, reassoc_of% hL', reassoc_of% he']
  exact (key _).trans (congrArg (fun x => _ ≫ x ≫ _) ((Category.assoc _ _ _).symm.trans rfl))

variable {ε : ℤˣ} {i : I} {a b : ℕ}

omit hQ0 in
/-- The reflection of a scaled cup between the crossings and the staircases is a scaled cap. -/
theorem long_mul_flipU_cupDiagram_mul_stair (r : k) :
    seqOf (KacMoody.signedLong k α) lam (twoBlock ε i (a + 1) (b + 1)) [] *
        flipU (r • cupDiagram k α lam ε i a b) * seqOf (stairDots k α) lam (twoBlock ε i a b) [] =
      r • capDiagram k α lam ε i a b := by
  rw [map_smul]
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    simp [cupDiagram, cupGen, capGen, capDiagram, seqOf, twoBlock, plainWord, mul_assoc,
      ← signedLong_eq, signedLong]

/-- **The reflection of a cup between two blocks is a multiple of the cap.** -/
theorem exists_reflect_blocksCup (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) :
    ∃ u : kˣ, U.divIdem k α h Q c _ lam _ (add_wtDiv_twoBlock α h (succ_sub_succ h hab)) ≫
      wordLong _ (add_wtDiv_twoBlock α h (succ_sub_succ h hab)) ≫
        U.reflect (blocksCup k α h Q c ε i lam a b hab) ≫
          wordStair _ (add_wtDiv_twoBlock α h hab) ≫
            U.divIdem k α h Q c _ lam _ (add_wtDiv_twoBlock α h hab) =
      (u : k) • blocksCap k α h Q c ε i lam a b hab := by
  refine ⟨cupScale c ε i (wordAct (act α) (List.replicate b (-ε, i)) lam) *
    (capScale c ε i (wordAct (act α) (List.replicate b (-ε, i)) lam))⁻¹, ?_⟩
  refine (reflect_sandwich hQ0 _ _ _ _ ?_).trans ?_
  · simpa only [plainWord_twoBlock] using Submodule.smul_mem _ _
      (cupDiagram_mem_cells (k := k) (α := α) lam ε i a b)
  refine Eq.trans ?_ ((congrArg (_ ≫ ·) (Linear.smul_comp _ _ _ _ _ _)).trans
    (Linear.comp_smul _ _ _ _ _ _))
  refine congrArg (_ ≫ ·) (congrArg (· ≫ _) ?_)
  refine (cell_congr ?_).trans (cell_smul _ _)
  rw [long_mul_flipU_cupDiagram_mul_stair, smul_smul, ← Units.val_mul, inv_mul_cancel_right]

end FoamCat

end
