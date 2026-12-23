/-
A cap between two blocks of strands, behind their crossings, is not zero.
-/
import Canon.Lemmas.FoamCategories.Rickard.SlTwoModel
import Canon.Lemmas.FoamCategories.Rickard.Square

/-!
# A cap between two blocks, behind their crossings, is not zero

If the crossings of two strands `F_i F_i` and of two strands `E_i E_i`, followed by the cap `ε'_i`
between them, vanish modulo the relations, then so does the crossing of `F_i F_i` followed by the
cap next to it (`FoamCat.crossF_lcap_mem_of_crosses_lcap`): a dot on the outer strand `E_i` removes
the second crossing, and a zigzag the strand. A second zigzag leaves the crossing alone
(`FoamCat.crossF_mem_of_crossF_lcap`), and then the identity of `F_i F_i` is zero
(`FoamCat.id_eq_zero_of_crossF_mem`). So in the 2-category of `sl₂` neither happens, and the
idempotents of the blocks may stand in front (`FoamCat.SlTwoModel.cap_one_zero_notMem`,
`FoamCat.SlTwoModel.cap_one_one_notMem`).
-/

universe u v w

open CategoryTheory PresentedBicategory KacMoody

namespace FoamCat

section

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  [hcore : HasCoreRel α Q R] [hleft : HasLeftRel α h Q c R] (i : I)

include hleft

omit hcore in
/-- If the crossing of two strands `F_i` followed by a cap `ε'_i` next to it is a relation, then
so is the crossing. -/
theorem crossF_mem_of_crossF_lcap {a b : X} (hb : wordAct (act α) [(-1, i)] a = b)
    (h0 : strandCross k α b (-1) i [] [(1, i)] * gen k α b [(-1, i)] (Gen.lcounit i) [] ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R b
        [(-1, i), (-1, i), (1, i)] [(-1, i)]) :
    (strandCross k α a (-1) i [] [] : PreCell k (Letter I) (Gen I X (LeftGen I X))) ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
        [(-1, i), (-1, i)] [(-1, i), (-1, i)] := by
  have key : ∀ g : UFam k α R a,
      ZcrossF a [] i i [(1, i), (-1, i)] (Zlcounit a [(-1, i)] i [(-1, i)] g) = 0 := by
    intro g
    have h1 := wordProj_rep_whisk_eq_zero (R := R) [] [(-1, i)] hb h0 g
    simp only [strandCross, show ¬((-1 : ℤˣ) = 1) by decide, if_false, map_mul,
      rep_whisk_gen k α a b _ _ _ _ _ hb, Zgen_unit, Zgen_counit, Zgen_cross, Zgen_lcounit,
      Module.End.mul_apply, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append] at h1
    rw [← (isCellOp_crossF a i i).proj [] [(1, i), (-1, i)]]
    simpa [P, ZcrossF_apply, Zsigma_apply] using h1
  refine (mem_ideal_iff_wordProj_rep (strandCross_mem_cells a (-1) i [] [])).2 fun f => ?_
  have e1 : ∀ g : UFam k α R a,
      ZcrossF a [] i i [] (Zlunit a [(-1, i), (-1, i)] i [] g) =
        Zlunit a [(-1, i), (-1, i)] i [] (ZcrossF a [] i i [(1, i), (-1, i)] g) :=
    fun g => (isCellOp_crossF a i i).exch (isCellOp_lunit a i) [] [] [] g
  have e : ZcrossF a [] i i [] f = 0 := by
    have := congrArg (Zlunit a [(-1, i), (-1, i)] i []) (key f)
    rw [← e1, Zlunit_Zlcounit', map_zero] at this
    simpa using (((isCellOp_crossF a i i).sees [] [] f).symm.trans this)
  have h2 : rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
      (strandCross k α a (-1) i [] []) f = ZcrossF a [] i i [] f := by
    simp [strandCross, rep_gen, Zgen_unit, Zgen_counit, Zgen_cross, ZcrossF_apply, Zsigma_apply]
  rw [h2, e, map_zero]

include hcore in
/-- If the crossings of two strands `F_i` and of two strands `E_i` followed by the cap `ε'_i`
between them are a relation, then so is the crossing of `F_i F_i` followed by the cap. -/
theorem crossF_lcap_mem_of_crosses_lcap {a b : X} (hb : wordAct (act α) [(-1, i)] a = b)
    (h0 : strandCross k α b (-1) i [] [(1, i), (1, i)] *
        strandCross k α b 1 i [(-1, i), (-1, i)] [] *
        gen k α b [(-1, i)] (Gen.lcounit i) [(1, i)] ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R b
        [(-1, i), (-1, i), (1, i), (1, i)] [(-1, i), (1, i)]) :
    strandCross k α a (-1) i [] [(1, i)] * gen k α a [(-1, i)] (Gen.lcounit i) [] ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
        [(-1, i), (-1, i), (1, i)] [(-1, i)] := by
  have hx : ∀ g : UFam k α R a, ZcrossF a [] i i [(1, i), (1, i), (-1, i)]
      (Zcross a [(-1, i), (-1, i)] i i [(-1, i)]
        (Zlcounit a [(-1, i)] i [(1, i), (-1, i)] g)) = 0 := by
    intro g
    have h1 := wordProj_rep_whisk_eq_zero (R := R) [] [(-1, i)] hb h0 g
    simp only [strandCross, show ¬((-1 : ℤˣ) = 1) by decide, if_false, if_true, map_mul,
      rep_whisk_gen k α a b _ _ _ _ _ hb, Zgen_unit, Zgen_counit, Zgen_cross, Zgen_lcounit,
      Module.End.mul_apply, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append] at h1
    rw [← (isCellOp_crossF a i i).proj [] [(1, i), (1, i), (-1, i)]]
    simpa [P, ZcrossF_apply, Zsigma_apply] using h1
  have ed : ∀ g : UFam k α R a, ZcrossF a [] i i [(1, i), (1, i), (-1, i)]
      (Zdot a [(-1, i), (-1, i)] i [(1, i), (-1, i)] g) =
      Zdot a [(-1, i), (-1, i)] i [(1, i), (-1, i)]
        (ZcrossF a [] i i [(1, i), (1, i), (-1, i)] g) :=
    fun g => (isCellOp_crossF a i i).exch (isCellOp_dot a i) [] [] [(1, i), (-1, i)] g
  have ec : ∀ g : UFam k α R a, Zlcounit a [(-1, i)] i [(1, i), (-1, i)]
      (Zdot a [(-1, i)] i [(-1, i)] g) =
      Zdot a [(1, i), (-1, i), (-1, i)] i [(-1, i)]
        (Zlcounit a [(-1, i)] i [(1, i), (-1, i)] g) :=
    fun g => (isCellOp_lcounit a i).exch (isCellOp_dot a i) [(-1, i)] [] [(-1, i)] g
  have key : ∀ g : UFam k α R a, ZcrossF a [] i i [(1, i), (1, i), (-1, i)]
      (Zlcounit a [(-1, i)] i [(1, i), (-1, i)] g) = 0 := by
    intro g
    have e := congrArg (ZcrossF a [] i i [(1, i), (1, i), (-1, i)])
      (Zdot_Zcross a [(-1, i), (-1, i)] i [(-1, i)]
        (Zlcounit a [(-1, i)] i [(1, i), (-1, i)] g))
    rw [map_add, ed, hx, map_zero, ← ec, hx, zero_add] at e
    have hP := (isCellOp_lcounit (R := R) a i).proj [(-1, i)] [(1, i), (-1, i)] g
    simp only [List.cons_append, List.nil_append] at hP
    rw [P_cons a (-1, i) [(-1, i)], hP] at e
    exact e.symm
  have e1 : ∀ g : UFam k α R a,
      ZcrossF a [] i i [(1, i)] (Zlunit a [(1, i), (-1, i), (-1, i)] i [] g) =
        Zlunit a [(1, i), (-1, i), (-1, i)] i []
          (ZcrossF a [] i i [(1, i), (1, i), (-1, i)] g) :=
    fun g => (isCellOp_crossF a i i).exch (isCellOp_lunit a i) [] [(1, i)] [] g
  have e2 : ∀ g : UFam k α R a,
      Zlcounit a [(-1, i)] i [] (Zlunit a [(-1, i)] i [] g) =
        Zlunit a [(1, i), (-1, i), (-1, i)] i []
          (Zlcounit a [(-1, i)] i [(1, i), (-1, i)] g) :=
    fun g => (isCellOp_lcounit a i).exch (isCellOp_lunit a i) [(-1, i)] [] [] g
  refine (mem_ideal_iff_wordProj_rep (mul_mem_cells (y := [(-1, i), (-1, i), (1, i)])
    (strandCross_mem_cells a (-1) i [] [(1, i)]) (gen_lcounit_mem_cells a [(-1, i)] i []))).2
      fun f => ?_
  have e : ZcrossF a [] i i [(1, i)] (Zlcounit a [(-1, i)] i [] f) = 0 := by
    have := congrArg (Zlunit a [(1, i), (-1, i), (-1, i)] i [])
      (key (Zlcounit a [] i [(-1, i)] f))
    rw [← e1, ← e2, Zlunit_Zlcounit', map_zero] at this
    rwa [show Zlcounit a [(-1, i)] i [] (P a [] [(-1, i)] f) = Zlcounit a [(-1, i)] i [] f from
      Zlcounit_P a _ _ _ _ _ (by simp) f] at this
  have h2 : rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
      (strandCross k α a (-1) i [] [(1, i)] * gen k α a [(-1, i)] (Gen.lcounit i) []) f =
      ZcrossF a [] i i [(1, i)] (Zlcounit a [(-1, i)] i [] f) := by
    simp [strandCross, rep_gen, Zgen_unit, Zgen_counit, Zgen_cross, Zgen_lcounit, ZcrossF_apply,
      Zsigma_apply]
  rw [h2, e, map_zero]

section
omit hcore hleft
open KLRAlgebra (nilLong nilStair IsNilHecke)

omit i in
/-- The idempotent of a block of two strands absorbs their crossing. -/
theorem blockIdem_two_mul_cross [hcore : HasCoreRel α Q R] (hQ0 : ∀ j, Q j j = 0)
    {a b : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R}
    (f : a ⟶ b) (ε : ℤˣ) (j : I) (u v : List (Letter I))
    (hf : f.1 = u ++ List.replicate 2 (ε, j) ++ v) :
    blockIdem k α a.as ε j 2 u v * strandCross k α a.as ε j u v - strandCross k α a.as ε j u v ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a.as f.1 f.1 := by
  have hN := isNilHecke_block Q hcore.sub f ε j u v 2 (hQ0 j) hf
  have hB : blockIdem k α a.as ε j 2 u v ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) a.as f.1 f.1 := isBlockFamily_blockIdem.mem_of_eq f ε j 2 u v hf
  have hC : strandCross k α a.as ε j u v ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) a.as f.1 f.1 := by
    rw [hf]; simpa [List.replicate_succ] using strandCross_mem_cells a.as ε j u v
  refine cell_eq_cell_iff.1 (show cell f f _ (mul_mem_cells hB hC) = cell f f _ hC from ?_)
  rw [← toEnd_of_mem f (mul_mem_cells hB hC), ← toEnd_of_mem f hC, toEnd_mul f hB hC,
    toEnd_blockIdem_eq_nil f ε j u v 2 hf]
  have hc : toEnd f (strandCross k α a.as ε j u v) = blockCross f ε j u v 2 0 := by
    simp [blockCross]
  rw [hc]
  have e : blockNilCross f ε j u v 2 0 *
      (nilStair (blockDot f ε j u v 2) 2 * nilLong (blockNilCross f ε j u v 2) 2) =
      blockNilCross f ε j u v 2 0 := by
    rw [← mul_assoc]
    exact hN.mul_nilStair_mul_nilLong le_rfl _ fun r hr => by
      obtain rfl : r = 0 := by omega
      exact hN.cross_sq 0 hr
  generalize nilStair (blockDot f ε j u v 2) 2 * nilLong (blockNilCross f ε j u v 2) 2 = W at e ⊢
  unfold blockNilCross at e
  split_ifs at e with hε
  · exact e
  · simpa using e

omit i in
/-- If the crossing of two strands `F_i` is a relation, then their identity is zero. -/
theorem id_eq_zero_of_crossF_mem [hcore : HasCoreRel α Q R] (hQ0 : ∀ j, Q j j = 0) (j : I)
    (lam : X) (h0 : (strandCross k α (wtUp α j lam 2) (-1) j [] [] :
        PreCell k (Letter I) (Gen I X (LeftGen I X))) ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R (wtUp α j lam 2)
        [(-1, j), (-1, j)] [(-1, j), (-1, j)]) :
    𝟙 (Fb α leftReg leftDom leftCod R j lam 2) = 0 := by
  set f := Fb α leftReg leftDom leftCod R j lam 2
  have hf : f.1 = [] ++ List.replicate 2 (-1, j) ++ [] := Fb_val' ..
  have hN := isNilHecke_block Q hcore.sub f (-1) j [] [] 2 (hQ0 j) hf
  have hT : blockNilCross f (-1) j [] [] 2 0 = 0 := by
    have h1 : blockCross f (-1) j [] [] 2 0 = 0 :=
      toEnd_eq_zero_of_mem f (by rw [hf]; simpa [List.replicate_succ] using h0)
    simp [blockNilCross, h1]
  have h1 := hN.dot_cross_lo 0 (by omega)
  rw [hT, mul_zero, zero_mul, zero_add] at h1
  exact h1.symm

end

end

namespace SlTwoModel

open CategoryTheory Bicategory

noncomputable section

variable (r : ℚˣ)

/-- The relations of the 2-category of `sl₂` with the bubble parameter `r`. -/
abbrev rel : ℤ → List (Letter (Fin 1)) → List (Letter (Fin 1)) →
    Set (PreCell ℚ (Letter (Fin 1)) (Gen (Fin 1) ℤ (LeftGen (Fin 1) ℤ))) :=
  fun lam x y => coreRel ℚ root zeroQ lam x y ∪ extendedRel ℚ root coroot (fun _ _ => r) lam x y

/-- At the weight `1` the idempotent of `F F`, their crossing and the cap next to it are no
relation. -/
theorem cap_one_zero_notMem :
    blockIdem ℚ root 1 (-1) 0 2 [] [(1, 0)] *
        (strandCross ℚ root 1 (-1) 0 [] [(1, 0)] * gen ℚ root 1 [(-1, 0)] (Gen.lcounit 0) []) ∉
      ideal ℚ (act root) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) (rel r) 1
        [(-1, 0), (-1, 0), (1, 0)] [(-1, 0)] := by
  intro h0
  have : HasCoreRel root zeroQ (rel r) := ⟨fun _ _ _ => Set.subset_union_left⟩
  have : HasLeftRel root coroot zeroQ (fun _ _ => r) (rel r) :=
    ⟨fun _ _ _ => Set.subset_union_right⟩
  let f : (PresentedBicategory.mk 1 : U ℚ root coroot zeroQ (fun _ _ => r)) ⟶
      PresentedBicategory.mk (-1) :=
    homMk [(-1, 0), (-1, 0), (1, 0)] (by simp [act, root])
  have hB := blockIdem_two_mul_cross (R := rel r) (Q := zeroQ) (fun _ => rfl) f (-1) 0 []
    [(1, 0)] rfl
  have hg := gen_lcounit_mem_cells (k := ℚ) (α := root) (1 : ℤ) [(-1, (0 : Fin 1))] 0 []
  have h1 := sub_mem h0 (mul_mem_ideal_of_mem_cells hB hg)
  rw [← mul_assoc, ← sub_mul, sub_sub_cancel] at h1
  have h2 := crossF_mem_of_crossF_lcap (R := rel r) 0 (a := 3) (by simp [act, root]) h1
  exact id_ne_zero r _ (id_eq_zero_of_crossF_mem (R := rel r) (Q := zeroQ) (fun _ => rfl) 0 (-1)
    (by rw [show wtUp root (0 : Fin 1) (-1) 2 = 3 by simp [wtUp_eq, root]]; exact h2))

/-- At the weight `0` the idempotents of `F F` and of `E E`, their crossings and the cap between
them are no relation. -/
theorem cap_one_one_notMem :
    blockIdem ℚ root 0 (-1) 0 2 [] [(1, 0), (1, 0)] *
        blockIdem ℚ root 0 1 0 2 [(-1, 0), (-1, 0)] [] *
        (strandCross ℚ root 0 (-1) 0 [] [(1, 0), (1, 0)] *
          strandCross ℚ root 0 1 0 [(-1, 0), (-1, 0)] [] *
          gen ℚ root 0 [(-1, 0)] (Gen.lcounit 0) [(1, 0)]) ∉
      ideal ℚ (act root) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) (rel r) 0
        [(-1, 0), (-1, 0), (1, 0), (1, 0)] [(-1, 0), (1, 0)] := by
  intro h0
  have : HasCoreRel root zeroQ (rel r) := ⟨fun _ _ _ => Set.subset_union_left⟩
  have : HasLeftRel root coroot zeroQ (fun _ _ => r) (rel r) :=
    ⟨fun _ _ _ => Set.subset_union_right⟩
  let f : (PresentedBicategory.mk 0 : U ℚ root coroot zeroQ (fun _ _ => r)) ⟶
      PresentedBicategory.mk 0 :=
    homMk [(-1, 0), (-1, 0), (1, 0), (1, 0)] (by simp [act, root])
  set B₁ : PreCell ℚ (Letter (Fin 1)) (Gen (Fin 1) ℤ (LeftGen (Fin 1) ℤ)) :=
    blockIdem ℚ root 0 (-1) 0 2 [] [(1, 0), (1, 0)] with hB₁
  set B₂ : PreCell ℚ (Letter (Fin 1)) (Gen (Fin 1) ℤ (LeftGen (Fin 1) ℤ)) :=
    blockIdem ℚ root 0 1 0 2 [(-1, 0), (-1, 0)] [] with hB₂
  set C₁ : PreCell ℚ (Letter (Fin 1)) (Gen (Fin 1) ℤ (LeftGen (Fin 1) ℤ)) :=
    strandCross ℚ root 0 (-1) 0 [] [(1, 0), (1, 0)] with hC₁
  set C₂ : PreCell ℚ (Letter (Fin 1)) (Gen (Fin 1) ℤ (LeftGen (Fin 1) ℤ)) :=
    strandCross ℚ root 0 1 0 [(-1, 0), (-1, 0)] [] with hC₂
  have a₁ := blockIdem_two_mul_cross (R := rel r) (Q := zeroQ) (fun _ => rfl) f (-1) 0 []
    [(1, 0), (1, 0)] rfl
  have a₂ := blockIdem_two_mul_cross (R := rel r) (Q := zeroQ) (fun _ => rfl) f 1 0
    [(-1, 0), (-1, 0)] [] rfl
  have m₁ : B₁ ∈ cells ℚ (act root) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) 0
      f.1 f.1 := isBlockFamily_blockIdem.mem_of_eq f (-1) 0 2 [] [(1, 0), (1, 0)] rfl
  have n₁ : C₁ ∈ cells ℚ (act root) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) 0
      f.1 f.1 := strandCross_mem_cells 0 (-1) 0 [] [(1, 0), (1, 0)]
  have n₂ : C₂ ∈ cells ℚ (act root) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) 0
      f.1 f.1 := strandCross_mem_cells 0 1 0 [(-1, 0), (-1, 0)] []
  have hg := gen_lcounit_mem_cells (k := ℚ) (α := root) (0 : ℤ) [(-1, (0 : Fin 1))] 0 [(1, 0)]
  have hcm := comm_mem_ideal (R := rel r) (lam := (0 : ℤ)) (p := [(-1, (0 : Fin 1)), (-1, 0)])
    (x := [(1, (0 : Fin 1)), (1, 0)]) (blockIdem_mem_cells (k := ℚ) (α := root)
      (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) 0 1 0 2 [] [])
    (strandCross_mem_cells (k := ℚ) (α := root) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) _ (-1) 0 [] [])
  rw [whisk_strandCross, whisk_blockIdem (lam := (0 : ℤ)) (mu := (0 : ℤ)) 1 0 2
    [(-1, (0 : Fin 1)), (-1, 0)] [] [] [] rfl] at hcm
  simp only [List.nil_append, List.append_nil] at hcm
  rw [← hC₁, ← hB₂] at hcm
  -- the idempotents are absorbed by the crossings
  have e : B₁ * B₂ * (C₁ * C₂) - C₁ * C₂ ∈ ideal ℚ (act root) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) (rel r) 0 f.1 f.1 := by
    have key := sub_mem (add_mem (mul_mem_ideal_of_mem_cells' (mul_mem_cells m₁ n₁) a₂)
      (mul_mem_ideal_of_mem_cells a₁ n₂))
      (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' m₁ hcm) n₂)
    convert key using 1
    simp only [hB₁, hB₂, hC₁, hC₂]
    noncomm_ring
  have h1 := sub_mem h0 (mul_mem_ideal_of_mem_cells e hg)
  rw [← mul_assoc, ← sub_mul, sub_sub_cancel] at h1
  have h2 := crossF_lcap_mem_of_crosses_lcap (R := rel r) (Q := zeroQ) 0 (a := 2)
    (by simp [act, root]) h1
  have h3 := crossF_mem_of_crossF_lcap (R := rel r) 0 (a := 4) (by simp [act, root]) h2
  exact id_ne_zero r _ (id_eq_zero_of_crossF_mem (R := rel r) (Q := zeroQ) (fun _ => rfl) 0 0
    (by rw [show wtUp root (0 : Fin 1) 0 2 = 4 by simp [wtUp_eq, root]]; exact h3))

end

end SlTwoModel

end FoamCat
