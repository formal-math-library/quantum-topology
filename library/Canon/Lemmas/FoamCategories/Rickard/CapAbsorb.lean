/-
The cap between two blocks of crossed strands.
-/
import Canon.Lemmas.FoamCategories.Rickard.MiddleCap
import Canon.Lemmas.FoamCategories.Rickard.SplitChains

/-!
# The cap between two blocks of crossed strands

The crossing of all the strands of a block is the same read from either end of the block
(`KLRAlgebra.IsNilHecke.nilLong_rev`).  After the crossings of two blocks and the cap between them,
the staircases and the crossings of the smaller blocks can be left out
(`FoamCat.wordLong_midCap_absorb`).
-/

universe u v w

open CategoryTheory PresentedBicategory KacMoody

namespace KLRAlgebra.IsNilHecke

/-- The longest crossing of `n` strands is the same when the strands are counted from the other
end. -/
theorem nilLong_rev {A : Type*} [Ring A] {X T : ℕ → A} {n : ℕ} (h : IsNilHecke X T n) :
    nilLong (fun r => T (n - 2 - r)) n = nilLong T n := by
  induction n generalizing X T with
  | zero => rfl
  | succ n ih =>
    have h1 : nilCyc (fun r => T (n + 1 - 2 - r)) n = nilCycUp T n := by
      have h2 : ∀ j, nilCycUp T j = ((List.range j).map T).prod := fun j => by
        induction j with
        | zero => simp [nilCycUp]
        | succ j ih => rw [nilCycUp_succ, ih, List.range_succ, List.map_append, List.prod_append,
            List.map_singleton, List.prod_singleton]
      rw [nilCyc_eq_prod, h2]
      refine congrArg List.prod (List.map_congr_left fun r hr => congrArg T ?_)
      have := List.mem_range.1 hr
      omega
    have h3 := ih (h.shift 1 (m := n) (by omega))
    simp only [Nat.add_comm 1] at h3
    rw [nilLong_succ, h1, h.nilLong_succ_eq_shift_mul_nilCycUp le_rfl, ← h3]
    exact congrArg (· * _) (nilLong_congr fun r hr => congrArg T (by omega))

end KLRAlgebra.IsNilHecke

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ} {ε : ℤˣ} {i : I}

/-- After the crossings of two blocks and the cap between them, the staircases and the crossings of
the smaller blocks can be left out. -/
theorem long_cap_stair_long {R : X → List (Letter I) → List (Letter I) →
      Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))} [HasCoreRel α Q R] (hQ0 : Q i i = 0)
    {a b : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R}
    {f f' : a ⟶ b} {p q : ℕ}
    (hf : f.1 = List.replicate (p + 1) (ε, i) ++ List.replicate (q + 1) (-ε, i))
    (hf' : f'.1 = List.replicate p (ε, i) ++ List.replicate q (-ε, i))
    (hg : gen k α a.as (List.replicate p (ε, i)) (capGen ε i) (List.replicate q (-ε, i)) ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a.as f.1 f'.1) :
    (toEnd f (signedLong k α a.as ε i (p + 1) [] (List.replicate (q + 1) (-ε, i)) *
        signedLong k α a.as (-ε) i (q + 1) (List.replicate (p + 1) (ε, i)) []) : f ⟶ f) ≫
      cell f f' _ hg ≫
      (toEnd f' (stairDots k α a.as ε i p [] (List.replicate q (-ε, i)) *
        stairDots k α a.as (-ε) i q (List.replicate p (ε, i)) []) : f' ⟶ f') ≫
      (toEnd f' (signedLong k α a.as ε i p [] (List.replicate q (-ε, i)) *
        signedLong k α a.as (-ε) i q (List.replicate p (ε, i)) []) : f' ⟶ f') =
    (toEnd f (signedLong k α a.as ε i (p + 1) [] (List.replicate (q + 1) (-ε, i)) *
        signedLong k α a.as (-ε) i (q + 1) (List.replicate (p + 1) (ε, i)) []) : f ⟶ f) ≫
      cell f f' _ hg := by
  have hL := isBlockFamily_signedLong (I := I) (k := k) (α := α)
  have hS := isBlockFamily_stairDots (I := I) (k := k) (α := α)
  have hpair : f.1 = List.replicate p (ε, i) ++ [(ε, i), (-ε, i)] ++
      List.replicate q (-ε, i) := by rw [hf, replicate_pair]
  have hl : f'.1 = [] ++ List.replicate p (ε, i) ++ List.replicate q (-ε, i) := hf'
  have hr : f'.1 = List.replicate p (ε, i) ++ List.replicate q (-ε, i) ++ [] := by
    rw [hf', List.append_nil]
  have hmove := toEnd_blocks_comp_gen (R := R) (hS.mul hL) (hS.mul hL) (g := capGen ε i)
    (fun lam u v => gen_capGen_mem_cells lam ε i u v) (fun μ => wordAct_pair (α := α) ε i μ)
    ε (-ε) i p q (f := f) (f' := f') hpair (by rw [hf', List.append_nil]) hg
  simp only [List.nil_append, List.append_nil] at hmove
  have key : toEnd f' (signedLong k α a.as ε i p [] (List.replicate q (-ε, i)) *
          signedLong k α a.as (-ε) i q (List.replicate p (ε, i)) []) *
        toEnd f' (stairDots k α a.as ε i p [] (List.replicate q (-ε, i)) *
          stairDots k α a.as (-ε) i q (List.replicate p (ε, i)) []) =
      toEnd f' (stairDots k α a.as ε i p [] (List.replicate q (-ε, i)) *
          signedLong k α a.as ε i p [] (List.replicate q (-ε, i)) *
        (stairDots k α a.as (-ε) i q (List.replicate p (ε, i)) [] *
          signedLong k α a.as (-ε) i q (List.replicate p (ε, i)) [])) := by
    rw [toEnd_two_blocks hL hL f' hf', toEnd_two_blocks hS hS f' hf',
      toEnd_two_blocks (hS.mul hL) (hS.mul hL) f' hf',
      toEnd_mul f' (hS.mem_of_eq f' ε i _ [] _ hl) (hL.mem_of_eq f' ε i _ [] _ hl),
      toEnd_mul f' (hS.mem_of_eq f' (-ε) i _ _ [] hr) (hL.mem_of_eq f' (-ε) i _ _ [] hr),
      ((isLeftPart_block f' ε i p _ hL).commute hf'
        (isRightPart_block f' (-ε) i q _ hS)).mul_mul_mul_comm]
  rw [← End.mul_def (toEnd f' _), key, ← hmove, ← Category.assoc, ← End.mul_def,
    long_absorb_blocks hQ0 f hpair]

variable {lam mu : X} {a b : ℕ}

omit [AddCommGroup X] in
/-- The diagram of two blocks is the product of the diagrams of the blocks. -/
theorem seqOf_twoBlock (A : X → ℤˣ → I → ℕ → List (Letter I) → List (Letter I) →
    PreCell k (Letter I) (Gen I X (LeftGen I X))) :
    seqOf A lam (twoBlock ε i a b) [] = A lam ε i a [] (List.replicate b (-ε, i)) *
      A lam (-ε) i b (List.replicate a (ε, i)) [] := by
  simp [seqOf, twoBlock, plainWord]

/-- The crossings of two blocks and the cap between them absorb the staircases and the crossings of
the smaller blocks. -/
theorem wordLong_midCap_absorb [Fact (IsBubbleCompatible α h Q c)] (hQ0 : ∀ i, Q i i = 0)
    (hw' : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i (a + 1) (b + 1)) = mu)
    (hw : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i a b) = mu) :
    wordLong (k := k) (h := h) (Q := Q) (c := c) _ hw' ≫ midCap hw' hw ≫ wordStair _ hw ≫
        wordLong _ hw = wordLong _ hw' ≫ midCap hw' hw := by
  have hg : gen k α lam (List.replicate a (ε, i)) (capGen ε i) (List.replicate b (-ε, i)) ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        (plainWord (twoBlock ε i (a + 1) (b + 1))) (plainWord (twoBlock ε i a b)) := by
    simpa only [plainWord_twoBlock, List.append_nil, replicate_pair] using
      gen_capGen_mem_cells (k := k) (α := α) lam ε i (List.replicate a (ε, i))
        (List.replicate b (-ε, i))
  have key := long_cap_stair_long (R := relU α h Q c) (hQ0 i)
    (f := divHom (twoBlock ε i (a + 1) (b + 1)) lam mu hw')
    (f' := divHom (twoBlock ε i a b) lam mu hw) (plainWord_twoBlock ..) (plainWord_twoBlock ..) hg
  have hL : ∀ w, seqOf (signedLong k α) lam w [] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) lam (plainWord w) (plainWord w) :=
    fun w => isBlockFamily_signedLong.seqOf_mem_cells lam w []
  have hS : ∀ w, seqOf (stairDots k α) lam w [] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) lam (plainWord w) (plainWord w) :=
    fun w => isBlockFamily_stairDots.seqOf_mem_cells lam w []
  simp only [as_mk, ← seqOf_twoBlock] at key
  rw [toEnd_of_mem (divHom _ lam mu hw') (hL _), toEnd_of_mem (divHom _ lam mu hw) (hS _),
    toEnd_of_mem (divHom _ lam mu hw) (hL _)] at key
  let κ : U.word k α h Q c _ lam mu hw' ⟶ U.word k α h Q c _ lam mu hw := cell _ _ _ (id hg)
  have h1 : midCap hw' hw =
      (capScale c ε i (wordAct (act α) (List.replicate b (-ε, i)) lam) : k) • κ := by
    unfold midCap
    exact cell_smul _ _
  have h2 : wordLong _ hw' ≫ κ ≫ wordStair _ hw ≫ wordLong _ hw = wordLong _ hw' ≫ κ := key
  rw [h1, Linear.smul_comp, Linear.comp_smul, h2, Linear.comp_smul]

end FoamCat
