/-
The complex of a corner sum reduced to its glued states.
-/
import Canon.Lemmas.Grid.ConnectedSum.CellMatrix
import Canon.Lemmas.Grid.ConnectedSum.CornerSum
import Canon.Lemmas.Grid.Torsion.BlockSumComplex
import Canon.Lemmas.GridConcordance.Symmetry.Presentation
import Canon.Lemmas.Homology.TriangularElimination
import Mathlib.Algebra.MonoidAlgebra.Support

/-!
# The reduction to glued states

For a corner sum of a knot the states that are not glued are matched in pairs by the exchanges
inside the strip.  Eliminating the pairs from the matrix of empty rectangles leaves a matrix on
the glued states with the same square, whose entries are two-chains of index one that are
non-negative off the strip, and an intertwiner with entries of index zero.

## Main definitions

* `Grid.Diagram.IsStripChain`: the condition on the two-chains.

## Main results

* `Grid.stripPartner_glue`: the strip state is the partner of the block state.
* `Grid.Diagram.IsCornerSum.exists_reduction`.

This file contains lemmas and auxiliary definitions for them only.
-/

open Fin Finset Grid.Diagram

namespace Grid

variable {o k : ℕ} [NeZero k]

/-- The last corner line is the last line. -/
theorem cornerLine_zero_eq : (cornerLine (0 : Fin k) : Fin (o + 1 + k)) = blockTop o k :=
  Fin.ext (by rw [val_cornerLine, if_pos rfl, val_blockTop])

/-- The glued states are the block states and their partners. -/
theorem exists_eq_glue_false {u : Equiv.Perm (Fin (o + 1 + k))} (hu : IsBlockState u) :
    ∃ x y, u = glue false x y := by
  obtain ⟨x, y, rfl⟩ := exists_eq_blockPerm hu
  refine ⟨x, finRotate k * y * (finRotate k).symm, ?_⟩
  rw [glue, if_neg (Bool.false_ne_true)]
  congr 1
  ext i : 1
  simp [lineConj]

/-- A glued block state is a block state. -/
theorem isBlockState_glue_false (x : Equiv.Perm (Fin (o + 1))) (y : Equiv.Perm (Fin k)) :
    IsBlockState (glue false x y) := by
  rw [glue, if_neg (Bool.false_ne_true)]
  exact isBlockState_blockPerm _ _

/-- The partner of a block state is the strip state. -/
theorem stripPartner_glue (x : Equiv.Perm (Fin (o + 1))) (y : Equiv.Perm (Fin k)) :
    stripPartner (glue false x y) = glue true x y := by
  have hk : k ≠ 0 := NeZero.ne k
  obtain ⟨ha, hb, hpos, -⟩ := lastTwo_spec hk (glue false x y)
  have hlines : ∀ c ∈ stripLines (glue false x y),
      c = castAdd k (x.symm 0) ∨ c = cornerLine (0 : Fin k) := by
    intro c hc
    obtain ⟨hc, hr⟩ := mem_stripLines.1 hc
    rcases hc with hc | hc
    · left
      obtain ⟨i, rfl⟩ : ∃ i, c = castAdd k i := ⟨⟨c, by omega⟩, rfl⟩
      rw [glue_castAdd] at hr
      simp only [Bool.false_eq_true, false_and, if_false, IsStripRow, val_castAdd] at hr
      have := (x i).isLt
      rw [show i = x.symm 0 from (Equiv.eq_symm_apply x).2 (Fin.ext (by rw [Fin.val_zero]; omega))]
    · exact Or.inr (hc.trans cornerLine_zero_eq.symm)
  have hswap : Equiv.swap (lastTwo (stripLines (glue false x y))).1
      (lastTwo (stripLines (glue false x y))).2 =
      Equiv.swap (castAdd k (x.symm 0)) (cornerLine (0 : Fin k)) := by
    rcases hlines _ ha with h1 | h1 <;> rcases hlines _ hb with h2 | h2
    · rw [h1, h2] at hpos; exact absurd hpos (lt_irrefl _)
    · rw [h1, h2]
    · rw [h1, h2, Equiv.swap_comm]
    · rw [h1, h2] at hpos; exact absurd hpos (lt_irrefl _)
  rw [stripPartner, hswap]
  simp [glue]

/-- The state is glued. -/
def IsGlued (u : Equiv.Perm (Fin (o + 1 + k))) : Prop :=
  ∃ σ x y, u = glue σ x y

/-- A state is glued if it or its partner is a block state. -/
theorem isGlued_iff (u : Equiv.Perm (Fin (o + 1 + k))) :
    IsGlued u ↔ IsBlockState u ∨ IsBlockState (stripPartner u) := by
  have hk : k ≠ 0 := NeZero.ne k
  constructor
  · rintro ⟨σ, x, y, rfl⟩
    cases σ
    · exact Or.inl (isBlockState_glue_false x y)
    · refine Or.inr ?_
      rw [← stripPartner_glue, stripPartner_stripPartner hk]
      exact isBlockState_glue_false x y
  · rintro (h | h)
    · exact ⟨false, exists_eq_glue_false h⟩
    · obtain ⟨x, y, hxy⟩ := exists_eq_glue_false h
      refine ⟨true, x, y, ?_⟩
      rw [← stripPartner_glue, ← hxy, stripPartner_stripPartner hk]

namespace Diagram

/-- A two-chain from `v` to `u` of index `ε` that is non-negative off the strip and at the square
where the last lines meet. -/
def IsStripChain (G : Diagram (o + 1 + k)) (ε : ℤ) (v u : Equiv.Perm (Fin (o + 1 + k)))
    (D : Fin (o + 1 + k) × Fin (o + 1 + k) → ℤ) : Prop :=
  JoinsStates v u D ∧ (∀ c r, ¬ IsStripCell c r ∨ (c, r) = doubleCell o k → 0 ≤ D (c, r)) ∧
    G.maslov v - G.maslov u + 2 * ∑ i, D (i, G.O i) = ε

variable {G : Diagram (o + 1 + k)} {G₁ : Diagram (o + 1)} {G₂ : Diagram k}
  (hG : G.IsCornerSum G₁ G₂)
include hG

/-- A corner sum with the decorations exchanged is an insertion. -/
theorem IsCornerSum.isInsertion : (GridConcordance.swapMarks G).IsInsertion where
  k_ne_zero := NeZero.ne k
  X_corner := by
    show G.O _ = _
    rw [hG.O_castAdd, hG.O_last]
  X_top := by
    show G.O _ = _
    rw [← cornerLine_zero_eq, hG.O_cornerLine, hG.O_zero]
  O_le c hc := by
    obtain ⟨i, rfl⟩ : ∃ i, c = castAdd k i := ⟨⟨c, by omega⟩, rfl⟩
    show (G.X _ : ℕ) ≤ o
    rw [hG.X_castAdd, if_neg (fun e => by rw [e] at hc; simp at hc), val_castAdd]
    exact Nat.lt_succ_iff.1 (G₁.X i).isLt
  X_le c hc := by
    obtain ⟨i, rfl⟩ : ∃ i, c = castAdd k i := ⟨⟨c, by omega⟩, rfl⟩
    show (G.O _ : ℕ) ≤ o
    rw [hG.O_castAdd, val_castAdd]
    exact Nat.lt_succ_iff.1 (G₁.O i).isLt
  O_top := by
    show (G.X _ : ℕ) ≤ o
    rw [← cornerLine_zero_eq, hG.X_cornerLine, if_pos rfl, val_castAdd]
    exact Nat.lt_succ_iff.1 (G₁.X _).isLt

/-- **The reduction.** -/
theorem IsCornerSum.exists_reduction (hknot : ∀ i j, G.comp i = G.comp j) :
    ∃ I J : Matrix (Equiv.Perm (Fin (o + 1 + k))) (Equiv.Perm (Fin (o + 1 + k)))
        (CellRing (o + 1 + k)),
      (∀ v, IsGlued v → I v v = 1) ∧
      (∀ v u, I v u ≠ 0 → IsGlued v ∧ (u = v ∨ ¬ IsGlued u)) ∧
      (∀ v u, J v u ≠ 0 → IsGlued v ∧ IsGlued u) ∧
      I * cellMatrix (o + 1 + k) = J * I ∧
      (∀ v u, IsGlued v → IsGlued u →
        (J * J) v u = if v = u then annulusSum (o + 1 + k) else 0) ∧
      (∀ v u, ∀ D ∈ (I v u).coeff.support, G.IsStripChain 0 v u D) ∧
      ∀ v u, ∀ D ∈ (J v u).coeff.support, G.IsStripChain 1 v u D := by
  classical
  set H := GridConcordance.swapMarks G
  have hH : H.IsInsertion := hG.isInsertion
  have hk : k ≠ 0 := NeZero.ne k
  obtain ⟨w, hw⟩ := hH.exists_isStripWeight fun i j => by
    rw [show H.next = G.next⁻¹ by simp [H, GridConcordance.swapMarks, next, mul_inv_rev],
      Equiv.Perm.sameCycle_inv]
    exact G.comp_eq_comp_iff.1 (hknot i j)
  let p : Equiv.Perm (Fin (o + 1 + k)) → Equiv.Perm (Fin (o + 1 + k)) := stripPartner
  let low : Equiv.Perm (Fin (o + 1 + k)) → Prop := fun x => IsLower x ∧ ¬ IsBlockState x
  -- the matched rectangle
  have hmatch : ∀ x, low x → ∃ r : EmptyRectB (o + 1 + k), r.src = x ∧ r.tgt = p x ∧
      (∀ c q, r.rect.chain (c, q) ≠ 0 → IsStripCell c q ∧ (c, q) ≠ doubleCell o k) ∧
      ∀ i, r.rect.chain (i, G.O i) = 0 := by
    intro x hx
    obtain ⟨hab, hempty, hcell⟩ := rect_of_isLower hk hx.1
    have htop := (hH.inArc_blockTop_iff hx.1).not.2 hx.2
    refine ⟨EmptyRectB.ofCols x _ _ hab hempty, rfl, rfl, fun c q h => ?_, fun i => ?_⟩
    · erw [EmptyRectB.chain_ofCols] at h
      obtain ⟨h1, h2⟩ := (ite_ne_right_iff.1 h).1
      refine ⟨hcell c q h1 h2, fun e => htop ?_⟩
      simp only [doubleCell, Prod.mk.injEq, cornerLine_zero_eq] at e
      rw [e.1] at h1
      rw [e.2] at h2
      exact ⟨h1, h2⟩
    · erw [EmptyRectB.chain_ofCols]
      refine if_neg fun h => htop ?_
      have hi : i = blockTop o k := hH.eq_blockTop_of_isStripCell (hcell i _ h.1 h.2)
      rw [hi, show G.O (blockTop o k) = blockTop o k from hH.X_top] at h
      exact h
  let e : Equiv.Perm (Fin (o + 1 + k)) → CellRing (o + 1 + k) := fun x =>
    if h : low x then AddMonoidAlgebra.single (-(hmatch x h).choose.rect.chain) 1 else 0
  let key : Equiv.Perm (Fin (o + 1 + k)) → ℤ ×ₗ (ℤ ×ₗ ℤ) := fun x =>
    toLex (-G.maslov x, blockRank w x)
  have hkl : ∀ x, low x → ¬ IsGlued x := fun x hx h =>
    ((isGlued_iff x).1 h).elim hx.2 fun h' => hH.not_isBlockState_stripPartner hx.1 h'
  have hkp : ∀ x, low x → ¬ IsGlued (p x) := fun x hx h => by
    rcases (isGlued_iff _).1 h with h' | h'
    · exact hH.not_isBlockState_stripPartner hx.1 h'
    · rw [stripPartner_stripPartner hk] at h'
      exact hx.2 h'
  -- rectangles into a partner come from above
  have hrect : ∀ x x', low x → low x' → ∀ r : EmptyRectB (o + 1 + k), r.src = x' → r.tgt = p x →
      (x' = x ∧ r.rect.left = (lastTwo (stripLines x)).1 ∧
        r.rect.right = (lastTwo (stripLines x)).2) ∨ key x < key x' := by
    intro x x' hx hx' r hs ht
    obtain ⟨r₀, hs₀, ht₀, -, hO₀⟩ := hmatch x hx
    have hM := G.maslov_src r
    have hM₀ := G.maslov_src r₀
    rw [hs, ht] at hM
    rw [hs₀, ht₀] at hM₀
    simp only [hO₀, Finset.sum_const_zero] at hM₀
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin (o + 1 + k))), 0 ≤ r.rect.chain (i, G.O i) :=
      fun i _ => by unfold RectB.chain; split_ifs <;> norm_num
    rcases (Finset.sum_nonneg hnn).lt_or_eq with hpos | hzero
    · exact Or.inr (Prod.Lex.toLex_lt_toLex.2 (Or.inl (by omega)))
    · have hfree := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hzero.symm
      have hpx : r.tgt = x' * Equiv.swap r.rect.left r.rect.right := by rw [r.tgt_eq, hs]
      rw [ht] at hpx
      have hv : rectVec H.X x' r.rect.left r.rect.right =
          coneVec x' (x' * Equiv.swap r.rect.left r.rect.right) := by
        rw [coneVec, if_neg fun h => hx'.2 h.1, rectVec_eq_zero_iff]
        intro i hi
        have h1 := hfree i (Finset.mem_univ i)
        rw [RectB.chain, if_pos] at h1
        · exact one_ne_zero h1
        · refine ⟨hi.1, ?_⟩
          rw [r.bottom_eq, r.top_eq, hs]
          exact hi.2
      have hnb : ¬ IsBlockState (x' * Equiv.swap r.rect.left r.rect.right) := by
        rw [← hpx]; exact hH.not_isBlockState_stripPartner hx.1
      rcases hH.blockRank_lt hw r.rect.left_ne_right (Or.inr hnb) hv with ⟨-, h⟩ | h
      · left
        have hxx : x' = x := by
          have h1 : stripPartner x' = p x := by rw [hpx, stripPartner, ← h]
          exact (stripPartner_stripPartner hk x').symm.trans
            ((congrArg stripPartner h1).trans (stripPartner_stripPartner hk x))
        exact ⟨hxx, by rw [← hxx, ← h], by rw [← hxx, ← h]⟩
      · right
        rw [← hpx, (hH.matched_spec hw hx.1).1] at h
        exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨by omega, h⟩)
  have he : ∀ x, low x → e x * cellMatrix (o + 1 + k) x (p x) = 1 := by
    intro x hx
    obtain ⟨hs₀, ht₀, -⟩ := (hmatch x hx).choose_spec
    set r₀ := (hmatch x hx).choose with hr₀
    rw [show e x = AddMonoidAlgebra.single (-r₀.rect.chain) 1 from dif_pos hx, cellMatrix,
      Matrix.of_apply, Finset.sum_eq_single r₀]
    · rw [if_pos ht₀, AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul]
      rfl
    · intro r hr hne
      refine if_neg fun ht => hne ?_
      have hs := (Finset.mem_filter.1 hr).2
      rcases hrect x x hx hx r hs ht with ⟨-, h1, h2⟩ | h
      · rcases hrect x x hx hx r₀ hs₀ ht₀ with ⟨-, h3, h4⟩ | h'
        · exact EmptyRectB.ext_cols (hs.trans hs₀.symm) (h1.trans h3.symm) (h2.trans h4.symm)
        · exact absurd h' (lt_irrefl _)
      · exact absurd h (lt_irrefl _)
    · exact fun h => absurd (by simp [hs₀]) h
  have hlt : ∀ x x', low x → low x' → x' ≠ x → cellMatrix (o + 1 + k) x' (p x) ≠ 0 →
      key x < key x' := by
    intro x x' hx hx' hne h
    obtain ⟨D, hD⟩ := Finsupp.support_nonempty_iff.2 fun h0 =>
      h (AddMonoidAlgebra.coeff_injective h0)
    obtain ⟨r, hs, ht, -⟩ := exists_of_mem_support_cellMatrix hD
    exact (hrect x x' hx hx' r hs ht).resolve_left fun h' => hne h'.1
  let T : ℤ → Equiv.Perm (Fin (o + 1 + k)) → Equiv.Perm (Fin (o + 1 + k)) →
      AddSubgroup (CellRing (o + 1 + k)) := fun ε v u =>
    (AddMonoidAlgebra.supported (ZMod 2) (ZMod 2) {D | G.IsStripChain ε v u D}).toAddSubgroup
  have hT : ∀ ε v u (f : CellRing (o + 1 + k)), f ∈ T ε v u ↔
      ∀ D ∈ f.coeff.support, G.IsStripChain ε v u D := fun ε v u f => Iff.rfl
  obtain ⟨I, J, hI1, hI, hJ, hIJ, hJJ, hIT, hJT⟩ :=
    Matrix.exists_triangular_elimination (cellMatrix (o + 1 + k)) IsGlued low p key e
      (fun x => by
        by_cases hx : IsGlued x
        · exact Or.inl hx
        · rw [isGlued_iff, not_or] at hx
          by_cases hl : IsLower x
          · exact Or.inr (Or.inl ⟨hl, hx.1⟩)
          · exact Or.inr (Or.inr ⟨stripPartner x, ⟨(isLower_stripPartner hk x).2 hl, hx.2⟩,
              stripPartner_stripPartner hk x⟩))
      hkl hkp (fun x hx h => (isLower_stripPartner hk x).1 h.1 hx.1) he hlt T
      (fun x _ => by
        rw [hT]
        intro D hD
        rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at hD
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hD)]
        exact ⟨JoinsStates.zero x, fun c r _ => le_rfl, by simp⟩)
      (fun a b x y z f hf g hg => by
        rw [hT] at hf hg ⊢
        intro D hD
        obtain ⟨D₁, h1, D₂, h2, rfl⟩ :=
          Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset f g hD)
        obtain ⟨j1, p1, i1⟩ := hf D₁ h1
        obtain ⟨j2, p2, i2⟩ := hg D₂ h2
        refine ⟨j1.add j2, fun c r hc => add_nonneg (p1 c r hc) (p2 c r hc), ?_⟩
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        linarith)
      (fun x y => by
        rw [hT]
        intro D hD
        obtain ⟨r, rfl, rfl, rfl⟩ := exists_of_mem_support_cellMatrix hD
        refine ⟨JoinsStates.rect r, fun c q _ => ?_, by linarith [G.maslov_src r]⟩
        unfold RectB.chain
        split_ifs <;> norm_num)
      (fun x hx => by
        rw [hT]
        intro D hD
        obtain ⟨hs₀, ht₀, hstrip, hO⟩ := (hmatch x hx).choose_spec
        set r₀ := (hmatch x hx).choose with hr₀
        rw [show e x = AddMonoidAlgebra.single (-r₀.rect.chain) 1 from dif_pos hx,
          AddMonoidAlgebra.coeff_single] at hD
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hD)]
        have hj := (JoinsStates.rect r₀).neg
        rw [hs₀, ht₀] at hj
        refine ⟨hj, fun c q hc => ?_, ?_⟩
        · by_contra h
          have h' := hstrip c q fun e0 => h (by simp [e0])
          exact hc.elim (fun h1 => h1 h'.1) h'.2
        · have hM := G.maslov_src r₀
          simp only [hs₀, ht₀, hO, Finset.sum_const_zero] at hM
          simp only [Pi.neg_apply, hO, neg_zero, Finset.sum_const_zero]
          linarith)
      cellMatrix_mul_self
  refine ⟨I, J, hI1, fun v u h => ?_, hJ, hIJ, fun v u hv hu => ?_,
    fun v u => (hT 0 v u _).1 (hIT v u), fun v u => (hT 1 v u _).1 (hJT v u)⟩
  · obtain ⟨hv, h' | h'⟩ := hI v u h
    · exact ⟨hv, Or.inl h'⟩
    · exact ⟨hv, Or.inr (hkl u h')⟩
  · rw [hJJ v u hv hu, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp

end Diagram

end Grid
