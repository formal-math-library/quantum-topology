/-
The stabilisation maps of the complex of all rectangles and the Maslov functions of permutations.
-/
import Canon.Lemmas.Grid.Concordance.InsertMaps
import Canon.Lemmas.Grid.Weight.Universal

/-!
# Stabilisation without marks

With all variables equal to one, the filtered stabilisation maps of the two patterns of a block
give chain maps `f` and `g` between the sums of all empty rectangles with `g ∘ f = 1`, and so do
the homotopies of the variables of the two patterns, by rectangles leaving and reaching the
centre of the block.  They only depend on the rows `rO`, `rX` and the columns `p`, `q` of the
block.  The first pair serves the placements with one mark in the row `rX` of the block, the
second those with one mark in the row `rO`: in both, the map `f` lowers the Maslov count of a
placement by one at most, and only if the mark is in the column `q`.

## Main definitions

* `Grid.blockKind`, `Grid.blockSum`: the rectangles by the cells of a block that they contain.
* `Grid.insertAt`, `Grid.removeAt`: the inclusion and the projection at a point.

## Main results

* `Grid.exists_stabilisationMaps`: the maps `f` and `g`.

This file contains lemmas and auxiliary definitions for them only.
-/

open Finset MonomialGenerators

namespace Grid

variable {n : ℕ}

/-- The multiplicities of a 2-chain at the cells of the columns `p`, `q` and the rows `rX`,
`rO`. -/
def blockKind (p q rX rO : Fin n) (ch : Fin n × Fin n → ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (ch (p, rX), ch (p, rO), ch (q, rX), ch (q, rO))

/-- The empty rectangles with given multiplicities at the cells of a block. -/
noncomputable def blockSum (p q rX rO : Fin n) (a : ℤ × ℤ × ℤ × ℤ) :
    Module.End (ZMod 2) (Equiv.Perm (Fin n) →₀ ZMod 2) :=
  rectSumOn fun r => blockKind p q rX rO r.chain = a

/-- The inclusion of the states at a point. -/
noncomputable def insertAt (v h : Fin (n + 1)) :
    (Equiv.Perm (Fin n) →₀ ZMod 2) →ₗ[ZMod 2] (Equiv.Perm (Fin (n + 1)) →₀ ZMod 2) :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) (insertPoint v h)

/-- The projection to the states without a point. -/
noncomputable def removeAt (v h : Fin (n + 1)) :
    (Equiv.Perm (Fin (n + 1)) →₀ ZMod 2) →ₗ[ZMod 2] (Equiv.Perm (Fin n) →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun x =>
    if x v = h then Finsupp.single (removePoint v h x) 1 else 0

/-- The inclusion is undone by the projection. -/
theorem removeAt_insertAt (v h : Fin (n + 1)) (z : Equiv.Perm (Fin n) →₀ ZMod 2) :
    removeAt v h (insertAt v h z) = z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single x a =>
    rw [insertAt, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, removeAt,
      Finsupp.linearCombination_single, if_pos (insertPoint_apply_self v h x),
      removePoint_insertPoint, Finsupp.smul_single, smul_eq_mul, mul_one]

namespace Diagram

variable {c j : Fin n}

/-- A variable disappears with the exponents. -/
theorem forgetExponent_mulVar (i : Fin n)
    (z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) :
    forgetExponent n (mulVar (ZMod 2) _ i z) = forgetExponent n z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single g a => rw [mulVar_single, forgetExponent_single, forgetExponent_single]

/-- Forgetting exponents and the inclusion. -/
theorem forgetExponent_stabEmbed (p : Fin (n + 1))
    (z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) :
    forgetExponent (n + 1) (stabEmbed (ZMod 2) p c j z) =
      insertAt c.succ j.succ (forgetExponent n z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single g a =>
    rw [stabEmbed_single, forgetExponent_single, forgetExponent_single, insertAt,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Forgetting exponents and the projection to a point. -/
theorem forgetExponent_pointProj
    (z : (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ ZMod 2) :
    forgetExponent (n + 1) (pointProj (ZMod 2) c.succ j.succ z) =
      insertAt c.succ j.succ (removeAt c.succ j.succ (forgetExponent (n + 1) z)) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single g a =>
    rw [forgetExponent_single, removeAt, Finsupp.linearCombination_single]
    by_cases hg : g.1 c.succ = j.succ
    · rw [pointProj_of_mem_pointSubmodule _ _ (Finsupp.single_mem_supported _ _ hg),
        forgetExponent_single, if_pos hg, Finsupp.smul_single, smul_eq_mul, mul_one, insertAt,
        Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, insertPoint_removePoint _ _ _ hg]
    · rw [pointProj_of_mem_pointComplement _ _ (Finsupp.single_mem_supported _ _ hg), map_zero,
        if_neg hg, smul_zero, map_zero]

/-- Forgetting exponents and a count by the cells of a block. -/
theorem forgetExponent_stabOp (G : Diagram n) (S : EmptyRectB n → ℤˣ) {p q p' q' rX rO : Fin n}
    {a b : ℤ × ℤ × ℤ × ℤ} (h : ∀ ch, G.kindOf p q ch = a ↔ blockKind p' q' rX rO ch = b)
    (z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) :
    forgetExponent n (G.stabOp (ZMod 2) S p q a z) =
      blockSum p' q' rX rO b (forgetExponent n z) :=
  forgetExponent_weightedChainOp G S _ _ (fun _ => h _) _ z

/-- Forgetting exponents and the count of all rectangles. -/
theorem forgetExponent_rectOp (G : Diagram n) (S : EmptyRectB n → ℤˣ)
    (z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) :
    forgetExponent n (G.rectOp (ZMod 2) S ∅ z) = rectSum n (forgetExponent n z) := by
  rw [← rectSumOn_true]
  exact forgetExponent_weightedChainOp G S _ _ (fun _ => Iff.rfl) _ z

/-- A stabilisation with a given new column and given rows exists. -/
theorem exists_stabX (hn : 2 ≤ n) {p rO rX : Fin (n + 1)}
    (hp : p = c.castSucc ∨ p = c.succ)
    (hr : (rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc)) :
    ∃ (G : Diagram n) (G' : Diagram (n + 1)), G.StabX G' j p rO rX ∧ G.X.symm j = c := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  set X : Equiv.Perm (Fin (k + 2)) := Equiv.swap c j with hX
  have hne : ∀ i, (X * finRotate (k + 2)) i ≠ X i := fun i h => by
    have h1 := X.injective h
    rw [finRotate_apply] at h1
    simp at h1
  let G : Diagram (k + 2) := ⟨X * finRotate (k + 2), X, hne⟩
  have hrne : rX ≠ rO := by
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [h1, h2, ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] <;> omega
  have hne' : ∀ i, insertPoint p rX G.O i ≠ insertPoint p rO G.X i := by
    intro i
    induction i using Fin.succAboveCases p with
    | x =>
      rw [insertPoint_apply_self, insertPoint_apply_self]
      exact hrne
    | p i =>
      rw [insertPoint_apply_succAbove, insertPoint_apply_succAbove]
      have hd := G.O_ne_X i
      have := j.isLt
      have := (G.O i).isLt
      have := (G.X i).isLt
      unfold Fin.succAbove
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [h1, h2, Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, ne_eq] at * <;>
          split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega
  have hc : G.X.symm j = c := by
    show (Equiv.swap c j).symm j = c
    rw [Equiv.symm_swap, Equiv.swap_apply_right]
  refine ⟨G, ⟨insertPoint p rX G.O, insertPoint p rO G.X, hne'⟩, ⟨hr, by rw [hc]; exact hp,
    fun i => ?_, fun i => ?_, insertPoint_apply_self _ _ _, insertPoint_apply_self _ _ _⟩, hc⟩
  · show insertPoint p rX G.O (p.succAbove i) = _
    rw [insertPoint_apply_succAbove]
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, succAbove_succ_eq_splitRow]
    · rw [h1, h2, succAbove_castSucc_eq_splitRow]
  · show insertPoint p rO G.X (p.succAbove i) = _
    rw [insertPoint_apply_succAbove]
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, succAbove_castSucc_eq_splitRow]
    · rw [h1, h2, succAbove_succ_eq_splitRow]

end Diagram

/-- The count of a placement along a sum of rectangles with at least `o` marks. -/
private theorem rectSumOn_mem_supported (σ : Equiv.Perm (Fin n)) (cond : RectB n → Prop)
    [DecidablePred cond] {o : ℤ} (ho : ∀ r, cond r → o ≤ ∑ i, r.chain (i, σ i)) {b b' : ℤ}
    (hb : b' ≤ b - 1 + 2 * o) {z : Equiv.Perm (Fin n) →₀ ZMod 2}
    (hz : z ∈ Finsupp.supported (ZMod 2) (ZMod 2) {y : Equiv.Perm (Fin n) | b ≤ maslovSum σ y}) :
    rectSumOn cond z ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {y : Equiv.Perm (Fin n) | b' ≤ maslovSum σ y} := by
  rw [← Finsupp.sum_single z, map_finsuppSum]
  refine Submodule.sum_mem _ fun x hx => ?_
  beta_reduce
  rw [← mul_one (z x), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, rectSumOn_single]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r hr => ?_)
  split_ifs with hc
  · refine Finsupp.single_mem_supported _ _ ?_
    have h1 : b ≤ maslovSum σ x := (Finsupp.mem_supported _ _).1 hz hx
    have h2 := maslovSum_src_sub_tgt σ r
    rw [(Finset.mem_filter.1 hr).2] at h2
    have h3 := ho r.rect hc
    show b' ≤ maslovSum σ r.tgt
    omega
  · exact zero_mem _

/-- A mark in a cell of a rectangle. -/
private theorem le_sum_chain (σ : Equiv.Perm (Fin n)) (r : RectB n) (i : Fin n) :
    r.chain (i, σ i) ≤ ∑ k, r.chain (k, σ k) :=
  Finset.single_le_sum (f := fun k => r.chain (k, σ k)) (fun _ _ => r.chain_nonneg _)
    (Finset.mem_univ i)

/-- The terms of the stabilisation map next to the leading one do not lower the count. -/
private theorem stabTail_mem_supported {N : ℕ} {p q rX rO : Fin N} {p₀ : Fin N}
    (σ : Equiv.Perm (Fin N)) (hp₀ : p₀ = p ∨ p₀ = q) (hσ : σ p₀ = rX) (M : ℕ) {b : ℤ}
    {z : Equiv.Perm (Fin N) →₀ ZMod 2}
    (hz : z ∈ Finsupp.supported (ZMod 2) (ZMod 2) {y : Equiv.Perm (Fin N) | b ≤ maslovSum σ y}) :
    (blockSum p q rX rO (1, 0, 1, 0) *
      (∑ i ∈ range M, (blockSum p q rX rO (1, 1, 0, 0) * blockSum p q rX rO (0, 0, 1, 1)) ^ i) *
      blockSum p q rX rO (0, 1, 0, 0)) z ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {y : Equiv.Perm (Fin N) | b ≤ maslovSum σ y} := by
  have hmark : ∀ (a : ℤ × ℤ × ℤ × ℤ) (r : RectB N), blockKind p q rX rO r.chain = a →
      (if p₀ = p then a.1 else a.2.2.1) ≤ ∑ k, r.chain (k, σ k) := by
    intro a r ha
    refine le_trans (le_of_eq ?_) (le_sum_chain σ r p₀)
    rw [hσ, ← ha]
    split_ifs with h
    · rw [h]; rfl
    · rw [hp₀.resolve_left h]; rfl
  rw [Module.End.mul_apply, Module.End.mul_apply, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  clear hi
  have h1 : blockSum p q rX rO (0, 1, 0, 0) z ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {y : Equiv.Perm (Fin N) | b - 1 ≤ maslovSum σ y} :=
    rectSumOn_mem_supported σ _ (o := 0)
      (fun r _ => Finset.sum_nonneg fun k _ => r.chain_nonneg _) (by simp) hz
  refine rectSumOn_mem_supported σ _ (o := 1)
    (fun r hr => le_trans (by split_ifs <;> rfl) (hmark _ r hr)) (b := b - 1) (by omega) ?_
  induction i with
  | zero => simpa using h1
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    rcases eq_or_ne p₀ p with hp | hp
    · refine rectSumOn_mem_supported σ _ (o := 1) (b := b - 2)
        (fun r hr => le_trans (by rw [if_pos hp]) (hmark _ r hr)) (by omega) ?_
      exact rectSumOn_mem_supported σ _ (o := 0)
        (fun r _ => Finset.sum_nonneg fun k _ => r.chain_nonneg _) (by omega) ih
    · refine rectSumOn_mem_supported σ _ (o := 0) (b := b)
        (fun r _ => Finset.sum_nonneg fun k _ => r.chain_nonneg _) (by omega) ?_
      exact rectSumOn_mem_supported σ _ (o := 1)
        (fun r hr => le_trans (by rw [if_neg hp]) (hmark _ r hr)) (by omega) ih

/-- The homotopy of the variables does not lower the count of a placement with a mark in its
row by more than one, and raises it if the mark is in its column. -/
private theorem stabHomotopy_mem_supported {N : ℕ} {p q rX rO : Fin N} {p₀ : Fin N}
    (σ : Equiv.Perm (Fin N)) (hp₀ : p₀ = p ∨ p₀ = q) (hσ : σ p₀ = rO) (M : ℕ) {b : ℤ}
    {z : Equiv.Perm (Fin N) →₀ ZMod 2}
    (hz : z ∈ Finsupp.supported (ZMod 2) (ZMod 2) {y : Equiv.Perm (Fin N) | b ≤ maslovSum σ y}) :
    ((∑ i ∈ range M, (blockSum p q rX rO (1, 1, 0, 0) * blockSum p q rX rO (0, 0, 1, 1)) ^ i) *
      blockSum p q rX rO (0, 1, 0, 0)) z ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {y : Equiv.Perm (Fin N) |
        b + (if p₀ = p then 1 else -1) ≤ maslovSum σ y} := by
  have hmark : ∀ (a : ℤ × ℤ × ℤ × ℤ) (r : RectB N), blockKind p q rX rO r.chain = a →
      (if p₀ = p then a.2.1 else a.2.2.2) ≤ ∑ k, r.chain (k, σ k) := by
    intro a r ha
    refine le_trans (le_of_eq ?_) (le_sum_chain σ r p₀)
    rw [hσ, ← ha]
    split_ifs with h
    · rw [h]; rfl
    · rw [hp₀.resolve_left h]; rfl
  rw [Module.End.mul_apply, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i hi => ?_
  clear hi
  set b' := b + if p₀ = p then 1 else -1 with hb'
  induction i with
  | zero =>
    rw [pow_zero, Module.End.one_apply]
    rcases eq_or_ne p₀ p with hp | hp
    · exact rectSumOn_mem_supported σ _ (o := 1) (b := b)
        (fun r hr => le_trans (by rw [if_pos hp]) (hmark _ r hr))
        (by rw [hb', if_pos hp]; omega) hz
    · exact rectSumOn_mem_supported σ _ (o := 0) (b := b)
        (fun r _ => Finset.sum_nonneg fun k _ => r.chain_nonneg _)
        (by rw [hb', if_neg hp]; omega) hz
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    rcases eq_or_ne p₀ p with hp | hp
    · refine rectSumOn_mem_supported σ _ (o := 1) (b := b' - 1)
        (fun r hr => le_trans (by rw [if_pos hp]) (hmark _ r hr)) (by omega) ?_
      exact rectSumOn_mem_supported σ _ (o := 0)
        (fun r _ => Finset.sum_nonneg fun k _ => r.chain_nonneg _) (by omega) ih
    · refine rectSumOn_mem_supported σ _ (o := 0) (b := b' + 1)
        (fun r _ => Finset.sum_nonneg fun k _ => r.chain_nonneg _) (by omega) ?_
      exact rectSumOn_mem_supported σ _ (o := 1)
        (fun r hr => le_trans (by rw [if_neg hp]) (hmark _ r hr)) (by omega) ih

/-- Between a rectangle reaching the point and one leaving it only the empty round remains. -/
private theorem split_mul_resolvent_sq {A : Type*} [Ring A]
    {e dd B0 B1 A1 A2 To Ri Le Bo In V1 V2 W G : A}
    (h : StabSplit e dd B0 B1 A1 A2 To Ri Le Bo In V1 V2 W G) :
    A1 * G * G * B0 = A1 * B0 := by
  have hcomm : To * G = G * To := resolvent_comm h.G_left h.G_right (by
    linear_combination (norm := noncomm_ring) h.To_Ri * Le - Ri * h.To_Le)
  have hKQ : Ri * Le * B0 = To * (Ri * B1) := by
    linear_combination (norm := noncomm_ring) Ri * h.Le_B0 - h.To_Ri * B1
  have hGQ : G * B0 = B0 + To * (G * (Ri * B1)) := by
    linear_combination (norm := noncomm_ring) h.G_right * B0 + G * hKQ - hcomm * (Ri * B1)
  linear_combination (norm := noncomm_ring) A1 * G * hGQ + A1 * hGQ
    - A1 * hcomm * (G * (Ri * B1)) + h.A1_To * (G * (Ri * B1)) + h.A1_To * G * (G * (Ri * B1))

/-- For the second pattern the resolvent and a rectangle leaving the point intertwine the two
differentials, once the two variables agree. -/
private theorem blockTwo_homotopy {A : Type*} [Ring A]
    {e D0 Oo P Xq Q To Bo Le Ri In V1 V2 W G : A}
    (h : StabBlockTwo e D0 Oo P Xq Q To Bo Le Ri In V1 V2 W)
    (hG1 : G - Le * Ri * G = 1) (hG2 : G - G * (Le * Ri) = 1) :
    (D0 + P + Xq + Q + To + Ri + (Oo + Bo + Le + In) * V1) * (G * P) +
        G * P * (D0 * e - Q * Bo * G * P) = (e - Bo * G * P) * (V2 - V1) := by
  have h1 : MulOpposite.op G - MulOpposite.op Ri * MulOpposite.op Le * MulOpposite.op G = 1 := by
    rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_sub, hG2, MulOpposite.op_one]
  have h2 : MulOpposite.op G - MulOpposite.op G * (MulOpposite.op Ri * MulOpposite.op Le) = 1 := by
    rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_sub, hG1, MulOpposite.op_one]
  have key := congrArg MulOpposite.unop (h.op.differential_mul h1 h2)
  have hBo := congrArg MulOpposite.unop (h.op.split h1 h2).Bo_G
  simp only [MulOpposite.unop_mul, MulOpposite.unop_add, MulOpposite.unop_sub,
    MulOpposite.unop_op] at key hBo
  linear_combination (norm := noncomm_ring) key + G * P * Q * hBo * P - G * P * h.e_D0

/-- The homotopy out of the second pattern commutes with the sums of all rectangles. -/
private theorem rectSum_homotopy {G' : Diagram (n + 1)} {p rX rO : Fin (n + 1)} {c j : Fin n}
    (hB : G'.BlockTwo p c j) (T : SignAssignment (n + 1))
    (hk : ∀ ch a, G'.kindOf p (p.succAbove c) ch = a ↔
      blockKind p (p.succAbove c) rX rO ch = a) {M : ℕ}
    (hK : (G'.stabOp (ZMod 2) T.sign p (p.succAbove c) (1, 1, 0, 0) *
      G'.stabOp (ZMod 2) T.sign p (p.succAbove c) (0, 0, 1, 1)) ^ M = 0)
    (hd : ∀ u, blockSum p (p.succAbove c) rX rO (0, 0, 0, 0) (insertAt c.succ j.succ u) -
        blockSum p (p.succAbove c) rX rO (0, 0, 0, 1)
          (blockSum p (p.succAbove c) rX rO (1, 0, 1, 0)
            (blockSum p (p.succAbove c) rX rO (0, 1, 0, 0) (insertAt c.succ j.succ u))) =
      insertAt c.succ j.succ (rectSum n u))
    (v : Equiv.Perm (Fin n) →₀ ZMod 2) :
    rectSum (n + 1) ((∑ i ∈ range M, (blockSum p (p.succAbove c) rX rO (1, 1, 0, 0) *
        blockSum p (p.succAbove c) rX rO (0, 0, 1, 1)) ^ i)
      (blockSum p (p.succAbove c) rX rO (0, 1, 0, 0) (insertAt c.succ j.succ v))) =
    (∑ i ∈ range M, (blockSum p (p.succAbove c) rX rO (1, 1, 0, 0) *
        blockSum p (p.succAbove c) rX rO (0, 0, 1, 1)) ^ i)
      (blockSum p (p.succAbove c) rX rO (0, 1, 0, 0) (insertAt c.succ j.succ (rectSum n v))) := by
  obtain ⟨z, rfl⟩ := Diagram.forgetExponent_surjective v
  set B := blockSum p (p.succAbove c) rX rO
  set π := Diagram.forgetExponent (n + 1)
  set K := B (1, 1, 0, 0) * B (0, 0, 1, 1)
  have hS : IsSignFunction (ZMod 2) T.sign := Or.inl (by decide)
  have π₂ : ∀ a u, π (G'.stabOp (ZMod 2) T.sign p (p.succAbove c) a u) = B a (π u) :=
    fun a => G'.forgetExponent_stabOp _ (fun ch => hk ch a)
  have hSπ : ∀ u, π ((∑ i ∈ range M, (G'.stabOp (ZMod 2) T.sign p (p.succAbove c) (1, 1, 0, 0) *
      G'.stabOp (ZMod 2) T.sign p (p.succAbove c) (0, 0, 1, 1)) ^ i) u) =
        (∑ i ∈ range M, K ^ i) (π u) := by
    intro u
    rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    clear hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
        Module.End.mul_apply, π₂, π₂, ih]
  have hret : ∀ u, B (0, 0, 0, 1) (B (1, 0, 1, 0) ((∑ i ∈ range M, K ^ i)
      (B (0, 1, 0, 0) (π u)))) = B (0, 0, 0, 1) (B (1, 0, 1, 0) (B (0, 1, 0, 0) (π u))) := by
    intro u
    have h := congrArg π (LinearMap.congr_fun (mul_geom_sum_mul_eq
      (a := G'.stabOp (ZMod 2) T.sign p (p.succAbove c) (0, 0, 0, 1) *
        G'.stabOp (ZMod 2) T.sign p (p.succAbove c) (1, 0, 1, 0))
      (b := G'.stabOp (ZMod 2) T.sign p (p.succAbove c) (0, 1, 0, 0)) hK fun t => by
        rw [mul_assoc, mul_assoc]
        exact G'.stabOp_return_of_blockTwo (k := ZMod 2) (S := T.sign) hB t) u)
    simp only [Module.End.mul_apply, π₂, hSπ] at h
    exact h
  have hkey := congrArg π (LinearMap.congr_fun (blockTwo_homotopy (hB.stabBlockTwo hS)
    (geom_sum_sub_mul_geom_sum hK) (geom_sum_sub_geom_sum_mul hK))
    (Diagram.stabEmbed (ZMod 2) p c j z))
  have πe : ∀ u, π (pointProj (ZMod 2) c.succ j.succ u) =
      insertAt c.succ j.succ (removeAt c.succ j.succ (π u)) :=
    Diagram.forgetExponent_pointProj
  have πv : ∀ i u, π (mulVar (ZMod 2) _ i u) = π u := Diagram.forgetExponent_mulVar
  simp only [LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply, map_add, map_sub,
    π₂, hSπ, πe, πv, sub_self, hret] at hkey
  rw [Diagram.forgetExponent_stabEmbed, removeAt_insertAt] at hkey
  simp only [← map_sub, hd] at hkey
  have hall : ∀ u, π (G'.rectOp (ZMod 2) T.sign ∅ u) = rectSum (n + 1) (π u) :=
    G'.forgetExponent_rectOp _
  simp only [G'.rectOp_empty_eq_stabOp T.sign p (p.succAbove c), LinearMap.add_apply,
    Module.End.mul_apply, map_add, π₂, πv] at hall
  obtain ⟨w, hw⟩ := Diagram.forgetExponent_surjective ((∑ i ∈ range M, K ^ i)
    (B (0, 1, 0, 0) (insertAt c.succ j.succ (Diagram.forgetExponent n z))))
  rw [← hw] at hkey ⊢
  rw [hall] at hkey
  exact eq_of_sub_eq_zero (by rw [ZModModule.sub_eq_add]; exact hkey)

/-- The homotopy onto the small complex commutes with the sums of all rectangles and undoes the
homotopy out of the other pattern. -/
private theorem homotopyProj_facts {p q v : Fin (n + 1)} {c j : Fin n}
    (Op : ℤ × ℤ × ℤ × ℤ →
      Module.End (ZMod 2) ((Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ ZMod 2))
    {B : ℤ × ℤ × ℤ × ℤ → Module.End (ZMod 2) (Equiv.Perm (Fin (n + 1)) →₀ ZMod 2)}
    (hb : StabBlockOne (pointProj (ZMod 2) c.succ j.succ) (Op (0, 0, 0, 0)) (Op (1, 0, 0, 0))
      (Op (0, 1, 0, 0)) (Op (0, 0, 1, 0)) (Op (0, 0, 0, 1)) (Op (0, 1, 0, 1)) (Op (1, 0, 1, 0))
      (Op (1, 1, 0, 0)) (Op (0, 0, 1, 1)) (Op (1, 1, 1, 1))
      (mulVar (ZMod 2) _ q) (mulVar (ZMod 2) _ v) (mulVar (ZMod 2) _ p))
    {M : ℕ} (hM : (Op (0, 0, 1, 1) * Op (1, 1, 0, 0)) ^ M = 0)
    (π₁ : ∀ o xp xq e z, Diagram.forgetExponent (n + 1) (Op (o, xp, xq, e) z) =
      B (xq, e, o, xp) (Diagram.forgetExponent (n + 1) z))
    (hSπ : ∀ z, Diagram.forgetExponent (n + 1)
        ((∑ i ∈ range M, (Op (0, 0, 1, 1) * Op (1, 1, 0, 0)) ^ i) z) =
      (∑ i ∈ range M, (B (1, 1, 0, 0) * B (0, 0, 1, 1)) ^ i) (Diagram.forgetExponent (n + 1) z))
    (hall : ∀ u : (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ ZMod 2,
      Diagram.forgetExponent (n + 1) (((Op (0, 0, 0, 0) + Op (0, 1, 0, 0) + Op (0, 0, 1, 0) +
        Op (0, 0, 0, 1) + Op (0, 1, 0, 1) + Op (0, 0, 1, 1) + mulVar (ZMod 2) _ q *
          (Op (1, 0, 0, 0) + Op (1, 0, 1, 0) + Op (1, 1, 0, 0) + Op (1, 1, 1, 1))) :
            Module.End (ZMod 2) ((Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ ZMod 2)) u) =
        rectSum (n + 1) (Diagram.forgetExponent (n + 1) u))
    (he : ∀ u, insertAt c.succ j.succ (removeAt c.succ j.succ (B (0, 0, 0, 1)
        (Diagram.forgetExponent (n + 1) u))) = B (0, 0, 0, 1) (Diagram.forgetExponent (n + 1) u))
    (hG : ∀ y, (B (0, 0, 0, 0) * (insertAt c.succ j.succ ∘ₗ removeAt c.succ j.succ) -
        B (0, 0, 0, 1) * B (1, 0, 1, 0) * (∑ i ∈ range M, (B (1, 1, 0, 0) * B (0, 0, 1, 1)) ^ i) *
          B (0, 1, 0, 0)) (insertAt c.succ j.succ y) = insertAt c.succ j.succ (rectSum n y))
    (v : Equiv.Perm (Fin (n + 1)) →₀ ZMod 2) :
    rectSum n ((removeAt c.succ j.succ ∘ₗ (B (0, 0, 0, 1) *
        ∑ i ∈ range M, (B (1, 1, 0, 0) * B (0, 0, 1, 1)) ^ i)) v) =
      (removeAt c.succ j.succ ∘ₗ (B (0, 0, 0, 1) *
        ∑ i ∈ range M, (B (1, 1, 0, 0) * B (0, 0, 1, 1)) ^ i)) (rectSum (n + 1) v) ∧
      ∀ u, (removeAt c.succ j.succ ∘ₗ (B (0, 0, 0, 1) *
          ∑ i ∈ range M, (B (1, 1, 0, 0) * B (0, 0, 1, 1)) ^ i))
        ((((∑ i ∈ range M, (B (1, 1, 0, 0) * B (0, 0, 1, 1)) ^ i) * B (0, 1, 0, 0)) ∘ₗ
          insertAt c.succ j.succ) u) = u := by
  obtain ⟨z, rfl⟩ := Diagram.forgetExponent_surjective v
  set S := ∑ i ∈ range M, (B (1, 1, 0, 0) * B (0, 0, 1, 1)) ^ i
  set π := Diagram.forgetExponent (n + 1)
  have πe : ∀ u, π (pointProj (ZMod 2) c.succ j.succ u) =
      insertAt c.succ j.succ (removeAt c.succ j.succ (π u)) :=
    Diagram.forgetExponent_pointProj
  have πv : ∀ i u, π (mulVar (ZMod 2) _ i u) = π u := Diagram.forgetExponent_mulVar
  constructor
  · have hkey := congrArg π (LinearMap.congr_fun (hb.differential_mul
      (geom_sum_sub_mul_geom_sum hM) (geom_sum_sub_geom_sum_mul hM)) z)
    simp only [LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply, map_add, map_sub,
      π₁, hSπ, πe, πv, sub_self] at hkey
    simp only [LinearMap.add_apply, Module.End.mul_apply, map_add, π₁, πv] at hall
    obtain ⟨w, hw⟩ := Diagram.forgetExponent_surjective (S (π z))
    have hG' := hG (removeAt c.succ j.succ (B (0, 0, 0, 1) (π w)))
    rw [he w] at hG'
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.comp_apply] at hG'
    simp only [← map_add, hall] at hkey
    rw [← hw, hG'] at hkey
    have h := congrArg (removeAt c.succ j.succ) hkey
    rw [map_add, removeAt_insertAt, map_zero] at h
    simp only [LinearMap.comp_apply, Module.End.mul_apply]
    rw [← hw]
    exact eq_of_sub_eq_zero (by rw [ZModModule.sub_eq_add]; exact h)
  · intro u
    obtain ⟨u, rfl⟩ := Diagram.forgetExponent_surjective u
    have hsplit := hb.split (geom_sum_sub_mul_geom_sum hM) (geom_sum_sub_geom_sum_mul hM)
    have hkey := congrArg π (LinearMap.congr_fun
      ((split_mul_resolvent_sq hsplit).trans hsplit.A1_B0) (Diagram.stabEmbed (ZMod 2) q c j u))
    simp only [Module.End.mul_apply, π₁, hSπ, πe, πv] at hkey
    rw [Diagram.forgetExponent_stabEmbed, removeAt_insertAt] at hkey
    simp only [LinearMap.comp_apply, Module.End.mul_apply]
    rw [hkey, removeAt_insertAt]

/-- **The stabilisation maps without marks.**  Let `rX`, `rO` be the two rows next to the circle
`j.succ` and `p`, `q` the columns next to the circle `c.succ`, `p` to the left exactly if `rO` is
the lower row, and let `r₀` be one of the two rows.  There are chain maps `f`, `g` with
`g ∘ f = 1` such that for every placement with a mark in the row `r₀` in the column `p` or `q` the
count of `f` is at least that of the placement without this mark, less one if the column is
`q`. -/
theorem exists_stabilisationMaps (hn : 2 ≤ n) (c j : Fin n) {p q rO rX : Fin (n + 1)}
    (h : (p = c.castSucc ∧ q = c.succ ∧ rO = j.castSucc ∧ rX = j.succ) ∨
      (p = c.succ ∧ q = c.castSucc ∧ rO = j.succ ∧ rX = j.castSucc))
    {r₀ : Fin (n + 1)} (hr₀ : r₀ = rX ∨ r₀ = rO) :
    ∃ (f : (Equiv.Perm (Fin n) →₀ ZMod 2) →ₗ[ZMod 2] (Equiv.Perm (Fin (n + 1)) →₀ ZMod 2))
      (g : (Equiv.Perm (Fin (n + 1)) →₀ ZMod 2) →ₗ[ZMod 2] (Equiv.Perm (Fin n) →₀ ZMod 2)),
      (∀ v, rectSum (n + 1) (f v) = f (rectSum n v)) ∧
      (∀ v, rectSum n (g v) = g (rectSum (n + 1) v)) ∧ (∀ v, g (f v) = v) ∧
      ∀ (σ : Equiv.Perm (Fin n)) (p₀ : Fin (n + 1)), p₀ = p ∨ p₀ = q →
        ∀ x : Equiv.Perm (Fin n),
        f (Finsupp.single x 1) ∈ Finsupp.supported (ZMod 2) (ZMod 2)
          {y : Equiv.Perm (Fin (n + 1)) | maslovSum σ x - (if p₀ = q then 1 else 0) ≤
            maslovSum (insertPoint p₀ r₀ σ) y} := by
  classical
  have hp : p = c.castSucc ∨ p = c.succ := by tauto
  have hq : q = c.castSucc ∨ q = c.succ := by tauto
  have hr : (rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc) := by tauto
  obtain ⟨G₂, G₂', h₂, hc₂⟩ := Diagram.exists_stabX hn (c := c) hp hr
  obtain ⟨G₁, G₁', h₁, hc₁⟩ := Diagram.exists_stabX hn (c := c) hq hr
  have hpc : p.succAbove c = q := by
    rcases h with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩
    · exact Fin.succAbove_castSucc_self c
    · exact Fin.succAbove_succ_self c
  have hqc : q.succAbove c = p := by
    rcases h with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩
    · exact Fin.succAbove_succ_self c
    · exact Fin.succAbove_castSucc_self c
  have hB₂ : G₂'.BlockTwo p c j := by
    have hX := h₂.X_succAbove_symm
    rw [hc₂, hpc] at hX
    have hXp := h₂.X_new
    have hOp := h₂.O_new
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> subst h1 h2 h3 h4
    · exact ⟨hXp, hX, Or.inl ⟨rfl, hOp⟩⟩
    · exact ⟨hX, hXp, Or.inr ⟨rfl, hOp⟩⟩
  have hB₁ : G₁'.BlockOne q c j := by
    have hX := h₁.X_succAbove_symm
    rw [hc₁, hqc] at hX
    have hXp := h₁.X_new
    have hOp := h₁.O_new
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> subst h1 h2 h3 h4
    · exact ⟨hX, hXp, Or.inl ⟨rfl, hOp⟩⟩
    · exact ⟨hXp, hX, Or.inr ⟨rfl, hOp⟩⟩
  obtain ⟨T, T', hS, hS₁, hS₂⟩ :=
    exists_signAssignment_isSignRestriction_three n c.succ j.succ
  have hS' : IsSignFunction (ZMod 2) T'.sign := Or.inl (by decide)
  -- the two diagrams have the counts of one block
  have hk₂ : ∀ ch a, G₂'.kindOf p q ch = a ↔ blockKind p q rX rO ch = a := fun ch a => by
    rw [Diagram.kindOf, h₂.O_new, h₂.X_new, blockKind]
  have hk₁ : ∀ (ch : Fin (n + 1) × Fin (n + 1) → ℤ) (o xp xq e : ℤ),
      G₁'.kindOf q p ch = (o, xp, xq, e) ↔ blockKind p q rX rO ch = (xq, e, o, xp) := by
    intro ch o xp xq e
    rw [Diagram.kindOf, h₁.O_new, h₁.X_new, blockKind]
    simp only [Prod.mk.injEq]
    tauto
  set π := Diagram.forgetExponent (n + 1)
  set E := insertAt c.succ j.succ
  set R := removeAt c.succ j.succ
  set B := blockSum p q rX rO
  have π₂ : ∀ a z, π (G₂'.stabOp (ZMod 2) T'.sign p q a z) = B a (π z) :=
    fun a => G₂'.forgetExponent_stabOp _ (fun ch => hk₂ ch a)
  have π₁ : ∀ o xp xq e z, π (G₁'.stabOp (ZMod 2) T'.sign q p (o, xp, xq, e) z) =
      B (xq, e, o, xp) (π z) :=
    fun o xp xq e => G₁'.forgetExponent_stabOp _ (fun ch => hk₁ ch o xp xq e)
  -- a common number of terms
  obtain ⟨M₂, hM₂⟩ := G₂'.exists_pow_comp_stabOp_eq_zero (k := ZMod 2) T'.sign
    (p := p) (q := q) (by rw [← hpc]; exact (Fin.succAbove_ne p c).symm)
    (by rw [h₂.O_new, ← hpc, ← hc₂]; exact h₂.X_succAbove_symm)
    (o := 0) (xp := 0) (xq := 1) (e := 1) (o' := 1) (xp' := 1) (xq' := 0) (e' := 0)
    (by decide) (by decide)
  obtain ⟨M₁, hM₁⟩ := G₁'.exists_pow_comp_stabOp_eq_zero (k := ZMod 2) T'.sign
    (p := q) (q := p) (by rw [← hqc]; exact (Fin.succAbove_ne q c).symm)
    (by rw [h₁.O_new, ← hqc, ← hc₁]; exact h₁.X_succAbove_symm)
    (o := 1) (xp := 1) (xq := 0) (e := 0) (o' := 0) (xp' := 0) (xq' := 1) (e' := 1)
    (by decide) (by decide)
  set M := M₁ + M₂
  replace hM₂ : (G₂'.stabOp (ZMod 2) T'.sign p q (1, 1, 0, 0) *
      G₂'.stabOp (ZMod 2) T'.sign p q (0, 0, 1, 1)) ^ M = 0 := by
    rw [show M = M₂ + M₁ from Nat.add_comm _ _, pow_add, Module.End.mul_eq_comp _
      (G₂'.stabOp (ZMod 2) T'.sign p q (0, 0, 1, 1)), hM₂, zero_mul]
  replace hM₁ : (G₁'.stabOp (ZMod 2) T'.sign q p (0, 0, 1, 1) *
      G₁'.stabOp (ZMod 2) T'.sign q p (1, 1, 0, 0)) ^ M = 0 := by
    rw [show M = M₁ + M₂ from rfl, pow_add, Module.End.mul_eq_comp _
      (G₁'.stabOp (ZMod 2) T'.sign q p (1, 1, 0, 0)), hM₁, zero_mul]
  set K := B (1, 1, 0, 0) * B (0, 0, 1, 1)
  set S := ∑ i ∈ range M, K ^ i
  have hS₂π : ∀ z, π ((∑ i ∈ range M, (G₂'.stabOp (ZMod 2) T'.sign p q (1, 1, 0, 0) *
      G₂'.stabOp (ZMod 2) T'.sign p q (0, 0, 1, 1)) ^ i) z) = S (π z) := by
    intro z
    rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    clear hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
        Module.End.mul_apply, Module.End.mul_apply, π₂, π₂, ih]
  have hS₁π : ∀ z, π ((∑ i ∈ range M, (G₁'.stabOp (ZMod 2) T'.sign q p (0, 0, 1, 1) *
      G₁'.stabOp (ZMod 2) T'.sign q p (1, 1, 0, 0)) ^ i) z) = S (π z) := by
    intro z
    rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    clear hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
        Module.End.mul_apply, Module.End.mul_apply, π₁, π₁, ih]
  have hE₀ : ∀ (σ : Equiv.Perm (Fin n)) (p₀ : Fin (n + 1)), p₀ = p ∨ p₀ = q →
      ∀ x : Equiv.Perm (Fin n), E (Finsupp.single x 1) ∈ Finsupp.supported (ZMod 2) (ZMod 2)
        {y : Equiv.Perm (Fin (n + 1)) | maslovSum σ x -
          (if (p₀ = c.succ ∧ r₀ = j.succ) ∨ (p₀ = c.castSucc ∧ r₀ = j.castSucc) then 1 else 0) ≤
            maslovSum (insertPoint p₀ r₀ σ) y} := by
    intro σ p₀ hp₀ x
    simp only [E, insertAt, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    refine Finsupp.single_mem_supported _ _ ?_
    refine le_of_eq (α := ℤ) ?_
    symm
    refine maslovSum_insertPoint σ _ x c j p₀ r₀
      (if r₀ = j.castSucc then j.succ else j.castSucc)
      (by rcases hp₀ with rfl | rfl <;> assumption) ?_ (fun i => ?_) (insertPoint_apply_self _ _ _)
    · rcases hr₀ with rfl | rfl <;> rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [h1, h2, Fin.castSucc_lt_succ.ne']
    · rw [insertPoint_apply_succAbove]
      have hr₀' : r₀ = j.castSucc ∨ r₀ = j.succ := by
        rcases hr₀ with rfl | rfl <;> tauto
      rcases hr₀' with h1 | h1 <;> subst h1
      · rw [if_pos rfl, succAbove_castSucc_eq_splitRow]
      · rw [if_neg Fin.castSucc_lt_succ.ne', succAbove_succ_eq_splitRow]
  have hX1 : ∀ u, _ := fun u => LinearMap.congr_fun (h₁.stabOp_comp_stabEmbed_of_blockOne
    (k := ZMod 2) (by rw [hc₁]; exact hB₁) (by rw [hc₁]; exact hS) (by rw [hc₁]; exact hS₁)
    (by rw [hc₁]; exact hS₂)) u
  simp only [hc₁, hqc, LinearMap.comp_apply, LinearMap.sub_apply] at hX1
  have hret : ∀ u, π (G₁'.stabOp (ZMod 2) T'.sign q p (0, 1, 0, 0)
      (G₁'.stabOp (ZMod 2) T'.sign q p (1, 0, 1, 0)
        ((∑ i ∈ range M, (G₁'.stabOp (ZMod 2) T'.sign q p (0, 0, 1, 1) *
          G₁'.stabOp (ZMod 2) T'.sign q p (1, 1, 0, 0)) ^ i)
            (G₁'.stabOp (ZMod 2) T'.sign q p (0, 0, 0, 1) u)))) =
      π (G₁'.stabOp (ZMod 2) T'.sign q p (0, 1, 0, 0)
        (G₁'.stabOp (ZMod 2) T'.sign q p (1, 0, 1, 0)
          (G₁'.stabOp (ZMod 2) T'.sign q p (0, 0, 0, 1) u))) := by
    intro u
    have h := mul_geom_sum_mul_eq
      (a := G₁'.stabOp (ZMod 2) T'.sign q p (0, 1, 0, 0) *
        G₁'.stabOp (ZMod 2) T'.sign q p (1, 0, 1, 0))
      (b := G₁'.stabOp (ZMod 2) T'.sign q p (0, 0, 0, 1)) hM₁ fun t => by
        have := G₁'.stabOp_return_of_blockOne (k := ZMod 2) (S := T'.sign) hB₁ t
        rw [hqc] at this
        rw [mul_assoc, mul_assoc]
        exact this
    exact congrArg π (LinearMap.congr_fun h u)
  -- the operator on the states through the point
  set D := B (0, 0, 0, 0) - B (0, 0, 0, 1) * B (1, 0, 1, 0) * B (0, 1, 0, 0)
  have hD : ∀ u, D (E u) = E (rectSum n u) := by
    intro u
    obtain ⟨u, rfl⟩ := Diagram.forgetExponent_surjective u
    have h := congrArg π (hX1 u)
    rw [show (0 : ℤ × ℤ × ℤ × ℤ) = (0, 0, 0, 0) from rfl, map_sub, π₁, π₁, π₁, π₁,
      Diagram.forgetExponent_stabEmbed, Diagram.forgetExponent_stabEmbed,
      G₁.forgetExponent_rectOp] at h
    exact h
  have hRE : ∀ u, R (E u) = u := removeAt_insertAt _ _
  have hG : ∀ y, (B (0, 0, 0, 0) * (E ∘ₗ R) - B (0, 0, 0, 1) * B (1, 0, 1, 0) * S *
      B (0, 1, 0, 0)) (E y) = E (rectSum n y) := by
    intro y
    obtain ⟨y, rfl⟩ := Diagram.forgetExponent_surjective y
    rw [← hD, LinearMap.sub_apply, LinearMap.sub_apply, Module.End.mul_apply,
      LinearMap.comp_apply, hRE]
    congr 1
    simp only [Module.End.mul_apply, E, ← Diagram.forgetExponent_stabEmbed (c := c) (j := j) q]
    have h := hret (Diagram.stabEmbed (ZMod 2) q c j y)
    rw [π₁, π₁, hS₁π, π₁, π₁, π₁, π₁] at h
    exact h
  have hall : ∀ u : (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ ZMod 2,
      π (((G₁'.stabOp (ZMod 2) T'.sign q p (0, 0, 0, 0) +
      G₁'.stabOp (ZMod 2) T'.sign q p (0, 1, 0, 0) +
      G₁'.stabOp (ZMod 2) T'.sign q p (0, 0, 1, 0) +
      G₁'.stabOp (ZMod 2) T'.sign q p (0, 0, 0, 1) +
      G₁'.stabOp (ZMod 2) T'.sign q p (0, 1, 0, 1) +
      G₁'.stabOp (ZMod 2) T'.sign q p (0, 0, 1, 1) +
      mulVar (ZMod 2) (Equiv.Perm (Fin (n + 1))) q *
        (G₁'.stabOp (ZMod 2) T'.sign q p (1, 0, 0, 0) +
        G₁'.stabOp (ZMod 2) T'.sign q p (1, 0, 1, 0) +
        G₁'.stabOp (ZMod 2) T'.sign q p (1, 1, 0, 0) +
        G₁'.stabOp (ZMod 2) T'.sign q p (1, 1, 1, 1))) :
          Module.End (ZMod 2) ((Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ ZMod 2)) u) =
        rectSum (n + 1) (π u) := by
    intro u
    rw [← G₁'.rectOp_empty_eq_stabOp, Diagram.forgetExponent_rectOp]
  have πe : ∀ u, π (pointProj (ZMod 2) c.succ j.succ u) = E (R (π u)) :=
    Diagram.forgetExponent_pointProj
  have hb := hB₁.stabBlockOne (k := ZMod 2) hS'
  rw [hqc] at hb
  have he : ∀ u, E (R (B (0, 0, 0, 1) (π u))) = B (0, 0, 0, 1) (π u) := by
    intro u
    have h' := congrArg π (LinearMap.congr_fun hb.e_P u)
    rwa [Module.End.mul_apply, Diagram.forgetExponent_pointProj, π₁] at h'
  rcases hr₀ with hr₀ | hr₀
  · subst r₀
    refine ⟨(1 - B (1, 0, 1, 0) * S * B (0, 1, 0, 0)) ∘ₗ E,
      R ∘ₗ (1 - B (0, 0, 0, 1) * S * B (1, 0, 1, 0)), fun v => ?_, fun v => ?_, fun v => ?_,
      fun σ p₀ hp₀ x => ?_⟩
    · -- the embedding
      obtain ⟨z, rfl⟩ := Diagram.forgetExponent_surjective v
      have h2 := h₂
      rw [← hc₂] at hS hS₁ hS₂
      have hX2 := h₂.stabOp_comp_stabEmbed_of_blockTwo (k := ZMod 2) (by rw [hc₂]; exact hB₂)
        hS hS₁ hS₂
      have hM2' : (G₂'.stabOp (ZMod 2) T'.sign p (p.succAbove (G₂.X.symm j)) (1, 1, 0, 0) ∘ₗ
          G₂'.stabOp (ZMod 2) T'.sign p (p.succAbove (G₂.X.symm j)) (0, 0, 1, 1)) ^ M = 0 := by
        rw [hc₂, hpc]; exact hM₂
      have hkey := congrArg π (Diagram.BlockTwo.rectOp_filteredStabEmbed (k := ZMod 2)
        (S := T.sign) (by rw [hc₂]; exact hB₂) hS' hM2' hX2 z)
      have hf : ∀ u, π (G₂'.filteredStabEmbed (ZMod 2) T'.sign p c j M u) =
          ((1 - B (1, 0, 1, 0) * S * B (0, 1, 0, 0)) ∘ₗ E) (Diagram.forgetExponent n u) := by
        intro u
        rw [Diagram.filteredStabEmbed, LinearMap.comp_apply, LinearMap.comp_apply, hpc,
          LinearMap.sub_apply, LinearMap.sub_apply, map_sub, Module.End.mul_apply,
          Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, π₂, hS₂π, π₂,
          Module.End.one_apply, Module.End.one_apply, Diagram.forgetExponent_stabEmbed]
      rw [hc₂, G₂'.forgetExponent_rectOp, hf, hf, G₂.forgetExponent_rectOp] at hkey
      exact hkey
    · -- the projection
      obtain ⟨z, rfl⟩ : ∃ z, π z = v := Diagram.forgetExponent_surjective v
      have hkey := congrArg (fun A : Module.End (ZMod 2) _ => π (A z))
        (hb.mul_differential (geom_sum_sub_mul_geom_sum hM₁) (geom_sum_sub_geom_sum_mul hM₁))
      beta_reduce at hkey
      rw [Module.End.mul_apply, Module.End.mul_apply] at hkey
      simp only [LinearMap.sub_apply, Module.End.mul_apply, map_sub, π₁, hS₁π, πe, hall] at hkey
      have h := congrArg R hkey
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, Module.End.one_apply,
        Module.End.mul_apply, map_sub, hRE] at h ⊢
      rw [h]
      obtain ⟨w, hw⟩ := Diagram.forgetExponent_surjective (S (B (1, 0, 1, 0) (π z)))
      have hout : E (R (π z)) - B (0, 0, 0, 1) (S (B (1, 0, 1, 0) (π z))) =
          E (R (π z) - R (B (0, 0, 0, 1) (S (B (1, 0, 1, 0) (π z))))) := by
        rw [map_sub, ← hw, he]
      have hG' := congrArg R (hG (R (π z) - R (B (0, 0, 0, 1) (S (B (1, 0, 1, 0) (π z))))))
      rw [hRE, ← hout] at hG'
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, Module.End.mul_apply, map_sub, hRE]
        at hG'
      exact hG'.symm
    · -- the composite
      obtain ⟨z, rfl⟩ := Diagram.forgetExponent_surjective v
      have hBoE : ∀ u, B (1, 0, 1, 0) (E (Diagram.forgetExponent n u)) = 0 := by
        intro u
        have h' := congrArg π (LinearMap.congr_fun hb.Bo_e (Diagram.stabEmbed (ZMod 2) q c j u))
        rwa [Module.End.mul_apply, π₁, Diagram.forgetExponent_pointProj,
          Diagram.forgetExponent_stabEmbed, removeAt_insertAt, LinearMap.zero_apply,
          map_zero] at h'
      have hRBo : ∀ u, R (B (1, 0, 1, 0) u) = 0 := by
        intro u
        obtain ⟨u, rfl⟩ := Diagram.forgetExponent_surjective u
        have h' := congrArg (fun w => R (π w)) (LinearMap.congr_fun hb.e_Bo u)
        beta_reduce at h'
        rwa [Module.End.mul_apply, Diagram.forgetExponent_pointProj, removeAt_insertAt, π₁,
          LinearMap.zero_apply, map_zero, map_zero] at h'
      have hBoBo : ∀ u, B (1, 0, 1, 0) (B (1, 0, 1, 0) u) = 0 := by
        intro u
        obtain ⟨u, rfl⟩ := Diagram.forgetExponent_surjective u
        have h' := congrArg π (LinearMap.congr_fun hb.rel_2020 u)
        rwa [Module.End.mul_apply, π₁, π₁, LinearMap.zero_apply, map_zero] at h'
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, Module.End.one_apply,
        Module.End.mul_apply, map_sub, hBoE, hRBo, hBoBo, map_zero, sub_zero, E, R,
        removeAt_insertAt]
    · -- the counts
      have hE : E (Finsupp.single x 1) ∈ Finsupp.supported (ZMod 2) (ZMod 2)
          {y : Equiv.Perm (Fin (n + 1)) | maslovSum σ x - (if p₀ = q then 1 else 0) ≤
            maslovSum (insertPoint p₀ rX σ) y} := by
        refine Finsupp.supported_mono ?_ (hE₀ σ p₀ hp₀ x)
        intro y hy
        refine le_trans (α := ℤ) (le_of_eq ?_) hy
        rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> rcases hp₀ with rfl | rfl <;>
          simp [Fin.castSucc_lt_succ.ne, Fin.castSucc_lt_succ.ne']
      rw [LinearMap.comp_apply, LinearMap.sub_apply, Module.End.one_apply]
      exact Submodule.sub_mem _ hE
        (stabTail_mem_supported _ hp₀ (insertPoint_apply_self _ _ _) M hE)
  · subst r₀
    refine ⟨(S * B (0, 1, 0, 0)) ∘ₗ E, R ∘ₗ (B (0, 0, 0, 1) * S), fun v => ?_, fun v => ?_,
      fun v => ?_, fun σ p₀ hp₀ x => ?_⟩
    · -- the homotopy into the large complex
      subst hpc
      refine rectSum_homotopy hB₂ T' hk₂ hM₂ (fun u => ?_) v
      obtain ⟨u, rfl⟩ := Diagram.forgetExponent_surjective u
      have hX2 := congrArg π (LinearMap.congr_fun (h₂.stabOp_comp_stabEmbed_of_blockTwo
        (k := ZMod 2) (by rw [hc₂]; exact hB₂) (by rw [hc₂]; exact hS) (by rw [hc₂]; exact hS₁)
        (by rw [hc₂]; exact hS₂)) u)
      simp only [hc₂, LinearMap.comp_apply, LinearMap.sub_apply] at hX2
      rw [show (0 : ℤ × ℤ × ℤ × ℤ) = (0, 0, 0, 0) from rfl, map_sub, π₂, π₂, π₂, π₂,
        Diagram.forgetExponent_stabEmbed, Diagram.forgetExponent_stabEmbed,
        G₂.forgetExponent_rectOp] at hX2
      exact hX2
    · exact (homotopyProj_facts (G₁'.stabOp (ZMod 2) T'.sign q p) hb hM₁ π₁ hS₁π hall he hG v).1
    · exact (homotopyProj_facts (G₁'.stabOp (ZMod 2) T'.sign q p) hb hM₁ π₁ hS₁π hall he hG 0).2 v
    · -- the counts
      rw [LinearMap.comp_apply]
      refine Finsupp.supported_mono ?_
        (stabHomotopy_mem_supported _ hp₀ (insertPoint_apply_self _ _ _) M (hE₀ σ p₀ hp₀ x))
      intro y hy
      refine le_trans (α := ℤ) (le_of_eq ?_) hy
      rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> rcases hp₀ with rfl | rfl <;>
        simp [Fin.castSucc_lt_succ.ne, Fin.castSucc_lt_succ.ne', sub_eq_add_neg, add_assoc]

end Grid
