/-
The counts weighted by cells on the two copies inside the complex of a merged block.
-/
import Canon.Lemmas.Grid.Torsion.MergedBlock
import Canon.Lemmas.Grid.Torsion.SplitBlockWeight

/-!
# Cell weights on a merged block

The complex of a merged block contains two copies of the complex of the diagram.  The count
weighted by an old cell acts on both as the weighted count of the diagram, up to homotopy; the
count weighted by the south-west square carries the first copy to the second and kills the
second.

## Main definitions

* `Grid.Diagram.blockWeight`: the weighted count without marks.

## Main results

* `Grid.Diagram.exists_blockWeight_homotopy`: the old cells.
* `Grid.Diagram.blockWeight_square`, `Grid.Diagram.blockOp_one_blockSnd`,
  `Grid.Diagram.exists_blockOp_one_blockFst_homotopy`: the south-west square.
-/

open Finset MonomialGenerators

namespace Grid

namespace Diagram

variable {n : ℕ} (G : Diagram n) (H : Diagram (n + 1)) (c : Fin n)

/-- The count of the rectangles without marks weighted by the sum of `f` over their cells. -/
noncomputable def blockWeight (f : Fin (n + 1) × Fin (n + 1) → ZMod 2) :
    Gens (n + 1) →ₗ[ZMod 2] Gens (n + 1) :=
  H.markedCellOp (G.blockMarks c) (c.castSucc, (G.X c).castSucc) c.succ f (0, 0) +
    H.markedCellOp (G.blockMarks c) (c.castSucc, (G.X c).castSucc) c.succ f (0, 1)

/-- The south-west square weighs the count through it. -/
theorem blockWeight_square :
    G.blockWeight H c (Pi.single (c.castSucc, (G.X c).castSucc) 1) = G.blockOp H c (0, 1) := by
  refine lhom_ext_single_one fun x μ => ?_
  rw [blockWeight, LinearMap.add_apply, markedCellOp_single, markedCellOp_single, blockOp,
    markedOp, weightedChainOp_single, weightedChainOp_single, weightedChainOp_single,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [if_neg fun h => one_ne_zero (h.2.symm.trans (congrArg Prod.snd h.1)), zero_add]
  exact if_congr (and_iff_left_of_imp fun h => congrArg Prod.snd h) rfl rfl

/-- The rectangles through the south-west square kill the second inclusion. -/
theorem blockOp_one_blockSnd (u : Gens n) : G.blockOp H c (0, 1) (G.blockSnd H c u) = 0 :=
  G.blockOp_eq_zero_of_mem_pointComplement H c (G.blockOp_one_mem_pointComplement H c _ _)

variable {H} (hO : H.O = insertPoint c.succ (G.X c).castSucc G.O)

/-- The image of an old cell: off the new column and the row of the blocked square. -/
def blockCell (q : Fin n × Fin n) : Fin (n + 1) × Fin (n + 1) :=
  (c.succ.succAbove q.1, (G.X c).castSucc.succAbove q.2)

include hO in
/-- The weighted count on an included chain, at the point. -/
theorem filter_blockWeight_stabEmbed (q : Fin n × Fin n) (u : Gens n) :
    Finsupp.filter
        (fun g : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ) => g.1 c.succ = (G.X c).succ)
        (G.blockWeight H c (Pi.single (G.blockCell c q) 1)
          (stabEmbed (ZMod 2) c.succ c (G.X c) u)) =
      stabEmbed (ZMod 2) c.succ c (G.X c) (G.cellOp ∅ (Pi.single q 1) u) := by
  have hp : ((c.succ : Fin (n + 1)) : ℕ) + 1 = (c.succ.succAbove c : ℕ) ∨
      ((c.succ.succAbove c : Fin (n + 1)) : ℕ) + 1 = (c.succ : Fin (n + 1)) :=
    Or.inr (by simp [Fin.succAbove_succ_self])
  have hr : ((G.X c).succ = (G.X c).castSucc ∧ (G.X c).castSucc = (G.X c).succ) ∨
      (((G.X c).succ : Fin (n + 1)) = (G.X c).succ ∧
        ((G.X c).castSucc : Fin (n + 1)) = (G.X c).castSucc) := Or.inr ⟨rfl, rfl⟩
  have hO₁ : ∀ i, H.O (c.succ.succAbove i) = splitRow (G.X c) (G.X c).succ (G.O i) := fun i => by
    rw [hO, insertPoint_apply_succAbove, succAbove_castSucc_eq_splitRow]
  have hOp : H.O c.succ = (G.X c).castSucc := by rw [hO, insertPoint_apply_self]
  have hσ : ∀ i, G.blockMarks c (c.succ.succAbove i) = splitRow (G.X c) (G.X c).succ (G.X i) :=
    fun i => by rw [blockMarks, insertPoint_apply_succAbove, succAbove_castSucc_eq_splitRow]
  have hσp : G.blockMarks c c.succ = (G.X c).castSucc := insertPoint_apply_self _ _ _
  have hPQ : ∀ x a b, colChain x a b c (G.X c) = 0 →
      ((fun i => Function.uncurry (colChain (insertPoint c.succ (G.X c).succ x)
          (c.succ.succAbove a) (c.succ.succAbove b)) (i, G.blockMarks c i)) = 0 ∧
        Function.uncurry (colChain (insertPoint c.succ (G.X c).succ x) (c.succ.succAbove a)
          (c.succ.succAbove b)) (G.blockCell c q) = 1 ↔
      (fun i => Function.uncurry (colChain x a b) (i, G.X i)) = 0 ∧
        Function.uncurry (colChain x a b) q = 1) := by
    intro x a b h0
    refine and_congr ?_ ?_
    · simp only [funext_iff, Function.uncurry_apply_pair, Pi.zero_apply]
      rw [Fin.forall_iff_succAbove c.succ, hσp,
        colChain_insertPoint x a b (Or.inr ⟨rfl, rfl⟩) (Or.inl (Fin.succAbove_succ_self _).symm),
        h0, and_iff_right rfl]
      refine forall_congr' fun i => ?_
      rw [hσ, colChain_insertPoint x a b (Or.inl rfl) (splitRow_eq _ (Or.inr rfl) _)]
    · obtain ⟨q₁, q₂⟩ := q
      simp only [blockCell, Function.uncurry_apply_pair]
      rw [succAbove_castSucc_eq_splitRow,
        colChain_insertPoint x a b (Or.inl rfl) (splitRow_eq _ (Or.inr rfl) _)]
  have hsum : G.cellOp ∅ (Pi.single q 1) = G.weightedChainOp (ZMod 2) ∅ (fun _ => 1)
      (fun r => (fun i => r.chain (i, G.X i)) = 0 ∧ r.chain q = 1) RectB.chain := by
    refine lhom_ext_single_one fun x μ => ?_
    rw [cellOp, markOp_single, weightedChainOp_single]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [if_true, markTerm_eq_ite, chainWeight_single, chainTermOn]
    rcases r.rect.chain_eq_zero_or_eq_one q with e | e <;>
      simp [e, ChainCond]
  have hblock : G.blockWeight H c (Pi.single (G.blockCell c q) 1) =
      H.weightedChainOp (ZMod 2) ∅ (fun _ => 1)
        (fun r => (fun i => r.chain (i, G.blockMarks c i)) = 0 ∧ r.chain (G.blockCell c q) = 1)
        (fun r => Function.update r.chain (c.succ, H.O c.succ) 0) := by
    refine lhom_ext_single_one fun x μ => ?_
    rw [blockWeight, LinearMap.add_apply, markedCellOp_single, markedCellOp_single,
      weightedChainOp_single, weightedChainOp_single, weightedChainOp_single,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hv : (fun i => r.rect.chain (i, G.blockMarks c i)) = 0 ∧
        r.rect.chain (G.blockCell c q) = 1
    · rw [if_pos hv]
      rcases r.rect.chain_eq_zero_or_eq_one (c.castSucc, (G.X c).castSucc) with e | e
      · rw [if_pos ⟨Prod.ext hv.1 e, hv.2⟩,
          if_neg fun h' => zero_ne_one (e.symm.trans (congrArg Prod.snd h'.1)), add_zero]
      · rw [if_neg fun h' => one_ne_zero (e.symm.trans (congrArg Prod.snd h'.1)),
          if_pos ⟨Prod.ext hv.1 e, hv.2⟩, zero_add]
    · rw [if_neg hv, if_neg fun h' => hv ⟨congrArg Prod.fst h'.1, h'.2⟩,
        if_neg fun h' => hv ⟨congrArg Prod.fst h'.1, h'.2⟩, add_zero]
  rw [hblock, hsum]
  exact filter_weightedChainOp_stabEmbed hr hp hO₁ hOp
    (P := fun ch => (fun i => ch (i, G.blockMarks c i)) = 0 ∧ ch (G.blockCell c q) = 1)
    (Q := fun ch => (fun i => ch (i, G.X i)) = 0 ∧ ch q = 1) hPQ
    (fun x a b h => congrFun h.1 c) u

include hO in
/-- **The old cells on the two copies.**  Up to homotopy the count weighted by an old cell acts on
both inclusions as the weighted count of the diagram. -/
theorem exists_blockWeight_homotopy (q : Fin n × Fin n) :
    ∃ L₁ L₂ : Gens n →ₗ[ZMod 2] Gens (n + 1),
      (∀ i z, L₁ (mulVar (ZMod 2) _ i z) = mulVar (ZMod 2) _ (c.succ.succAbove i) (L₁ z)) ∧
      (∀ i z, L₂ (mulVar (ZMod 2) _ i z) = mulVar (ZMod 2) _ (c.succ.succAbove i) (L₂ z)) ∧
      (∀ u, G.blockWeight H c (Pi.single (G.blockCell c q) 1) (G.blockFst H c u) +
          G.blockFst H c (G.cellOp ∅ (Pi.single q 1) u) =
        G.blockPart H c 0 (L₁ u) + L₁ (G.countOp (ZMod 2) ∅ 0 u)) ∧
      ∀ u, G.blockWeight H c (Pi.single (G.blockCell c q) 1) (G.blockSnd H c u) +
          G.blockSnd H c (G.cellOp ∅ (Pi.single q 1) u) =
        G.blockPart H c 0 (L₂ u) + L₂ (G.countOp (ZMod 2) ∅ 0 u) := by
  have hn : 2 ≤ n + 1 := by have := c.isLt; omega
  obtain ⟨f, hf⟩ : ∃ f, f = (Pi.single (G.blockCell c q) 1 :
    Fin (n + 1) × Fin (n + 1) → ZMod 2) := ⟨_, rfl⟩
  rw [← hf]
  let s := stabEmbed (ZMod 2) c.succ c (G.X c)
  let Cf := H.markedCellOp (G.blockMarks c) (c.castSucc, (G.X c).castSucc) c.succ f (0, 1)
  let Kf := H.markedCellOp (G.blockMarks c) (c.castSucc, (G.X c).castSucc) c.succ f
      (Pi.single c.succ 1, 0) +
    H.markedCellOp (G.blockMarks c) (c.castSucc, (G.X c).castSucc) c.succ f
      (Pi.single c.succ 1, 1)
  let R := G.blockWeight H c f
  let d := G.blockPart H c 0
  let K := G.blockPart H c (Pi.single c.succ 1)
  have hCf : ∀ z ∈ pointComplement (ZMod 2) c.succ (G.X c).succ, Cf z = 0 := fun z hz =>
    H.weightedChainOp_eq_zero_of_supported ∅ _ _ _ (A := {x | x c.succ ≠ (G.X c).succ})
      (fun r hr hs => hs (((G.blockMarks_diagonals c).emptyRect r).2.2.1
        (congrFun (congrArg Prod.fst hr) c.castSucc) (congrFun (congrArg Prod.fst hr) c.succ)
        (Or.inr (congrArg Prod.snd hr))).1) hz
  -- maps killing the states off the point see only the part at the point
  have hfilter : ∀ (φ : Gens (n + 1) →ₗ[ZMod 2] Gens (n + 1)) (w : Gens (n + 1)) (u : Gens n),
      (∀ z ∈ pointComplement (ZMod 2) c.succ (G.X c).succ, φ z = 0) →
      Finsupp.filter (fun g : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ) =>
        g.1 c.succ = (G.X c).succ) w = s u → φ w = φ (s u) := by
    intro φ w u hφ hw
    rw [← Finsupp.filter_add_filter_not w
      (fun g : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ) => g.1 c.succ = (G.X c).succ),
      map_add, hw, add_eq_left]
    refine hφ _ ?_
    rw [pointComplement, Finsupp.mem_supported]
    intro g hg
    rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hg
    exact hg.2
  -- the second inclusion
  have hA : ∀ u, R (G.blockSnd H c u) + G.blockSnd H c (G.cellOp ∅ (Pi.single q 1) u) =
      d ((Cf ∘ₗ s) u) + (Cf ∘ₗ s) (G.countOp (ZMod 2) ∅ 0 u) := fun u => by
    have h := LinearMap.congr_fun (H.markedCellOp_comm_cell (G.blockMarks c)
      (c.castSucc, (G.X c).castSucc) c.succ f hn) (s u)
    change R (G.blockOp H c (0, 1) (s u)) + G.blockOp H c (0, 1) (R (s u)) =
      d (Cf (s u)) + Cf (d (s u)) at h
    rw [hfilter (G.blockOp H c (0, 1)) (R (s u)) _
      (fun z hz => G.blockOp_eq_zero_of_mem_pointComplement H c hz)
      (by subst hf; exact G.filter_blockWeight_stabEmbed c hO q u),
      hfilter Cf (d (s u)) _ hCf (G.filter_blockPart_stabEmbed c hO 0 0 (fun _ => rfl) rfl rfl c
        u).1] at h
    exact h
  -- the blocked mark weighs nothing
  have hrow : ∑ a, f (a, G.blockMarks c c.succ) = 0 := Finset.sum_eq_zero fun a _ => by
    rw [hf, blockMarks, insertPoint_apply_self, Pi.single_eq_of_ne]
    exact fun h => Fin.succAbove_ne (G.X c).castSucc q.2 (congrArg Prod.snd h).symm
  have hcol : ∑ b, f (c.succ, b) = 0 := Finset.sum_eq_zero fun b _ => by
    rw [hf, Pi.single_eq_of_ne]
    exact fun h => Fin.succAbove_ne c.succ q.1 (congrArg Prod.fst h).symm
  have hK : ∀ w, R (K w) + K (R w) + (d (Kf w) + Kf (d w)) = 0 := fun w => by
    have h := LinearMap.congr_fun (H.markedCellOp_comm_mark (G.blockMarks c)
      (c.castSucc, (G.X c).castSucc) c.succ f hn c.succ) w
    rw [hrow, hcol, zero_smul, zero_smul, add_zero, LinearMap.zero_apply] at h
    exact h
  have hR : ∀ i z, Cf (mulVar (ZMod 2) _ i z) = mulVar (ZMod 2) _ i (Cf z) ∧
      Kf (mulVar (ZMod 2) _ i z) = mulVar (ZMod 2) _ i (Kf z) := fun i z => by
    have e : ∀ α, H.markedCellOp (G.blockMarks c) (c.castSucc, (G.X c).castSucc) c.succ f α
        (mulVar (ZMod 2) _ i z) = mulVar (ZMod 2) _ i
          (H.markedCellOp (G.blockMarks c) (c.castSucc, (G.X c).castSucc) c.succ f α z) :=
      fun α => (LinearMap.congr_fun (H.mulVar_comp_markedCellOp (G.blockMarks c)
        (c.castSucc, (G.X c).castSucc) c.succ f α i) z).symm
    exact ⟨e _, by simp only [Kf, LinearMap.add_apply, e, map_add]⟩
  refine ⟨K ∘ₗ Cf ∘ₗ s + Kf ∘ₗ G.blockSnd H c, Cf ∘ₗ s, fun i z => ?_, fun i z => ?_,
    fun u => ?_, hA⟩
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, s, K, stabEmbed_mulVar, hR,
      G.blockPart_mulVar, G.blockSnd_mulVar, map_add]
  · simp only [LinearMap.comp_apply, s, stabEmbed_mulVar, hR]
  · have h1 := hK (G.blockSnd H c u)
    have h2 := congrArg K (hA u)
    rw [map_add, map_add, G.blockPart_self_comm_apply hO] at h2
    have h3 : d (G.blockSnd H c u) = G.blockSnd H c (G.countOp (ZMod 2) ∅ 0 u) :=
      G.blockPart_zero_blockSnd hO u
    rw [h3] at h1
    rw [← sub_eq_zero, ZModModule.sub_eq_add]
    have h4 := congrArg₂ (· + ·) h1 h2
    simp only [zero_add] at h4
    simp only [blockFst, LinearMap.comp_apply, LinearMap.add_apply, map_add]
    rw [← sub_eq_zero, ZModModule.sub_eq_add] at h4
    refine Eq.trans ?_ h4
    rw [← sub_eq_zero, ZModModule.sub_eq_add]
    simp only [LinearMap.comp_apply, K, R, d]
    abel_nf
    simp [two_zsmul, ZModModule.add_self]

include hO in
/-- **The south-west square on the first copy.**  Up to homotopy the rectangles through it carry
the first inclusion to the second. -/
theorem exists_blockOp_one_blockFst_homotopy :
    ∃ L : Gens n →ₗ[ZMod 2] Gens (n + 1),
      (∀ i z, L (mulVar (ZMod 2) _ i z) = mulVar (ZMod 2) _ (c.succ.succAbove i) (L z)) ∧
      ∀ u, G.blockOp H c (0, 1) (G.blockFst H c u) + G.blockSnd H c u =
        G.blockPart H c 0 (L u) + L (G.countOp (ZMod 2) ∅ 0 u) := by
  refine ⟨G.blockOp H c (Pi.single c.succ 1, 1) ∘ₗ G.blockSnd H c, fun i z => ?_, fun u => ?_⟩
  · simp only [LinearMap.comp_apply, G.blockSnd_mulVar, G.blockOp_mulVar]
  · have h := LinearMap.congr_fun (G.blockPart_self_comm hO).2 (G.blockSnd H c u)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      G.blockOp_one_blockSnd, map_zero, zero_add, G.blockPart_zero_blockSnd hO] at h
    simp only [blockFst, LinearMap.comp_apply]
    rw [← sub_eq_zero, ZModModule.sub_eq_add]
    nth_rewrite 2 [← h]
    abel_nf
    simp [two_zsmul, ZModModule.add_self]

end Diagram

end Grid
