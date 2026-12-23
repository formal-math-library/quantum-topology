/-
The counts weighted by an old cell on the complex of a small unknot against that of a blocked cell.
-/
import Canon.Lemmas.Grid.Torsion.MarkedWeight
import Canon.Lemmas.Grid.Torsion.SplitBlock

/-!
# Cell weights and the inclusion of the split block

On the states through the point of a block carrying a small unknot, the count weighted by a cell
off the inserted column and row is the included weighted count without marks of the merged grid.

## Main results

* `Grid.Diagram.markedCellOp_single`: a count weighted by one cell is a count with a condition.
* `Grid.Diagram.IsSplitBlock.cellOp_single_stabEmbed`: the intertwining.
-/

open MonomialGenerators

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- A count weighted by one cell counts the rectangles through it. -/
theorem markedCellOp_single (H : Diagram n) (σ : Equiv.Perm (Fin n)) (z : Fin n × Fin n)
    (p : Fin n) (q : Fin n × Fin n) (α : (Fin n → ℤ) × ℤ) :
    H.markedCellOp σ z p (Pi.single q 1) α = H.weightedChainOp (ZMod 2) ∅ (fun _ => 1)
      (fun r => markKind σ z r.chain = α ∧ r.chain q = 1)
      (fun r => Function.update r.chain (p, H.O p) 0) := by
  refine lhom_ext_single_one fun x m => ?_
  rw [markedCellOp, weightedChainOp_single, weightedChainOp_single]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [chainWeight_single]
  rcases r.rect.chain_eq_zero_or_eq_one q with hq | hq <;> simp [hq]

namespace IsSplitBlock

variable {G : Diagram n} {σ : Equiv.Perm (Fin n)} {G' : Diagram (n + 1)} {c j : Fin n}

/-- **The inclusion and the counts weighted by a cell.**  On an included chain the count weighted
by a cell off the inserted column and row is the included count, weighted by the old cell, of the
rectangles without marks. -/
theorem cellOp_single_stabEmbed (h : IsSplitBlock G σ G' c j) (z q : Fin n × Fin n) (u : Gens n) :
    G'.cellOp ∅ (Pi.single (c.succ.succAbove q.1, j.succ.succAbove q.2) 1)
        (stabEmbed (ZMod 2) c.castSucc c j u) =
      stabEmbed (ZMod 2) c.castSucc c j
        ((G.markedCellOp σ z c (Pi.single q 1) (0, 0) +
          G.markedCellOp σ z c (Pi.single q 1) (0, 1)) u) := by
  obtain ⟨hr, hp, -, -⟩ := adjacent c j
  set q' : Fin (n + 1) × Fin (n + 1) := (c.succ.succAbove q.1, j.succ.succAbove q.2)
  have hsu := stabEmbed_mem_pointSubmodule (k := ZMod 2) c.castSucc c j u
  have h01 := G'.weightedChainOp_eq_zero_of_supported ∅ (fun _ => (1 : ZMod 2))
    (fun r => markKind G'.X (c.castSucc, G'.O c.castSucc) r.chain = (0, 1) ∧ r.chain q' = 1)
    (fun r => Function.update r.chain (c.castSucc, G'.O c.castSucc) 0)
    (A := {x | x c.succ = j.succ})
    (fun r hr' hs => by
      have h1 := ((h.isBlockDiagonals.emptyRect r).1 hs).1
      have h2 : r.rect.chain (c.castSucc, G'.O c.castSucc) = 1 := congrArg Prod.snd hr'.1
      omega) hsu
  rw [G'.cellOp_eq_markedCellOp_add c.castSucc, LinearMap.add_apply, LinearMap.comp_apply,
    markedCellOp_single, markedCellOp_single, h01, map_zero, add_zero]
  have hcorner : ∀ x a b, colChain x a b c j = 0 → ∀ {i' r' : Fin (n + 1)},
      (i' = c.castSucc ∨ i' = c.succ) → (r' = j.castSucc ∨ r' = j.succ) →
      colChain (insertPoint c.succ j.succ x) (c.succ.succAbove a) (c.succ.succAbove b) i' r' =
        0 := by
    intro x a b h0 i' r' hi' hr'
    rw [← h0]
    refine colChain_insertPoint x a b ?_ ?_
    · rcases hi' with rfl | rfl
      · exact Or.inl (Fin.succAbove_succ_self c).symm
      · exact Or.inr ⟨rfl, rfl⟩
    · rcases hr' with rfl | rfl
      · exact Or.inl (Fin.succAbove_succ_self j).symm
      · exact Or.inr ⟨rfl, rfl⟩
  have hPQ : ∀ x a b, colChain x a b c j = 0 →
      ((markKind G'.X (c.castSucc, G'.O c.castSucc) (Function.uncurry (colChain
          (insertPoint c.succ j.succ x) (c.succ.succAbove a) (c.succ.succAbove b))) = (0, 0) ∧
        Function.uncurry (colChain (insertPoint c.succ j.succ x) (c.succ.succAbove a)
          (c.succ.succAbove b)) q' = 1) ↔
      ((fun i => Function.uncurry (colChain x a b) (i, σ i)) = 0 ∧
        Function.uncurry (colChain x a b) q = 1)) := by
    intro x a b h0
    refine and_congr ?_ ?_
    · simp only [markKind, Prod.mk.injEq, Function.uncurry_apply_pair, funext_iff, Pi.zero_apply]
      rw [hcorner x a b h0 (Or.inl rfl) (Or.inr h.O_left), and_iff_left rfl,
        Fin.forall_iff_succAbove c.castSucc, hcorner x a b h0 (Or.inl rfl) (Or.inl h.X_left),
        and_iff_right rfl]
      refine forall_congr' fun i => ?_
      rcases eq_or_ne i c with rfl | hi
      · rw [Fin.succAbove_castSucc_self, hcorner x a b h0 (Or.inr rfl) (Or.inr h.X_right),
          h.mark, h0]
      · rw [h.colChain_insertPoint_mark x a b hi]
    · simp only [q', Function.uncurry_apply_pair]
      rw [colChain_insertPoint x a b (Or.inl rfl) (Or.inl rfl),
        ← Function.uncurry_apply_pair (f := colChain x a b)]
  have key := filter_weightedChainOp_stabEmbed hr hp h.O_succAbove h.O_left
    (P := fun ch => markKind G'.X (c.castSucc, G'.O c.castSucc) ch = (0, 0) ∧ ch q' = 1)
    (Q := fun ch => (fun i => ch (i, σ i)) = 0 ∧ ch q = 1) hPQ
    (fun x a b hx => by simpa [h.mark] using congrFun hx.1 c) u
  have hsum : G.markedCellOp σ z c (Pi.single q 1) (0, 0) +
      G.markedCellOp σ z c (Pi.single q 1) (0, 1) =
      G.weightedChainOp (ZMod 2) ∅ (fun _ => 1)
        (fun r => (fun i => r.chain (i, σ i)) = 0 ∧ r.chain q = 1) RectB.chain := by
    refine lhom_ext_single_one fun x m => ?_
    rw [markedCellOp_single, markedCellOp_single, LinearMap.add_apply, weightedChainOp_single,
      weightedChainOp_single, weightedChainOp_single, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hv : (fun i => r.rect.chain (i, σ i)) = 0 ∧ r.rect.chain q = 1
    · have h1 : r.rect.chain (c, j) = 0 := by simpa [h.mark] using congrFun hv.1 c
      rw [if_pos hv, h.O_mark, Function.update_eq_self_iff.2 h1.symm]
      rcases r.rect.chain_eq_zero_or_eq_one z with e | e
      · rw [if_pos ⟨Prod.ext hv.1 e, hv.2⟩,
          if_neg fun h' => zero_ne_one (e.symm.trans (congrArg Prod.snd h'.1)), add_zero]
      · rw [if_neg fun h' => one_ne_zero (e.symm.trans (congrArg Prod.snd h'.1)),
          if_pos ⟨Prod.ext hv.1 e, hv.2⟩, zero_add]
    · rw [if_neg hv, if_neg fun h' => hv ⟨congrArg Prod.fst h'.1, h'.2⟩,
        if_neg fun h' => hv ⟨congrArg Prod.fst h'.1, h'.2⟩, add_zero]
  rw [hsum]
  refine Eq.trans (Eq.symm ?_) key
  refine (Finsupp.filter_eq_self_iff _ _).2 fun g hg => ?_
  have hmem := G'.weightedChainOp_mem_supported ∅ (fun _ => (1 : ZMod 2))
    (fun r => markKind G'.X (c.castSucc, G'.O c.castSucc) r.chain = (0, 0) ∧ r.chain q' = 1)
    (fun r => Function.update r.chain (c.castSucc, G'.O c.castSucc) 0)
    (A := {x | x c.succ = j.succ}) (A' := {x | x c.succ = j.succ})
    (fun r hr' hs => (h.isBlockDiagonals.emptyRect r).2.2.2.2.2
      (congrFun (congrArg Prod.fst hr'.1) c.castSucc) (congrFun (congrArg Prod.fst hr'.1) c.succ)
      hs) hsu
  rw [Finsupp.mem_supported] at hmem
  exact hmem (Finsupp.mem_support_iff.2 hg)

end IsSplitBlock

end Diagram

end Grid
