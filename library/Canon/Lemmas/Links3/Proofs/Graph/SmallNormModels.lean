import Canon.Lemmas.Graph.SmallNorm.Dynkin

/-!
# The models of the graphs of small norm are the Dynkin diagrams

The classification of the connected graphs of norm at most two gives its graphs by adjacency
numbers on natural numbers or integers.  The paths, the cycles and the twigs among them are the
official Dynkin diagrams, with the same numbering of the vertices where both number them alike.

## Main results

* `Published3.Links.SmallNorm.pathAdj_eq`, `Published3.Links.SmallNorm.adj_dynkinTypeA`: the
  one-sided infinite path and the paths with finitely many vertices.
* `Published3.Links.SmallNorm.intPathAdj_eq`: the two-sided infinite path.
* `Published3.Links.SmallNorm.adj_affineDynkinA`: the cycles.
* `Published3.Links.SmallNorm.adj_threeArmTree`: every twig is a tree with three arms, one of them
  with one edge.
* `Published3.Links.SmallNorm.exists_equiv_dynkinTypeE`: the twigs of the classification.
-/

open PointedGraph SmallNormGraph

namespace Published3.Links.SmallNorm

/-- The path on the natural numbers is the infinite Dynkin diagram of type `A`. -/
theorem pathAdj_eq : pathAdj = dynkinAInfty.adj := by
  funext i j
  refine (ofSimpleGraph_adj_eq _ _ (by simp only [pathAdj]; split <;> omega) ?_).symm
  simp only [SimpleGraph.fromRel_adj, pathAdj]
  split <;> omega

/-- The path on the numbers below `n` is the Dynkin diagram `A_n`, for positive `n`. -/
theorem adj_dynkinTypeA (n : ℕ) (i j : Fin (n - 1 + 1)) :
    (dynkinTypeA n).adj i j = pathAdj i j := by
  refine ofSimpleGraph_adj_eq _ _ (by simp only [pathAdj]; split <;> omega) ?_
  simp only [SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff, pathAdj]
  split <;> omega

/-- The two-sided path on the integers is the official one. -/
theorem intPathAdj_eq : intPathAdj = dynkinAInftyInfty.adj := by
  funext i j
  refine (ofSimpleGraph_adj_eq _ _ (by simp only [intPathAdj]; split <;> omega) ?_).symm
  simp only [SimpleGraph.fromRel_adj, intPathAdj]
  split <;> omega

/-- The cycle on the numbers up to `n` is the extended Dynkin diagram of type `A` with index
`n`. -/
theorem adj_affineDynkinA (n : ℕ) (i j : Fin (n + 1)) :
    (affineDynkinA n).adj i j = cycleAdj n i j := by
  simp only [affineDynkinA, cycleAdj]
  congr 1 <;> refine if_congr ?_ rfl rfl <;>
    rw [Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.add_mod_mod] <;> exact eq_comm

/-- The path on the numbers below `p + q + 1` with a further vertex joined to `p` is the tree with
three arms of `p`, `q` and one edges. -/
theorem adj_threeArmTree (p q : ℕ) (i j : Fin (p + q + 1 + 1)) :
    (threeArmTree p q 1).adj i j = twigAdj p (p + q + 1) i j := by
  refine ofSimpleGraph_adj_eq _ _ (by simp only [twigAdj]; split <;> omega) ?_
  simp only [SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff, twigAdj]
  have := i.isLt
  have := j.isLt
  split <;> omega

/-- The path on the numbers below `n - 1` with a further vertex joined to `2` is the Dynkin diagram
`E_n`: the vertices of the path are numbered from the other end. -/
theorem exists_equiv_dynkinTypeE {n : ℕ} (hn : 4 ≤ n) :
    ∃ e : Fin (n - 4 + 2 + 1 + 1) ≃ Fin n,
      (∀ i, (e i : ℕ) = if (i : ℕ) = n - 1 then n - 1 else n - 2 - i) ∧
        ∀ i j, (dynkinTypeE n).adj i j = onFin (twigAdj 2 (n - 1)) n (e i) (e j) := by
  let f : Fin (n - 4 + 2 + 1 + 1) → Fin n := fun i =>
    ⟨if (i : ℕ) = n - 1 then n - 1 else n - 2 - i, by split_ifs <;> omega⟩
  have hf : ∀ i : Fin (n - 4 + 2 + 1 + 1), ((i : ℕ) = n - 1 ∧ (f i : ℕ) = n - 1) ∨
      ((i : ℕ) < n - 1 ∧ (f i : ℕ) = n - 2 - i) := fun i => by
    have := i.isLt
    simp only [f]
    split_ifs <;> omega
  have hinj : Function.Injective f := fun i j hij => by
    rw [Fin.ext_iff] at hij ⊢
    have := hf i
    have := hf j
    omega
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by simp; omega⟩
  refine ⟨Equiv.ofBijective f hbij, fun i => rfl, fun i j => ?_⟩
  rw [dynkinTypeE, adj_threeArmTree, Equiv.ofBijective_apply, Equiv.ofBijective_apply]
  simp only [onFin, twigAdj]
  have hi := hf i
  have hj := hf j
  generalize (f i : ℕ) = a at *
  generalize (f j : ℕ) = b at *
  refine if_congr ?_ rfl rfl
  omega

/-- The path on the numbers below `7` with a further vertex joined to `3` is the extended Dynkin
diagram of `E₇`. -/
theorem adj_affineDynkinE7 (i j : Fin 8) : affineDynkinE7.adj i j = twigAdj 3 7 i j :=
  adj_threeArmTree 3 3 i j

end Published3.Links.SmallNorm
