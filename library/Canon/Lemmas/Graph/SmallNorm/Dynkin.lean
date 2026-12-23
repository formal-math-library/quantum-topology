import Canon.Lemmas.Graph.SmallNorm.FiniteNorm
import Canon.PrincipalGraph.Dynkin

/-!
# The models of Smith's theorem and the Dynkin diagrams

The adjacency numbers of the finite, extended and infinite models are those of the Dynkin
diagrams, up to a relabelling of the vertices.

* `SmallNormGraph.Finite.underlyingIsomorphic`, `SmallNormGraph.Extended.underlyingIsomorphic`,
  `SmallNormGraph.Infinite.underlyingIsomorphic`: the translation.
-/

namespace SmallNormGraph

universe u

variable {V : Type u} (Γ : PointedGraph V)

/-- The edge count of a simple graph is `1` exactly on the adjacent pairs. -/
theorem ofSimpleGraph_adj_eq {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj] (b : W)
    {v w : W} {m : ℕ} (hm : m ≤ 1) (h : G.Adj v w ↔ m = 1) :
    (PointedGraph.ofSimpleGraph G b).adj v w = m := by
  show G.adjMatrix ℕ v w = m
  rw [SimpleGraph.adjMatrix_apply]
  split_ifs with h1
  · exact (h.1 h1).symm
  · have : m ≠ 1 := fun e => h1 (h.2 e)
    omega

variable {Γ}

/-- A relabelling turns the adjacency numbers of a model into those of a diagram. -/
theorem underlyingIsomorphic_of_iso {W W' : Type*} {B : W → W → ℕ} {D : PointedGraph W'}
    (h : Iso Γ.adj B) (e' : W ≃ W') (he' : ∀ a b, D.adj (e' a) (e' b) = B a b) :
    Γ.UnderlyingIsomorphic D := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm.trans e', fun v w => ?_⟩
  rw [Equiv.trans_apply, Equiv.trans_apply, he', ← he, e.apply_symm_apply, e.apply_symm_apply]

/-- The path with `n` vertices is `A_n`. -/
theorem underlyingIsomorphic_dynkinTypeA {n : ℕ} (hn : 1 ≤ n)
    (h : Iso Γ.adj (onFin pathAdj n)) :
    Γ.UnderlyingIsomorphic (PointedGraph.dynkinTypeA n) := by
  refine underlyingIsomorphic_of_iso h (finCongr (by omega)) fun a b => ?_
  refine ofSimpleGraph_adj_eq _ _ (by simp only [onFin, pathAdj]; split <;> omega) ?_
  simp only [SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff, finCongr_apply, Fin.val_cast, onFin,
    pathAdj]
  split <;> omega

/-- The fork with `n` vertices is `D_n`. -/
theorem underlyingIsomorphic_dynkinTypeD {n : ℕ} (hn : 4 ≤ n)
    (h : Iso Γ.adj (onFin forkAdj n)) :
    Γ.UnderlyingIsomorphic (PointedGraph.dynkinTypeD n) := by
  refine underlyingIsomorphic_of_iso h (Fin.revPerm.trans (finCongr (by omega))) fun a b => ?_
  refine ofSimpleGraph_adj_eq _ _ (by simp only [onFin, forkAdj]; split <;> omega) ?_
  simp only [SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff, Equiv.trans_apply, Fin.revPerm_apply,
    finCongr_apply, Fin.val_cast, Fin.val_rev, onFin, forkAdj]
  have := a.isLt
  have := b.isLt
  split <;> omega

/-- **The finite models are the diagrams `A`, `D`, `E`.** -/
theorem Finite.underlyingIsomorphic (h : Finite Γ.adj) :
    (∃ n, 1 ≤ n ∧ Γ.UnderlyingIsomorphic (PointedGraph.dynkinTypeA n)) ∨
      (∃ n, 4 ≤ n ∧ Γ.UnderlyingIsomorphic (PointedGraph.dynkinTypeD n)) ∨
      Γ.UnderlyingIsomorphic (PointedGraph.dynkinTypeE 6) ∨
      Γ.UnderlyingIsomorphic (PointedGraph.dynkinTypeE 7) ∨
      Γ.UnderlyingIsomorphic (PointedGraph.dynkinTypeE 8) := by
  rcases h with ⟨n, hn, h⟩ | ⟨n, hn, h⟩ | h | h | h
  · exact .inl ⟨n, hn, underlyingIsomorphic_dynkinTypeA hn h⟩
  · exact .inr (.inl ⟨n, hn, underlyingIsomorphic_dynkinTypeD hn h⟩)
  · refine .inr (.inr (.inl ?_))
    refine underlyingIsomorphic_of_iso h (Equiv.ofBijective (![4, 3, 2, 1, 0, 5] :
      Fin 6 → Fin (6 - 4 + 2 + 1 + 1)) (by decide)) ?_
    decide
  · refine .inr (.inr (.inr (.inl ?_)))
    refine underlyingIsomorphic_of_iso h (Equiv.ofBijective (![5, 4, 3, 2, 1, 0, 6] :
      Fin 7 → Fin (7 - 4 + 2 + 1 + 1)) (by decide)) ?_
    decide
  · refine .inr (.inr (.inr (.inr ?_)))
    refine underlyingIsomorphic_of_iso h (Equiv.ofBijective (![6, 5, 4, 3, 2, 1, 0, 7] :
      Fin 8 → Fin (8 - 4 + 2 + 1 + 1)) (by decide)) ?_
    decide

/-- The cycle is the extended `A_n`. -/
theorem underlyingIsomorphic_affineDynkinA {n : ℕ} (h : Iso Γ.adj (onFin (cycleAdj n) (n + 1))) :
    Γ.UnderlyingIsomorphic (PointedGraph.affineDynkinA n) := by
  refine underlyingIsomorphic_of_iso h (Equiv.refl _) fun a b => ?_
  simp only [Equiv.refl_apply, PointedGraph.affineDynkinA, onFin, cycleAdj]
  congr 1 <;> refine if_congr ?_ rfl rfl <;>
    rw [Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.add_mod_mod] <;> exact eq_comm

/-- The edges of the path forked at both ends. -/
theorem forkTwoAdj_eq_one_iff {n a b : ℕ} :
    forkTwoAdj n a b = 1 ↔
      (a < n ∧ b < n ∧ ((a + 1 = b ∧ 1 ≤ a) ∨ (b + 1 = a ∧ 1 ≤ b) ∨ (a = 0 ∧ b = 2) ∨
        (a = 2 ∧ b = 0))) ∨ ((a + 2 = n ∧ b = n) ∨ (b + 2 = n ∧ a = n)) := by
  unfold forkTwoAdj forkAdj
  by_cases hlt : a < n ∧ b < n
  · rw [if_pos hlt]
    split_ifs with hc
    · exact iff_of_true rfl (.inl ⟨hlt.1, hlt.2, hc⟩)
    · refine iff_of_false not_false fun h => ?_
      rcases h with ⟨-, -, h⟩ | h
      · exact hc h
      · omega
  · rw [if_neg hlt]
    split_ifs with hc
    · exact iff_of_true rfl (.inr hc)
    · refine iff_of_false not_false fun h => ?_
      rcases h with ⟨h1, h2, -⟩ | h
      · exact hlt ⟨h1, h2⟩
      · exact hc h

/-- The relabelling of the path forked at both ends that fits the extended `D_n`. -/
theorem underlyingIsomorphic_affineDynkinD {n : ℕ} (hn : 4 ≤ n)
    (h : Iso Γ.adj (onFin (forkTwoAdj n) (n + 1))) :
    Γ.UnderlyingIsomorphic (PointedGraph.affineDynkinD n) := by
  let f : Fin (n + 1) → Fin (n + 1) := fun i =>
    ⟨if (i : ℕ) = 0 then 0 else if (i : ℕ) = 1 then n else (i : ℕ) - 1, by
      have := i.isLt; split_ifs <;> omega⟩
  have hf : ∀ i : Fin (n + 1), ((i : ℕ) = 0 ∧ (f i : ℕ) = 0) ∨ ((i : ℕ) = 1 ∧ (f i : ℕ) = n) ∨
      (2 ≤ (i : ℕ) ∧ (f i : ℕ) + 1 = i) := fun i => by
    simp only [f]; split_ifs <;> omega
  have hinj : Function.Injective f := fun a b hab => by
    rw [Fin.ext_iff] at hab ⊢
    have := hf a
    have := hf b
    have := a.isLt
    have := b.isLt
    omega
  refine underlyingIsomorphic_of_iso h (Equiv.ofBijective f
    ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩) fun a b => ?_
  change (PointedGraph.affineDynkinD n).adj (f a) (f b) = onFin (forkTwoAdj n) (n + 1) a b
  have hle : onFin (forkTwoAdj n) (n + 1) a b ≤ 1 := by
    unfold onFin forkTwoAdj forkAdj; split_ifs <;> omega
  refine ofSimpleGraph_adj_eq _ _ hle ?_
  have hiff := forkTwoAdj_eq_one_iff (n := n) (a := (a : ℕ)) (b := (b : ℕ))
  change _ ↔ forkTwoAdj n a b = 1
  rw [hiff]
  have ha := hf a
  have hb := hf b
  have := a.isLt
  have := b.isLt
  simp only [SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff]
  generalize (f a : ℕ) = x at *
  generalize (f b : ℕ) = y at *
  rcases ha with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
    rcases hb with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;> omega

/-- **The extended models are the extended diagrams.** -/
theorem Extended.underlyingIsomorphic (h : Extended Γ.adj) :
    (∃ n, 1 ≤ n ∧ Γ.UnderlyingIsomorphic (PointedGraph.affineDynkinA n)) ∨
      (∃ n, 4 ≤ n ∧ Γ.UnderlyingIsomorphic (PointedGraph.affineDynkinD n)) ∨
      Γ.UnderlyingIsomorphic PointedGraph.affineDynkinE6 ∨
      Γ.UnderlyingIsomorphic PointedGraph.affineDynkinE7 ∨
      Γ.UnderlyingIsomorphic PointedGraph.affineDynkinE8 := by
  rcases h with ⟨n, hn, h⟩ | ⟨n, hn, h⟩ | h | h | h
  · exact .inl ⟨n, hn, underlyingIsomorphic_affineDynkinA h⟩
  · exact .inr (.inl ⟨n, hn, underlyingIsomorphic_affineDynkinD hn h⟩)
  · exact .inr (.inr (.inl (underlyingIsomorphic_of_iso h (Equiv.refl _) (by decide))))
  · exact .inr (.inr (.inr (.inl (underlyingIsomorphic_of_iso h (Equiv.refl _) (by decide)))))
  · refine .inr (.inr (.inr (.inr ?_)))
    refine underlyingIsomorphic_of_iso h (Equiv.ofBijective (![7, 6, 5, 4, 3, 2, 1, 0, 8] :
      Fin 9 → Fin 9) (by decide)) ?_
    decide

/-- **The infinite models are the infinite diagrams.** -/
theorem Infinite.underlyingIsomorphic (h : Infinite Γ.adj) :
    Γ.UnderlyingIsomorphic PointedGraph.dynkinAInfty ∨
      Γ.UnderlyingIsomorphic PointedGraph.dynkinAInftyInfty ∨
      Γ.UnderlyingIsomorphic PointedGraph.dynkinDInfty := by
  rcases h with h | h | h
  · refine .inl (underlyingIsomorphic_of_iso h (Equiv.refl _) fun a b => ?_)
    refine ofSimpleGraph_adj_eq _ _ (by simp only [pathAdj]; split <;> omega) ?_
    simp only [SimpleGraph.fromRel_adj, Equiv.refl_apply, pathAdj]
    split <;> omega
  · refine .inr (.inl (underlyingIsomorphic_of_iso h (Equiv.refl _) fun a b => ?_))
    refine ofSimpleGraph_adj_eq _ _ (by simp only [intPathAdj]; split <;> omega) ?_
    simp only [SimpleGraph.fromRel_adj, Equiv.refl_apply, intPathAdj]
    split <;> omega
  · refine .inr (.inr (underlyingIsomorphic_of_iso h (Equiv.refl _) fun a b => ?_))
    refine ofSimpleGraph_adj_eq _ _ (by simp only [forkAdj]; split <;> omega) ?_
    simp only [SimpleGraph.fromRel_adj, Equiv.refl_apply, forkAdj]
    split <;> omega

end SmallNormGraph
