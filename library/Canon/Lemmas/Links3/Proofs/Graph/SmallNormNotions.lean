import Canon.Lemmas.Checks.AffineDynkin
import Canon.Lemmas.Links3.Graph.SpokeGraph
import Canon.Published3.Graph.ExtendedDynkin
import Canon.Published3.Graph.SubadditiveFunction

/-!
# The notions of the classification of graphs of small norm

The classification of the connected graphs of norm at most two works with adjacency numbers, with
coordinates of the trees that have at most one branch vertex, and with positive vectors.  These are
the official extended and infinite Dynkin diagrams, spoke graphs, and subadditive and superadditive
functions.

## Main results

* `Published3.Links.SmallNormNotions.extended_iff`,
  `Published3.Links.SmallNormNotions.infinite_iff`: the extended and the infinite diagrams.
* `Published3.Links.SmallNormNotions.affineDynkinE6_adj`: the tripod.
* `Published3.Links.SmallNormNotions.spokeGraph_adj_iff`: the adjacency of a spoke graph.
* `Published3.Links.SmallNormNotions.isSpokeGraph_iff`: the trees with coordinates.
* `Published3.Links.SmallNormNotions.superharmonic_iff`,
  `Published3.Links.SmallNormNotions.subharmonic_iff`: the positive vectors.
-/

namespace Published3.Links.SmallNormNotions

open PointedGraph SmallNormGraph

universe u

/-- Adjacency numbers that are symmetric ones up to a bijection of the vertices are those of a
graph. -/
theorem exists_adj_eq {V W : Type*} [Nonempty W] {A : V → V → ℕ} {B : W → W → ℕ} (h : Iso A B)
    (hB : ∀ a b, B a b = B b a) : ∃ G : PointedGraph V, G.adj = A := by
  obtain ⟨e, he⟩ := h
  refine ⟨⟨A, fun v w => ?_, e (Classical.arbitrary W)⟩, rfl⟩
  rw [← e.apply_symm_apply v, ← e.apply_symm_apply w, he, he, hB]

/-- Adjacency numbers are one of the proof's extended models exactly if they are those of an
official extended Dynkin diagram, with any base vertex. -/
theorem extended_iff {V : Type u} (A : V → V → ℕ) :
    Extended A ↔ ∃ G : PointedGraph V, G.adj = A ∧ IsExtendedDynkinDiagram G := by
  constructor
  · intro h
    obtain ⟨G, rfl⟩ : ∃ G : PointedGraph V, G.adj = A := by
      rcases h with ⟨n, -, h⟩ | ⟨n, -, h⟩ | h | h | h
      · exact exists_adj_eq h fun a b => Nat.add_comm _ _
      · exact exists_adj_eq h fun a b => by unfold onFin forkTwoAdj forkAdj; split_ifs <;> omega
      · exact exists_adj_eq h (by decide)
      · exact exists_adj_eq h (by decide)
      · exact exists_adj_eq h (by decide)
    exact ⟨G, rfl, (Checks.AffineDynkin.extended_iff G).1 h⟩
  · rintro ⟨G, rfl, h⟩
    exact (Checks.AffineDynkin.extended_iff G).2 h

/-- Adjacency numbers are one of the proof's infinite models exactly if they are those of an
official infinite Dynkin diagram, with any base vertex. -/
theorem infinite_iff {V : Type u} (A : V → V → ℕ) :
    SmallNormGraph.Infinite A ↔ ∃ G : PointedGraph V, G.adj = A ∧ IsInfiniteDynkinDiagram G := by
  constructor
  · intro h
    obtain ⟨G, rfl⟩ : ∃ G : PointedGraph V, G.adj = A := by
      rcases h with h | h | h
      · exact exists_adj_eq h fun a b => by unfold pathAdj; split_ifs <;> omega
      · exact exists_adj_eq h fun a b => by unfold intPathAdj; split_ifs <;> omega
      · exact exists_adj_eq h fun a b => by unfold forkAdj; split_ifs <;> omega
    exact ⟨G, rfl, (Checks.AffineDynkin.infinite_iff G).1 h⟩
  · rintro ⟨G, rfl, h⟩
    exact (Checks.AffineDynkin.infinite_iff G).2 h

/-- The tripod is the extended Dynkin diagram of `E₆`, with the same numbering of the vertices. -/
theorem affineDynkinE6_adj (i j : Fin 7) : affineDynkinE6.adj i j = tripodAdj i j := by
  revert i j
  decide

/-- In the spoke graph of given arms two vertices are joined exactly if their coordinates are, the
position on an arm being the distance from the centre. -/
theorem spokeGraph_adj_iff {ι : Type*} (a : ι → ℕ∞) (v w : SpokeVertex a) :
    (spokeGraph a).Adj v w ↔ SpiderAdj (v.map fun p => (p.1, p.2.1 + 1))
      (w.map fun p => (p.1, p.2.1 + 1)) := by
  rw [SpokeGraph.spokeGraph_adj]
  rcases v with - | p <;> rcases w with - | q <;> simp [SpiderAdj]

/-- A graph with the proof's coordinates about `c` is a spoke graph with centre `c`. -/
theorem isSpokeGraph_of_spider {V : Type*} {G : SimpleGraph V} {c : V} {ι : Type*} {a : ι → V}
    {κ : V → Option (ι × ℕ)} (S : Spider G c a κ) : IsSpokeGraph G c := by
  have hsome : ∀ v, v ≠ c → ∃ i k, κ v = some (i, k) ∧ 1 ≤ k := fun v hv => by
    rcases h : κ v with - | ⟨i, k⟩
    · exact absurd (S.inj (h.trans S.center.symm)) hv
    · exact ⟨i, k, rfl, S.pos v i k h⟩
  refine ⟨SpokeGraph.isTree_of_rank c (fun v => (κ v).elim 0 Prod.snd) (fun v w h => ?_)
    (fun v hv => ?_) fun v w w' h h' hlt hlt' => ?_, fun v hv => ?_⟩
  · have h' := (S.adj v w).1 h
    generalize κ v = x at h' ⊢
    generalize κ w = y at h' ⊢
    rcases x with - | ⟨i, k⟩ <;> rcases y with - | ⟨j, l⟩ <;>
      simp only [SpiderAdj, Option.elim] at h' ⊢ <;> omega
  · obtain ⟨i, k, hk, hpos⟩ := hsome v hv
    rcases Nat.lt_or_ge 1 k with h1 | h1
    · obtain ⟨w, hw⟩ := S.down v i k hk (k - 1) (by omega) (by omega)
      refine ⟨w, (S.adj v w).2 ?_, ?_⟩
      · rw [hk, hw]
        exact ⟨rfl, by omega⟩
      · simp only [hk, hw, Option.elim]
        omega
    · refine ⟨c, (S.adj v c).2 ?_, ?_⟩
      · rw [hk, S.center]
        exact le_antisymm h1 hpos
      · simp only [hk, S.center, Option.elim]
        omega
  · have h₁ := (S.adj v w).1 h
    have h₂ := (S.adj v w').1 h'
    have hw := S.pos w
    have hw' := S.pos w'
    refine S.inj ?_
    beta_reduce at hlt hlt'
    generalize κ v = x at h₁ h₂ hlt hlt'
    generalize κ w = y at h₁ hw hlt ⊢
    generalize κ w' = z at h₂ hw' hlt' ⊢
    rcases x with - | ⟨i, k⟩ <;> rcases y with - | ⟨j, l⟩ <;> rcases z with - | ⟨j', l'⟩ <;>
      simp only [SpiderAdj, Option.elim] at h₁ h₂ hlt hlt' ⊢
    · omega
    · have := hw' _ _ rfl
      omega
    · have := hw _ _ rfl
      omega
    · rw [← h₁.1, ← h₂.1, show l = l' by omega]
  · obtain ⟨i, k, hk, hpos⟩ := hsome v hv
    have hsub : κ '' G.neighborSet v ⊆
        {if k = 1 then none else some (i, k - 1), some (i, k + 1)} := by
      rintro _ ⟨w, hw, rfl⟩
      have h := (S.adj v w).1 hw
      have hw' := S.pos w
      rw [hk] at h
      generalize κ w = y at h hw' ⊢
      rcases y with - | ⟨j, l⟩
      · exact .inl (if_pos h).symm
      · obtain ⟨rfl, h⟩ := h
        have := hw' _ _ rfl
        rcases h with h | h
        · exact .inr (by rw [h]; rfl)
        · refine .inl ?_
          rw [if_neg (by omega)]
          congr
          omega
    rw [← S.inj.encard_image]
    refine (Set.encard_le_encard hsub).trans ((Set.encard_insert_le _ _).trans ?_)
    rw [Set.encard_singleton, one_add_one_eq_two]

/-- A graph is an official spoke graph with centre `c` exactly if it has the proof's coordinates
about `c`. -/
theorem isSpokeGraph_iff {V : Type u} {G : SimpleGraph V} {c : V} :
    IsSpokeGraph G c ↔ ∃ (ι : Type u) (a : ι → V) (κ : V → Option (ι × ℕ)), Spider G c a κ := by
  constructor
  · rintro ⟨hG, h2⟩
    refine ⟨G.neighborSet c, Subtype.val, exists_spider hG c _ Subtype.val_injective (fun v =>
      ⟨fun h => ⟨⟨v, h⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.2⟩) fun v hv hb => ?_⟩
    obtain ⟨x, y, z, hxy, hxz, hyz, hx, hy, hz⟩ := hb
    have hsub : ({x, y, z} : Set V) ⊆ G.neighborSet v := by
      rintro w (rfl | rfl | rfl) <;> assumption
    have h3 := (Set.encard_le_encard hsub).trans (h2 v hv)
    rw [Set.encard_insert_of_notMem (by simp [hxy, hxz]), Set.encard_pair hyz] at h3
    exact absurd h3 (by decide)
  · rintro ⟨ι, a, κ, S⟩
    exact isSpokeGraph_of_spider S

/-- A positive vector of the first kind is an official superadditive function. -/
theorem superharmonic_iff {W : Type*} [Fintype W] (B : W → W → ℕ) :
    Superharmonic B ↔ ∃ x, IsSuperadditive (Matrix.of B) x :=
  Iff.rfl

/-- A positive vector of the second kind is an official strictly subadditive function. -/
theorem subharmonic_iff {W : Type*} [Fintype W] (B : W → W → ℕ) :
    Subharmonic B ↔ ∃ x, IsStrictlySubadditive (Matrix.of B) x :=
  Iff.rfl

end Published3.Links.SmallNormNotions
