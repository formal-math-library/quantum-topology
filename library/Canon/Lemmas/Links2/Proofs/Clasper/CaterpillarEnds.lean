/-
The graph claspers with the incidences of a caterpillar are linear tree claspers.
-/
import Canon.Lemmas.Clasper.AtlasConnected
import Canon.Lemmas.Clasper.Caterpillar
import Canon.Lemmas.Clasper.EdgeIncidence
import Canon.Lemmas.Clasper.RankedTree
import Canon.Lemmas.Links2.Clasper.CaterpillarAtlas
import Canon.Published2.TreeClasper.Linear

/-!
# The incidences of a caterpillar

The proofs number the constituents and the edges of a tree clasper whose nodes lie in a row, and say
which edge ends at which constituent.  Up to the numbering, the graph claspers with these incidences
are exactly the linear tree claspers in the official sense that have at most one leaf other than
disk-leaves, with this leaf at an end of the row.

## Main results

* `Published2.Links.CaterpillarEnds.isLinear_of_isAtlas`
* `Published2.Links.CaterpillarEnds.exists_isAtlas_iff`
-/

open Clasper
open scoped Manifold

namespace Published2.Links.CaterpillarEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
  {m nl nr : ℕ} {h : nl + nr = 1} {leaf : Fin nl → Set M}
  {diskLeaf : Fin (m + 1 + nr) → Set M} {node : Fin m → Set M} {edge : Fin (2 * m + 1) → Set M}
  {twist : Fin (2 * m + 1) → Bool} {χ : Fin nl ⊕ Fin (m + 1 + nr) ⊕ Fin m → ℝ × ℂ → M}

/-- A graph clasper with the incidences of a caterpillar is a tree clasper. -/
theorem isTree_of_isAtlas [T2Space M]
    (hA : IsAtlas o γ leaf diskLeaf node edge (catEnds m h) twist χ) :
    (GraphClasper.mk nl (m + 1 + nr) m (2 * m + 1) leaf diskLeaf node edge
      ⟨_, _, _, hA⟩).IsTree := by
  refine ⟨⟨?_, hA.isPreconnected_carrier _ (cat_reach m h)⟩,
    hA.simplyConnectedSpace_of_rank (catRank m) (catRank_injective m) (catRank_lt m h) 0
      (fun v s hvs => ?_) fun e he => ?_⟩
  · obtain ⟨z, hz, -⟩ := hA.edge_inter_endConstituent_nonempty (.inr (.inl ⟨m, by omega⟩))
    exact ⟨z, .inr (Set.mem_iUnion.2 ⟨_, hz⟩)⟩
  · have h1 : catEdge m (.inr (.inr (v, s)) : Fin nl ⊕ Fin (m + 1 + nr) ⊕ Fin m × Fin 3) = 0 :=
      congrArg (fun p => (p.1 : ℕ)) hvs
    have h2 : catSide m (.inr (.inr (v, s)) : Fin nl ⊕ Fin (m + 1 + nr) ⊕ Fin m × Fin 3) = false :=
      congrArg Prod.snd hvs
    simp only [catEdge, catSide, decide_eq_false_iff_not] at h1 h2
    split_ifs at h1
    omega
  · obtain ⟨x, hx⟩ := (catEnds m h).surjective (e, false)
    rw [(Equiv.symm_apply_eq _).2 hx.symm]
    have h1 : catEdge m x = e := congrArg (fun p => (p.1 : ℕ)) hx
    have h2 : catSide m x = false := congrArg Prod.snd hx
    have h3 : (e : ℕ) ≠ 0 := fun h => he (Fin.ext h)
    rcases x with l | d | ⟨v, s⟩
    · exact absurd h1.symm h3
    · simp only [catEdge, catSide, decide_eq_false_iff_not] at h1 h2
      split_ifs at h1 <;> omega
    · refine ⟨.inr (.inr (v, 0)), rfl, fun h => ?_, rfl⟩
      have h4 : (v : ℕ) = e := congrArg Fin.val h
      simp only [catEdge, catSide, decide_eq_false_iff_not] at h1 h2
      split_ifs at h1 <;> omega

/-- **The incidences of a caterpillar** (`Clasper.catEnds`) make a graph clasper linear: if its star
charts can be chosen with these incidences, it is a tree clasper in which each node is adjacent to
the node with the next number. -/
theorem isLinear_of_isAtlas [T2Space M]
    (hA : IsAtlas o γ leaf diskLeaf node edge (catEnds m h) twist χ) :
    Published2.TreeClasper.IsLinear (.mk _ (isTree_of_isAtlas hA)) := by
  refine ⟨1, fun i j hij => ?_⟩
  have hi : (i : ℕ) < m := i.2
  let x : Fin nl ⊕ Fin (m + 1 + nr) ⊕ Fin m × Fin 3 :=
    .inr (.inr (i, ⟨1 + (i : ℕ) % 2, by omega⟩))
  let y : Fin nl ⊕ Fin (m + 1 + nr) ⊕ Fin m × Fin 3 := .inr (.inr (j, 0))
  have e : catEdge m x = catEdge m y := by
    simp only [x, y, catEdge, Fin.val_zero]
    split_ifs <;> omega
  have e' : (catEnds m h x).1 = (catEnds m h y).1 := Fin.ext e
  exact ⟨_, hA.edge_inter_endConstituent_nonempty x,
    e' ▸ hA.edge_inter_endConstituent_nonempty y⟩

/-- **The claspers with the incidences of a caterpillar.**  A graph clasper has, after its
constituents and its edges are renumbered, star charts with the incidences `Clasper.catEnds` exactly
when it is a linear tree clasper in the official sense with at most one leaf that is no disk-leaf,
and this leaf hangs at an end of the row: a node adjacent to it is adjacent to at most one other
node. -/
theorem exists_isAtlas_iff [T2Space M] {G : GraphClasper o γ} :
    (∃ (m nl nr : ℕ) (h : nl + nr = 1) (πl : Fin nl ≃ Fin G.numLeaves)
        (πd : Fin (m + 1 + nr) ≃ Fin G.numDiskLeaves) (πn : Fin m ≃ Fin G.numNodes)
        (πe : Fin (2 * m + 1) ≃ Fin G.numEdges) (twist : Fin (2 * m + 1) → Bool)
        (χ : Fin nl ⊕ Fin (m + 1 + nr) ⊕ Fin m → ℝ × ℂ → M),
        IsAtlas o γ (G.leaf ∘ πl) (G.diskLeaf ∘ πd) (G.node ∘ πn) (G.edge ∘ πe) (catEnds m h)
          twist χ) ↔
      ∃ hG : G.IsTree, Published2.TreeClasper.IsLinear (.mk G hG) ∧ G.numLeaves ≤ 1 ∧
        ∀ l v, G.toBoxedClasper.Adjacent (.inl l) (.inr (.inr v)) →
          {u | u ≠ v ∧ G.toBoxedClasper.Adjacent (.inr (.inr v)) (.inr (.inr u))}.Subsingleton := by
  constructor
  · rintro ⟨m, nl, nr, h, πl, πd, πn, πe, twist, χ, hA⟩
    obtain ⟨nl', nd', nn', ne', leaf, diskLeaf, node, edge, hG⟩ := G
    obtain rfl : nl = nl' := by simpa using Fintype.card_congr πl
    obtain rfl : m + 1 + nr = nd' := by simpa using Fintype.card_congr πd
    obtain rfl : m = nn' := by simpa using Fintype.card_congr πn
    obtain rfl : 2 * m + 1 = ne' := by simpa using Fintype.card_congr πe
    obtain ⟨s, hs⟩ := isLinear_of_isAtlas hA
    refine ⟨⟨?_, ?_⟩, ⟨s.trans πn, fun i j hij => ?_⟩, ?_, fun l v hlv => ?_⟩
    · have := (isTree_of_isAtlas hA).1
      simpa [GraphClasper.carrier, πl.surjective.iUnion_comp, πd.surjective.iUnion_comp,
        πn.surjective.iUnion_comp, πe.surjective.iUnion_comp] using this
    · have e : (⋃ v, node (πn v)) ∪ ⋃ e, edge (πe e) = (⋃ v, node v) ∪ ⋃ e, edge e := by
        rw [πn.surjective.iUnion_comp, πe.surjective.iUnion_comp]
      exact (congrArg (fun S : Set M => SimplyConnectedSpace S) e).mp (isTree_of_isAtlas hA).2
    · obtain ⟨e, he⟩ := hs i j hij
      exact ⟨πe e, he⟩
    · show nl ≤ 1
      omega
    · obtain ⟨l, rfl⟩ := πl.surjective l
      obtain ⟨v, rfl⟩ := πn.surjective v
      obtain ⟨e, he⟩ := hlv
      obtain ⟨e, rfl⟩ := πe.surjective e
      obtain ⟨k, hk⟩ := hA.exists_edge_leaf_node_iff.1 ⟨e, he⟩
      rw [otherPlace_catEnds_leaf (v := ⟨0, v.pos⟩) rfl] at hk
      have hv : (v : ℕ) = 0 := by simp_all [Fin.ext_iff]
      have key : ∀ u, u ≠ πn v ∧
          (∃ e, (edge e ∩ node (πn v)).Nonempty ∧ (edge e ∩ node u).Nonempty) →
          (πn.symm u : ℕ) = 1 := by
        rintro u ⟨hu, e, he⟩
        obtain ⟨e, rfl⟩ := πe.surjective e
        obtain ⟨u, rfl⟩ := πn.surjective u
        obtain ⟨k, k', hk⟩ := (hA.exists_edge_node_node_iff (v := v) (w := u)
          (fun h => hu (by rw [h]))).1 ⟨e, he⟩
        have := otherPlace_catEnds_node hk
        rw [Equiv.symm_apply_apply]
        omega
      intro u hu u' hu'
      exact πn.symm.injective (Fin.ext ((key u hu).trans (key u' hu').symm))
  · rintro ⟨hG, ⟨s, hs⟩, h1, hl⟩
    have c1 := hG.numLeaves_add_numDiskLeaves
    have c2 := hG.numEdges_add_one
    obtain ⟨nl, nd, m, ne, leaf, diskLeaf, node, edge, ends, twist, χ, hA⟩ := G
    dsimp only at c1 c2 h1
    obtain ⟨nr, h⟩ := Nat.exists_eq_add_of_le h1
    obtain rfl : nd = m + 1 + nr := by omega
    obtain rfl : ne = 2 * m + 1 := by omega
    have hcon := hA.connected_incidenceGraph hG.1
    -- the row can be chosen to begin at the leaf
    obtain ⟨s, hs, hs'⟩ : ∃ s : Equiv.Perm (Fin m), (∀ i j : Fin m, (i : ℕ) + 1 = j →
        ∃ e, (edge e ∩ node (s i)).Nonempty ∧ (edge e ∩ node (s j)).Nonempty) ∧
          ∀ l (i : Fin m), (i : ℕ) = 0 →
            ∃ k, otherPlace ends (.inl l) = .inr (.inr (s i, k)) := by
      by_cases hm : Nonempty (Fin nl) ∧ 0 < m
      · obtain ⟨⟨l⟩, hm⟩ := hm
        obtain ⟨⟨v, k⟩, hk⟩ := exists_otherPlace_eq hcon ⟨0, hm⟩ (x := .inl l) (by simp)
        obtain ⟨s', h1', h2'⟩ := exists_perm_first
          (R := fun v w => ∃ e, (edge e ∩ node v).Nonempty ∧ (edge e ∩ node w).Nonempty)
          (fun _ _ ⟨e, he⟩ => ⟨e, he.symm⟩) hs v (hl l v (hA.exists_edge_leaf_node_iff.2 ⟨k, hk⟩))
        refine ⟨s', h1', fun l' i hi => ⟨k, ?_⟩⟩
        rw [h2' i hi, ← hk, Fin.subsingleton_iff_le_one.2 h1 |>.elim l' l]
      · exact ⟨s, hs, fun l i _ => (hm ⟨⟨l⟩, i.pos⟩).elim⟩
    obtain ⟨πd, πe, twist', χ', hA'⟩ := hA.exists_isAtlas_catEnds (h := h.symm) hcon s
      (fun i j hij => (hA.exists_edge_node_node_iff
        (s.injective.ne (Fin.ne_of_val_ne (by omega)))).1 (hs i j hij)) hs'
    exact ⟨m, nl, nr, h.symm, .refl _, πd, s, πe, twist', χ', hA'⟩

end Published2.Links.CaterpillarEnds
