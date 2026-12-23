/-
Star charts of disjoint Y-graphs with disjoint images.
-/
import Canon.Lemmas.Clasper.AtlasSqueeze
import Canon.Lemmas.Clasper.StackedTrees
import Canon.Lemmas.FurtherTheory.ClasperFusion.FusedCharts
import Canon.Manifold3.FiniteType

/-!
# Star charts of disjoint Y-graphs

Finitely many disjoint Y-graphs have star charts with disjoint images: the charts are squeezed into
disjoint neighbourhoods of the surfaces.

## Main results

* `FurtherTheory.ClasperFusion.exists_isYSystem`: the charts.
-/

open Set Filter Topology Clasper
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.ClasperFusion

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}

/-- An edge has only two ends. -/
theorem eq_or_eq_or_eq_of_ends {X F : Type*} (ends : X ≃ F × Bool) {x y z : X}
    (hxy : (ends x).1 = (ends y).1) (hxz : (ends x).1 = (ends z).1) : x = y ∨ x = z ∨ y = z := by
  have h : ∀ {a b}, (ends a).1 = (ends b).1 → (ends a).2 = (ends b).2 → a = b := fun h1 h2 =>
    ends.injective (Prod.ext h1 h2)
  rcases hx : (ends x).2 <;> rcases hy : (ends y).2 <;> rcases hz : (ends z).2
  all_goals first
    | exact .inl (h hxy (hx.trans hy.symm))
    | exact .inr (.inl (h hxz (hx.trans hz.symm)))
    | exact .inr (.inr (h (hxy.symm.trans hxz) (hy.trans hz.symm)))

section Single

variable {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M}
  {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M} {leafAt : Fin 3 → Fin nl} {u : Fin nn}

theorem eq_inl_of_endConstituent {x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} {l : Fin nl}
    (h : endConstituent x = .inl l) : x = .inl l := by
  rcases x with l' | d | w
  · exact congrArg _ (Sum.inl_injective h)
  · exact absurd h (by simp [endConstituent])
  · exact absurd h (by simp [endConstituent])

theorem exists_slot_of_endConstituent {x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} {w : Fin nn}
    (h : endConstituent x = .inr (.inr w)) : ∃ k, x = .inr (.inr (w, k)) := by
  rcases x with l' | d | ⟨w', k⟩
  · exact absurd h (by simp [endConstituent])
  · exact absurd h (by simp [endConstituent])
  · exact ⟨k, by rw [show w' = w from Sum.inr_injective (Sum.inr_injective h)]⟩

variable (h : IsAtlas o ∅ leaf diskLeaf node edge ends (fun _ => false) χ)
  (hslot : ∀ i, (ends (.inl (leafAt i))).1 = (ends (.inr (.inr (u, i)))).1)

include h hslot

omit [T2Space M] in
/-- The star charts of the leaves of a Y-graph. -/
theorem leaf_eq_of_isAtlas (hleaf : Function.Injective leafAt) {i j : Fin 3} {p q : ℝ × ℂ}
    (hp : p ∈ leafDomain) (hq : q ∈ leafDomain)
    (e : χ (.inl (leafAt i)) p = χ (.inl (leafAt j)) q) : i = j ∧ p = q := by
  rcases (h.2.2.2.2.2.2.1 (.inl (leafAt i)) (.inl (leafAt j)) p q hp hq).1 e with
    ⟨h1, h2⟩ | ⟨x, y, hne, hE, hx, hy, -⟩
  · exact ⟨hleaf (Sum.inl_injective h1), h2⟩
  · rw [eq_inl_of_endConstituent hx, eq_inl_of_endConstituent hy] at hE hne
    rcases eq_or_eq_or_eq_of_ends ends hE (hslot i) with h | h | h
    · exact absurd h hne
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inl_ne_inr

omit [T2Space M] in
/-- The star chart of the node of a Y-graph. -/
theorem node_eq_of_isAtlas {p q : ℝ × ℂ} (hp : p ∈ nodeDomain) (hq : q ∈ nodeDomain)
    (e : χ (.inr (.inr u)) p = χ (.inr (.inr u)) q) : p = q := by
  rcases (h.2.2.2.2.2.2.1 (.inr (.inr u)) (.inr (.inr u)) p q hp hq).1 e with
    ⟨-, h2⟩ | ⟨x, y, hne, hE, hx, hy, -⟩
  · exact h2
  · obtain ⟨k, rfl⟩ := exists_slot_of_endConstituent hx
    obtain ⟨k', rfl⟩ := exists_slot_of_endConstituent hy
    rcases eq_or_eq_or_eq_of_ends ends hE (hslot k).symm with h | h | h
    · exact absurd h hne
    · exact absurd h Sum.inr_ne_inl
    · exact absurd h Sum.inr_ne_inl

omit [T2Space M] in
/-- The star charts of a leaf and of the node of a Y-graph. -/
theorem leaf_node_of_isAtlas {i : Fin 3} {p q : ℝ × ℂ} (hp : p ∈ leafDomain) (hq : q ∈ nodeDomain)
    (e : χ (.inl (leafAt i)) p = χ (.inr (.inr u)) q) :
    p ∈ stdOverlap ∧ q = slotRot i (stdFlip false p) := by
  rcases (h.2.2.2.2.2.2.1 (.inl (leafAt i)) (.inr (.inr u)) p q hp hq).1 e with
    ⟨h1, -⟩ | ⟨x, y, hne, hE, hx, hy, r, hr, e1, e2⟩
  · exact absurd h1 Sum.inl_ne_inr
  · obtain rfl := eq_inl_of_endConstituent hx
    obtain ⟨k, rfl⟩ := exists_slot_of_endConstituent hy
    obtain rfl : p = r := e1.trans (slotRot_zero r)
    rcases eq_or_eq_or_eq_of_ends ends hE (hslot i) with h | h | h
    · exact absurd h hne
    · exact absurd h Sum.inl_ne_inr
    · obtain rfl : k = i := congrArg Prod.snd (Sum.inr_injective (Sum.inr_injective h))
      exact ⟨hr, e2⟩

omit [T2Space M] in
/-- The bands of a Y-graph. -/
theorem band_of_isAtlas {i : Fin 3} {p : ℝ × ℂ} (hp : p ∈ stdOverlap) :
    χ (.inl (leafAt i)) p = χ (.inr (.inr u)) (slotRot i (stdFlip false p)) :=
  (h.2.2.2.2.2.2.1 _ _ _ _ (stdOverlap_subset_leafDomain hp)
    (slotRot_mem_nodeDomain (stdOverlap_stdFlip_mem false hp) i)).2
    (.inr ⟨.inl (leafAt i), .inr (.inr (u, i)), Sum.inl_ne_inr, hslot i, rfl, rfl, p, hp,
      (slotRot_zero p).symm, rfl⟩)

end Single

/-- **Charts of disjoint Y-graphs.** -/
theorem exists_isYSystem {S : Fin n → GraphClasper o (∅ : Set M)} (hY : ∀ v, (S v).IsYGraph)
    (hdis : Pairwise fun v w => Disjoint (S v).carrier (S w).carrier)
    {ends : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes × Fin 3 ≃
      Fin (S v).numEdges × Bool}
    {χ : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes → ℝ × ℂ → M}
    {leafAt : ∀ v, Fin 3 → Fin (S v).numLeaves}
    (hχ : ∀ v, IsAtlas o ∅ (S v).leaf (S v).diskLeaf (S v).node (S v).edge (ends v)
      (fun _ => false) (χ v))
    (hleaf : ∀ v, Function.Bijective (leafAt v))
    (hslot : ∀ v i u, (ends v (.inl (leafAt v i))).1 = (ends v (.inr (.inr (u, i)))).1) :
    ∃ (L : Fin n × Fin 3 → ℝ × ℂ → M) (N : Fin n → ℝ × ℂ → M), IsYSystem o L N ∧
      (∀ v i, EqOn (L (v, i)) (χ v (.inl (leafAt v i))) stdAnnulus) ∧
      (∀ v i, L (v, i) '' stdBand = (S v).edge (ends v (.inl (leafAt v i))).1) ∧
      (∀ v, ∃ u, N v '' stdDisc = (S v).node u) ∧
      ∀ v, (S v).carrier = N v '' stdDisc ∪ ⋃ i, L (v, i) '' (stdAnnulus ∪ stdBand) := by
  have hU : ∃ U : Fin n → Set M, (∀ v, IsOpen (U v) ∧ (S v).carrier ⊆ U v) ∧
      Pairwise fun v w => Disjoint (U v) (U w) := by
    have h1 : Pairwise fun v w => Disjoint (𝓝ˢ (S v).carrier) (𝓝ˢ (S w).carrier) :=
      fun v w hvw => separatedNhds_iff_disjoint.1 (.of_isCompact_isCompact (S v).isCompact_carrier
        (S w).isCompact_carrier (hdis hvw))
    obtain ⟨s, hs, hd⟩ := h1.exists_mem_filter_of_disjoint
    exact ⟨fun v => interior (s v), fun v => ⟨isOpen_interior, subset_interior_iff_mem_nhdsSet.2
      (hs v)⟩, fun v w hvw => (hd hvw).mono interior_subset interior_subset⟩
  obtain ⟨U, hU, hUd⟩ := hU
  choose χ' hχ' hsub heq using fun v => (hχ v).exists_isAtlas_subset_eqOn (hU v).1 (hU v).2
  let u : ∀ v, Fin (S v).numNodes := fun v => ⟨0, by rw [(hY v).1]; exact one_pos⟩
  have hdiff : ∀ {v w c c' p q}, p ∈ chartDomain c → q ∈ chartDomain c' →
      χ' v c p = χ' w c' q → v = w := fun {v w c c' p q} hp hq e => by
    by_contra hvw
    exact disjoint_left.1 (hUd hvw) (hsub v c ⟨p, hp, rfl⟩).1 (e ▸ (hsub w c' ⟨q, hq, rfl⟩).1)
  have hedge : ∀ v i, χ' v (.inl (leafAt v i)) '' stdBand =
      (S v).edge (ends v (.inl (leafAt v i))).1 := fun v i => by
    have h1 := (hχ' v).2.2.2.2.2.1 (.inl (leafAt v i))
    rwa [show slotRot (endSlot (.inl (leafAt v i) : Fin (S v).numLeaves ⊕
      Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes × Fin 3)) = id from funext slotRot_zero,
      image_id, eq_comm] at h1
  refine ⟨fun x => χ' x.1 (.inl (leafAt x.1 x.2)), fun v => χ' v (.inr (.inr (u v))),
    ⟨fun x => (hχ' x.1).1 _, fun x p hp => ((hχ' x.1).2.1 (.inl _) p hp).2, fun v => (hχ' v).1 _,
      fun v p hp => ((hχ' v).2.1 (.inr (.inr _)) p hp).2, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨v, i⟩ ⟨w, j⟩ p hp q hq e
    obtain rfl := hdiff (c := .inl _) (c' := .inl _) hp hq e
    obtain ⟨h1, h2⟩ := leaf_eq_of_isAtlas (hχ' v) (fun i => hslot v i (u v)) (hleaf v).1 hp hq e
    exact ⟨Prod.ext rfl h1, h2⟩
  · rintro v w p hp q hq e
    obtain rfl := hdiff (c := .inr (.inr _)) (c' := .inr (.inr _)) hp hq e
    exact ⟨rfl, node_eq_of_isAtlas (hχ' v) (fun i => hslot v i (u v)) hp hq e⟩
  · rintro ⟨v, i⟩ w p hp q hq e
    obtain rfl := hdiff (c := .inl _) (c' := .inr (.inr _)) hp hq e
    exact ⟨rfl, leaf_node_of_isAtlas (hχ' v) (fun i => hslot v i (u v)) hp hq e⟩
  · exact fun x p hp => band_of_isAtlas (hχ' x.1) (fun i => hslot x.1 i (u x.1)) hp
  · exact fun v i => (heq v (.inl (leafAt v i))).mono fun p hp => .inl hp
  · exact hedge
  · exact fun v => ⟨u v, ((hχ' v).2.2.2.2.1 (u v)).symm⟩
  · intro v
    have hnode := (hχ' v).2.2.2.2.1 (u v)
    have hl : ∀ i, χ' v (.inl (leafAt v i)) '' (stdAnnulus ∪ stdBand) =
        (S v).leaf (leafAt v i) ∪ (S v).edge (ends v (.inl (leafAt v i))).1 := fun i => by
      rw [image_union, hedge, (hχ' v).2.2.1]
    simp only [hl, ← hnode]
    refine subset_antisymm (union_subset (union_subset (union_subset ?_ ?_) ?_) ?_)
      (union_subset ?_ (iUnion_subset fun i => union_subset ?_ ?_))
    · refine iUnion_subset fun l => ?_
      obtain ⟨i, rfl⟩ := (hleaf v).2 l
      exact fun p hp => .inr (mem_iUnion.2 ⟨i, .inl hp⟩)
    · have : IsEmpty (Fin (S v).numDiskLeaves) := by rw [(hY v).2.2.1]; infer_instance
      exact iUnion_subset fun d => isEmptyElim d
    · have : Subsingleton (Fin (S v).numNodes) := by rw [(hY v).1]; infer_instance
      exact iUnion_subset fun w => Subsingleton.elim (u v) w ▸ subset_union_left
    · refine iUnion_subset fun e => ?_
      obtain ⟨i, rfl⟩ : ∃ i, (ends v (.inl (leafAt v i))).1 = e := by
        have hx : (ends v ((ends v).symm (e, false))).1 = e :=
          congrArg Prod.fst ((ends v).apply_symm_apply _)
        generalize (ends v).symm (e, false) = x at hx
        rcases x with l | d | ⟨w, k⟩
        · obtain ⟨i, rfl⟩ := (hleaf v).2 l
          exact ⟨i, hx⟩
        · have : IsEmpty (Fin (S v).numDiskLeaves) := by rw [(hY v).2.2.1]; infer_instance
          exact isEmptyElim d
        · exact ⟨k, (hslot v k w).trans hx⟩
      exact fun p hp => .inr (mem_iUnion.2 ⟨i, .inr hp⟩)
    · exact fun p hp => .inl (.inr (mem_iUnion.2 ⟨_, hp⟩))
    · exact fun p hp => .inl (.inl (.inl (mem_iUnion.2 ⟨_, hp⟩)))
    · exact fun p hp => .inr (mem_iUnion.2 ⟨_, hp⟩)

end FurtherTheory.ClasperFusion

end
