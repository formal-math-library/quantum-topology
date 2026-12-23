/-
Criteria for word-hyperbolicity.
-/
import Canon.GroupTheory.WordHyperbolic
import Canon.Combinatorics.SimpleGraph.Hyperbolic
import Canon.Lemmas.GroupTheory.CayleyGraph
import Canon.Lemmas.Geometry.Hyperbolic.Graph.CentredIso
import Canon.Lemmas.Geometry.Hyperbolic.Graph.CentredOfSlim
import Canon.Lemmas.Geometry.Hyperbolic.Graph.MetricGraphSlim
import Canon.Lemmas.NormalSurfaces.SeifertBase.FreeTree

/-!
# Criteria for word-hyperbolicity

* Word-hyperbolicity says that some Cayley graph of finite type has centred triangles, a
  condition on geodesic walks alone.
* Isomorphic groups are word-hyperbolic together.
* Finite groups and free groups of finite rank are word-hyperbolic.
-/

namespace SimpleGraph

/-- Geodesic triangles in a tree are `1`-centred. -/
theorem IsTree.isCentredHyperbolic {V : Type*} {Γ : SimpleGraph V} (hΓ : Γ.IsTree) :
    Γ.IsCentredHyperbolic 1 := by
  classical
  refine ⟨hΓ.connected, fun x y z p q r hp hq hr => ?_⟩
  have hcover : ∀ i ≤ p.length, p.getVert i ∈ q.support ∨ p.getVert i ∈ r.support := fun i hi => by
    have := hΓ.support_subset_of_length_eq_dist p (q.append r).reverse hp (p.getVert_mem_support i)
    simpa [Walk.mem_support_append_iff, or_comm] using this
  have hex : ∃ i, i ≤ p.length ∧ p.getVert i ∈ q.support := ⟨p.length, le_rfl, by simp⟩
  obtain ⟨hi, hiq⟩ := Nat.find_spec hex
  refine ⟨p.getVert (Nat.find hex), ⟨p.getVert (Nat.find hex), p.getVert_mem_support _, by simp⟩,
    ⟨_, hiq, by simp⟩, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · exact ⟨x, r.end_mem_support, by simp [h0]⟩
  · refine ⟨_, (hcover (Nat.find hex - 1) (by omega)).resolve_left fun h =>
      Nat.find_min hex (by omega : Nat.find hex - 1 < Nat.find hex) ⟨by omega, h⟩, ?_⟩
    have hadj := p.adj_getVert_succ (show Nat.find hex - 1 < p.length by omega)
    rw [Nat.sub_add_cancel h0] at hadj
    rw [dist_eq_one_iff_adj.2 hadj.symm, Nat.cast_one]

/-- A finite connected graph with `n` vertices has `n`-centred triangles. -/
theorem Connected.isCentredHyperbolic_of_finite {V : Type*} [Finite V] {Γ : SimpleGraph V}
    (hΓ : Γ.Connected) : Γ.IsCentredHyperbolic (Nat.card V : ℝ) := by
  have := Fintype.ofFinite V
  have hd : ∀ u v, Γ.dist u v ≤ Nat.card V := fun u v => by
    obtain ⟨p, hp⟩ := hΓ.exists_walk_length_eq_dist u v
    rw [← hp, Nat.card_eq_fintype_card]
    exact ((p.isPath_of_length_eq_dist hp).length_lt).le
  exact ⟨hΓ, fun x y z p q r _ _ _ => ⟨x, ⟨x, p.start_mem_support, by simp⟩,
    ⟨y, q.start_mem_support, by exact_mod_cast hd x y⟩, ⟨x, r.end_mem_support, by simp⟩⟩⟩

/-- An isomorphism of groups is an isomorphism of Cayley graphs. -/
def mulCayleyIso {G H : Type*} [Group G] [Group H] (e : G ≃* H) (S : Set G) :
    mulCayley S ≃g mulCayley (e '' S) where
  toEquiv := e.toEquiv
  map_rel_iff' {a b} := by
    change (mulCayley (e '' S)).Adj (e a) (e b) ↔ _
    simp [mulCayley_adj, ← map_inv, ← map_mul]

end SimpleGraph

namespace Group

open SimpleGraph

/-- A group is word-hyperbolic exactly when its Cayley graph for some finite generating set has
centred geodesic triangles. -/
theorem isWordHyperbolic_iff_exists_isCentredHyperbolic (G : Type*) [Group G] :
    IsWordHyperbolic G ↔ ∃ S : Set G, S.Finite ∧ Subgroup.closure S = ⊤ ∧
      ∃ k : ℝ, (mulCayley S).IsCentredHyperbolic k := by
  refine exists_congr fun S => and_congr_right fun _ => and_congr_right fun hS => ⟨?_, ?_⟩
  · rintro ⟨δ, h⟩
    refine ⟨3 * max δ 0 + 2, MetricGraph.isCentredHyperbolic_of_isSlimHyperbolic
      (connected_mulCayley hS) (le_max_right _ _) ⟨h.1, fun x y z α β γ a b c hα hβ hγ s hs => ?_⟩⟩
    obtain ⟨q, hq, hd⟩ := h.2 x y z α β γ a b c hα hβ hγ s hs
    exact ⟨q, hq, hd.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩
  · rintro ⟨k, h⟩
    exact ⟨_, MetricGraph.isSlimHyperbolic_of_isCentredHyperbolic h⟩

/-- Word-hyperbolicity passes along isomorphisms. -/
theorem IsWordHyperbolic.of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (h : IsWordHyperbolic G) : IsWordHyperbolic H := by
  obtain ⟨S, hf, hS, k, hk⟩ := (isWordHyperbolic_iff_exists_isCentredHyperbolic G).1 h
  refine (isWordHyperbolic_iff_exists_isCentredHyperbolic H).2 ⟨e '' S, hf.image e, ?_, k,
    hk.of_iso (mulCayleyIso e S)⟩
  change Subgroup.closure (e.toMonoidHom '' S) = ⊤
  rw [← MonoidHom.map_closure, hS, Subgroup.map_top_of_surjective _ e.surjective]

/-- Finite groups are word-hyperbolic. -/
theorem isWordHyperbolic_of_finite (G : Type*) [Group G] [Finite G] : IsWordHyperbolic G :=
  (isWordHyperbolic_iff_exists_isCentredHyperbolic G).2
    ⟨Set.univ, Set.finite_univ, Subgroup.closure_univ, _,
      (connected_mulCayley Subgroup.closure_univ).isCentredHyperbolic_of_finite⟩

/-- Free groups of finite rank are word-hyperbolic. -/
theorem isWordHyperbolic_freeGroup (α : Type*) [Finite α] : IsWordHyperbolic (FreeGroup α) := by
  classical
  exact (isWordHyperbolic_iff_exists_isCentredHyperbolic _).2
    ⟨Set.range FreeGroup.of, Set.finite_range _, FreeGroup.closure_range_of α, 1,
      NormalSurfaces.SeifertBase.isTree_mulCayley_freeGroup.isCentredHyperbolic⟩

end Group
