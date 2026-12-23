/-
Nearest points and intersections of subtrees.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.FibreTree

/-!
# Subtrees

A subtree of a tree is a set of vertices that contains what lies between two of its points.  It has
a point nearest to a given vertex, which is fixed by what fixes the vertex and keeps the subtree.
Two subtrees that are kept by a group meet when the points of the one that are fixed by the group
belong to the other.

## Main definitions

* `UniversalPairing.IsSubtree`: the subtrees.

## Main results

* `UniversalPairing.IsSubtree.exists_nearest`: the nearest point of a subtree.
* `UniversalPairing.IsSubtree.inter_nonempty`: subtrees that meet.
* `UniversalPairing.IsFibreClass.meets_stabilizer`: a fibre class that is kept by two elements of
  the stabiliser of a vertex which do not commute has a member there.
-/

open SimpleGraph MulAction Canon.TreeSplitting LowDimensionalTopology.Splitting

namespace UniversalPairing

variable {G V : Type*} [Group G] [MulAction G V] {T : SimpleGraph V}

/-- **A subtree**: a set of vertices that is not empty and contains what lies between its points. -/
structure IsSubtree (T : SimpleGraph V) (S : Set V) : Prop where
  /-- The set is not empty. -/
  nonempty : S.Nonempty
  /-- What lies between two points belongs to the set. -/
  mem_of_between ⦃x y z : V⦄ : x ∈ S → y ∈ S → Between T x y z → z ∈ S

/-- **The nearest point** of a subtree is between a vertex and every point of the subtree. -/
theorem IsSubtree.exists_nearest (hT : T.IsTree) {S : Set V} (hS : IsSubtree T S) (v : V) :
    ∃ u ∈ S, ∀ s ∈ S, Between T v s u := by
  classical
  have hex : ∃ n, ∃ s ∈ S, T.dist v s = n := ⟨_, hS.nonempty.some, hS.nonempty.some_mem, rfl⟩
  obtain ⟨u, hu, hn⟩ := Nat.find_spec hex
  refine ⟨u, hu, fun s hs => ?_⟩
  by_contra hne
  obtain ⟨a, ha, h1, h2⟩ := exists_adj_of_dist_ne hT (r := u) (s := v) (t := s) fun e =>
    hne (by rw [Between, e, dist_comm (u := v)])
  have hm := Nat.find_min' hex ⟨a, hS.mem_of_between hu hs (show _ + _ = _ by
    rw [dist_eq_one_iff_adj.2 ha, add_comm, h2]), rfl⟩
  rw [← hn, dist_comm (u := v), dist_comm (u := v)] at hm
  omega

variable (hT : T.IsTree) (hadj : PreservesAdj G T)
include hT hadj

/-- What fixes a vertex and keeps a subtree fixes a common point of the subtree. -/
theorem IsSubtree.exists_smul_eq {S : Set V} (hS : IsSubtree T S) (v : V) :
    ∃ u ∈ S, ∀ g : G, g • v = v → (∀ s ∈ S, g • s ∈ S) → g • u = u := by
  obtain ⟨u, hu, h⟩ := hS.exists_nearest hT v
  refine ⟨u, hu, fun g hg hgS => ?_⟩
  have e : T.dist v u + T.dist u (g • u) = T.dist v (g • u) := h _ (hgS u hu)
  have e' : T.dist v (g • u) = T.dist v u := by
    conv_lhs => rw [← hg]
    exact Canon.TreePotential.dist_smul hT hadj g v u
  exact (hT.connected.dist_eq_zero_iff.1 (by omega : T.dist u (g • u) = 0)).symm

/-- **Subtrees that meet.**  Two subtrees are kept by a group, and the points of the first one that
are fixed by the group belong to the second one. -/
theorem IsSubtree.inter_nonempty {S S' : Set V} (hS : IsSubtree T S) (hS' : IsSubtree T S')
    {L : Subgroup G} (hL : ∀ g ∈ L, ∀ s ∈ S, g • s ∈ S) (hL' : ∀ g ∈ L, ∀ s ∈ S', g • s ∈ S')
    (h : ∀ v ∈ S, L ≤ stabilizer G v → v ∈ S') : (S ∩ S').Nonempty := by
  have hdist : ∀ (g : G) x y, T.dist (g • x) (g • y) = T.dist x y := fun g x y =>
    Canon.TreePotential.dist_smul hT hadj g x y
  obtain ⟨y, hy⟩ := hS'.nonempty
  obtain ⟨u, hu, hmin⟩ := hS.exists_nearest hT y
  by_contra hne
  have hu' : u ∉ S' := fun hu' => hne ⟨u, hu, hu'⟩
  refine hu' (h u hu fun g hg => ?_)
  by_contra hgu
  have e1 : T.dist y u + T.dist u (g • u) = T.dist y (g • u) := hmin _ (hL g hg u hu)
  have e2 : T.dist y u + T.dist u (g⁻¹ • u) = T.dist y (g⁻¹ • u) := hmin _ (hL _ (inv_mem hg) u hu)
  rw [← hdist g, ← hdist g u, ← hdist g y (g⁻¹ • u), smul_inv_smul, dist_comm (u := g • y),
    dist_comm (v := u), dist_comm (v := u)] at e2
  exact hu' (hS'.mem_of_between hy (hL' g hg y hy) (dist_eq_add_of_overlap hT (a := y) (b := u)
    (c := g • u) (e := g • y) (Ne.symm hgu) e1.symm (by omega)).symm)

omit hadj in
/-- A subtree has a vertex in a set that meets every edge, or it is one point. -/
theorem IsSubtree.exists_mem_or_eq_singleton {S F : Set V} (hS : IsSubtree T S)
    (hF : ∀ ⦃v w⦄, T.Adj v w → v ∈ F ∨ w ∈ F) : (∃ v ∈ S, v ∈ F) ∨ ∃ v, S = {v} := by
  obtain ⟨v, hv⟩ := hS.nonempty
  refine or_iff_not_imp_left.2 fun h => ⟨v, Set.eq_singleton_iff_unique_mem.2 ⟨hv, fun w hw => ?_⟩⟩
  by_contra hne
  obtain ⟨a, ha, had⟩ := exists_adj_dist_add_one hT.connected (Ne.symm hne)
  have haS : a ∈ S := hS.mem_of_between hv hw (show _ + _ = _ by
    rw [dist_eq_one_iff_adj.2 ha, add_comm, had])
  exact h ((hF ha).elim (fun h => ⟨v, hv, h⟩) fun h => ⟨a, haS, h⟩)

omit hT hadj in
/-- **A fibre class that is kept by two elements** which fix a vertex and do not commute has a
member that fixes the vertex. -/
theorem IsFibreClass.meets_stabilizer (hT : IsCommutativeTree G T) {c : PowerClass G}
    (hc : IsFibreClass c) {v : V} {g k : G} (hg : g ∈ stabilizer G c) (hk : k ∈ stabilizer G c)
    (hgv : g • v = v) (hkv : k • v = v) (hgk : ¬ Commute g k) : c.Meets (stabilizer G v) := by
  have hS : IsSubtree T {u | c.Meets (stabilizer G u)} :=
    ⟨hc.exists_meets hT, fun _ _ _ hx hy hz => hx.of_between hT.isTree hT.adj_smul hy hz⟩
  obtain ⟨u, hu, h⟩ := hS.exists_smul_eq (G := G) hT.isTree hT.adj_smul v
  have key : ∀ g ∈ stabilizer G c, g • v = v → g • u = u := fun g hg hgv => h g hgv fun s hs => by
    have := (PowerClass.meets_stabilizer_smul (c := c) (v := s) g).2 hs
    rwa [mem_stabilizer_iff.1 hg] at this
  obtain rfl : u = v := by
    by_contra hne
    exact hgk (commute_of_fix_two hT.isTree hT.adj_smul hT.commute hne (key g hg hgv) hgv
      (key k hk hkv) hkv)
  exact hu

end UniversalPairing
