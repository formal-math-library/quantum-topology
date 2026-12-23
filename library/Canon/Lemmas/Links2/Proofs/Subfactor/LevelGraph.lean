/-
Graphs sorted by levels are pointed graphs with a dimension function.
-/
import Canon.Lemmas.Links2.PointedGraph.Levels
import Canon.Other.Proofs.Lemmas.Subfactor.IndexGap.LevelGraph
import Canon.Published2.PrincipalGraph.DimensionFunction
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Graphs sorted by levels

The proofs see a principal graph level by level: `Canon.Subfactor.IndexGap.LevelGraph` has finitely
many vertices at every level, edges between neighbouring levels, and an eigenvector of weights at
least one. Such a graph is the same as an official pointed graph that is connected, has no edge
between two vertices of the same depth, and carries a dimension function with values at least one.

## Main results

* `Published2.Links.LevelGraph.exists_pointedGraph`: the pointed graph of a graph sorted by levels.
* `Published2.Links.LevelGraph.exists_levelGraph`: every such pointed graph arises.
-/

open Canon.Subfactor.IndexGap Published2.PointedGraph Published2.PrincipalGraph

namespace Published2.Links.LevelGraph

universe u

variable {δ : ℝ}

/-- **A graph sorted by levels is a pointed graph with a dimension function.** Its vertices are
those of all levels, the level is the depth, and the weights are the dimensions. -/
theorem exists_pointedGraph (G : Canon.Subfactor.IndexGap.LevelGraph.{u} δ) :
    ∃ P : PointedGraph (Σ k, G.V k), P.base = ⟨0, G.root⟩ ∧ IsLevel P Sigma.fst ∧
      (∀ k x y, P.adj ⟨k, x⟩ ⟨k + 1, y⟩ = G.edge k x y) ∧
        IsDimensionFunction P δ fun v ↦ G.weight v.1 v.2 := by
  classical
  obtain ⟨P, hb, h0, hP⟩ : ∃ P : PointedGraph (Σ k, G.V k), P.base = ⟨0, G.root⟩ ∧
      (∀ v w, v.1 ≠ w.1 + 1 → w.1 ≠ v.1 + 1 → P.adj v w = 0) ∧
        ∀ k x y, P.adj ⟨k, x⟩ ⟨k + 1, y⟩ = G.edge k x y := by
    let up : (Σ k, G.V k) → (Σ k, G.V k) → ℕ := fun v w ↦
      if h : w.1 = v.1 + 1 then G.edge v.1 v.2 (h ▸ w.2) else 0
    have up_zero : ∀ v w, w.1 ≠ v.1 + 1 → up v w = 0 := fun v w h ↦ dif_neg h
    refine ⟨⟨fun v w ↦ up v w + up w v, fun _ _ ↦ add_comm _ _, ⟨0, G.root⟩⟩, rfl,
      fun v w h h' ↦ ?_, fun k x y ↦ ?_⟩
    · exact congrArg₂ _ (up_zero v w h') (up_zero w v h)
    · exact congrArg₂ _ (dif_pos rfl) (up_zero ⟨k + 1, y⟩ ⟨k, x⟩ (by simp; omega))
  refine ⟨P, hb, ⟨by rw [hb], fun v w h ↦ ?_, ?_⟩, hP,
    by rw [hb, G.weight_root], fun v ↦ zero_lt_one.trans_le (G.one_le_weight _ _), ?_⟩
  · by_contra! hvw
    exact h (h0 v w hvw.1 hvw.2)
  · rintro ⟨k, x⟩ hx
    cases k with
    | zero => exact absurd (by rw [hb, G.eq_root x]) hx
    | succ k =>
      obtain ⟨y, hy⟩ := G.exists_lower k x
      exact ⟨⟨k, y⟩, by rwa [P.adj_comm, hP], rfl⟩
  · rintro ⟨k, x⟩
    cases k with
    | zero =>
      have hi : Function.Injective (Sigma.mk 1 : G.V 1 → Σ k, G.V k) := sigma_mk_injective
      refine (hi.hasSum_iff fun w hw ↦ ?_).1 ?_
      · rw [h0 _ _ (by simp) fun h ↦ hw ?_, Nat.cast_zero, zero_mul]
        obtain ⟨l, y⟩ := w
        obtain rfl : l = 1 := h
        exact ⟨y, rfl⟩
      · convert hasSum_fintype _ using 1
        rw [G.eq_root x, G.weight_root, mul_one]
        refine G.eigen_root.trans (Finset.sum_congr rfl fun y _ ↦ ?_)
        rw [← hP 0]
        rfl
    | succ k =>
      let i : G.V k ⊕ G.V (k + 2) → Σ k, G.V k := Sum.elim (Sigma.mk k) (Sigma.mk (k + 2))
      have hi : Function.Injective i :=
        sigma_mk_injective.sumElim sigma_mk_injective fun a b h ↦ by
          simpa using congrArg Sigma.fst h
      refine (hi.hasSum_iff fun w hw ↦ ?_).1 ?_
      · rw [h0 _ _ (fun h ↦ hw ?_) fun h ↦ hw ?_, Nat.cast_zero, zero_mul]
        · obtain ⟨l, y⟩ := w
          obtain rfl : k = l := Nat.succ.inj h
          exact ⟨.inl y, rfl⟩
        · obtain ⟨l, y⟩ := w
          obtain rfl : l = k + 2 := h
          exact ⟨.inr y, rfl⟩
      · convert hasSum_fintype _ using 1
        rw [Fintype.sum_sum_type]
        refine (G.eigen_succ k x).trans (congrArg₂ _ ?_ ?_) <;>
          refine Finset.sum_congr rfl fun y _ ↦ ?_
        · rw [← hP k, P.adj_comm]
          rfl
        · rw [← hP (k + 1)]
          rfl

section PointedGraph

variable {V : Type u} {P : PointedGraph V} {dim : V → ℝ}

/-- A vertex other than the base vertex has a neighbour that is one step closer to it. -/
theorem exists_depth_eq {v : V} {k : ℕ} (h : depth P v = (k + 1 : ℕ)) :
    ∃ w, P.adj w v ≠ 0 ∧ depth P w = k := by
  have hr : (SimpleGraph.fromRel fun v w ↦ P.adj v w ≠ 0).Reachable v P.base :=
    (SimpleGraph.edist_ne_top_iff_reachable.1 (h.trans_ne (ENat.natCast_ne_top _))).symm
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
  rw [SimpleGraph.edist_comm, ← depth, h, Nat.cast_inj] at hp
  cases p with
  | nil => simp at hp
  | @cons _ w _ e p =>
    have hw : P.adj w v ≠ 0 :=
      ((SimpleGraph.fromRel_adj _ _ _).1 e).2.elim (fun h ↦ by rwa [P.adj_comm]) id
    refine ⟨w, hw, le_antisymm ?_ ?_⟩
    · rw [depth, SimpleGraph.edist_comm, ← Nat.succ.inj hp]
      exact SimpleGraph.edist_le p
    · have h2 := depth_le_depth_add_one hw
      rw [h, Nat.cast_succ] at h2
      exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 h2

variable (hdim : IsDimensionFunction P δ dim) (h1 : ∀ v, 1 ≤ dim v)
include hdim h1

/-- If dimensions are at least one, a vertex has finitely many neighbours. -/
theorem finite_neighbours (v : V) : {w | P.adj v w ≠ 0}.Finite := by
  have h := (hdim.eigen v).summable.tendsto_cofinite_zero.eventually_lt_const zero_lt_one
  refine (Filter.eventually_cofinite.1 h).subset fun w hw ↦ not_lt.2 ?_
  have hw' : (1 : ℝ) ≤ P.adj v w := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hw
  nlinarith [h1 w]

/-- Then there are finitely many vertices of every depth. -/
theorem finite_depth_eq (k : ℕ) : {v | depth P v = k}.Finite := by
  induction k with
  | zero =>
    refine (Set.finite_singleton P.base).subset fun v hv ↦ ?_
    exact (SimpleGraph.edist_eq_zero_iff.1 hv).symm
  | succ k ih =>
    refine (ih.biUnion fun v _ ↦ finite_neighbours hdim h1 v).subset fun w hw ↦ ?_
    obtain ⟨v, hv, hk⟩ := exists_depth_eq hw
    exact Set.mem_biUnion hk hv

/-- **Every connected pointed graph with a dimension function is a graph sorted by levels**, if no
edge joins two vertices of the same depth and the dimensions are at least one. -/
theorem exists_levelGraph (hP : P.IsConnected)
    (hadj : ∀ v w, P.adj v w ≠ 0 → depth P v ≠ depth P w) :
    ∃ (G : Canon.Subfactor.IndexGap.LevelGraph.{u} δ) (e : (Σ k, G.V k) ≃ V),
      e ⟨0, G.root⟩ = P.base ∧ (∀ v, depth P (e v) = v.1) ∧
        (∀ k x y, P.adj (e ⟨k, x⟩) (e ⟨k + 1, y⟩) = G.edge k x y) ∧
          ∀ v, dim (e v) = G.weight v.1 v.2 := by
  have := fun k ↦ (finite_depth_eq hdim h1 k).fintype
  have hstep : ∀ {v w} {k : ℕ}, P.adj v w ≠ 0 → depth P v = k →
      depth P w = (k + 1 : ℕ) ∨ ∃ j : ℕ, k = j + 1 ∧ depth P w = j := by
    intro v w k h hv
    obtain ⟨l, hl⟩ := ENat.ne_top_iff_exists.1 (depth_ne_top hP w)
    have h2 := depth_le_depth_add_one h
    have h3 := depth_le_depth_add_one (v := w) (w := v) (by rwa [P.adj_comm])
    have h4 := hadj v w h
    rw [hv, ← hl] at h2 h3 h4
    norm_cast at h2 h3 h4
    rcases (by omega : l = k + 1 ∨ k = l + 1) with h5 | h5
    · exact .inl (by rw [← hl, h5])
    · exact .inr ⟨l, h5, hl.symm⟩
  let G : Canon.Subfactor.IndexGap.LevelGraph.{u} δ :=
    { V k := {v | depth P v = k}
      root := ⟨P.base, depth_base P⟩
      eq_root x := Subtype.ext (SimpleGraph.edist_eq_zero_iff.1 x.2).symm
      edge k x y := P.adj x y
      exists_lower k y := by
        obtain ⟨x, hx, hk⟩ := exists_depth_eq y.2
        exact ⟨⟨x, hk⟩, hx⟩
      weight k x := dim x
      one_le_weight k x := h1 x
      weight_root := hdim.base
      eigen_root := by
        have h := hdim.eigen P.base
        rw [hdim.base, mul_one] at h
        refine ((hasSum_subtype_iff_of_support_subset fun w hw ↦ ?_).2 h).unique (hasSum_fintype _)
        have h2 : P.adj P.base w ≠ 0 := fun h ↦ hw (by simp [h])
        simpa using hstep (k := 0) h2 (depth_base P)
      eigen_succ k y := by
        let i : {v | depth P v = k} ⊕ {v | depth P v = (k + 2 : ℕ)} → V :=
          Sum.elim Subtype.val Subtype.val
        have hi : Function.Injective i :=
          Subtype.val_injective.sumElim Subtype.val_injective fun a b h ↦ by
            have h2 := a.2.symm.trans ((congrArg (depth P) h).trans b.2)
            norm_cast at h2
            omega
        have h := ((hi.hasSum_iff fun w hw ↦ ?_).2 (hdim.eigen y)).unique (hasSum_fintype _)
        · rw [Fintype.sum_sum_type] at h
          refine h.trans (congrArg (· + _) (Finset.sum_congr rfl fun x _ ↦ ?_))
          rw [P.adj_comm x]
          rfl
        · by_contra h
          have h2 : P.adj y w ≠ 0 := fun h' ↦ h (by simp [h'])
          rcases hstep h2 y.2 with h3 | ⟨j, hj, h3⟩
          · exact hw ⟨.inr ⟨w, h3⟩, rfl⟩
          · obtain rfl : k = j := Nat.succ.inj hj
            exact hw ⟨.inl ⟨w, h3⟩, rfl⟩ }
  have hl : ∀ v, ∃ k : ℕ, depth P v = k := fun v ↦
    (ENat.ne_top_iff_exists.1 (depth_ne_top hP v)).imp fun _ ↦ Eq.symm
  choose l hl using hl
  refine ⟨G, ⟨fun v ↦ v.2.1, fun v ↦ ⟨l v, v, hl v⟩, ?_, fun v ↦ rfl⟩, rfl, fun v ↦ v.2.2,
    fun k x y ↦ rfl, fun v ↦ rfl⟩
  rintro ⟨k, v, hv⟩
  obtain rfl : l v = k := by exact_mod_cast (hl v).symm.trans hv
  rfl

end PointedGraph

end Published2.Links.LevelGraph
