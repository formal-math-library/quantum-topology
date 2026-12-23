/-
The cubes and the fundamental group of a Salvetti complex.
-/
import Canon.Lemmas.Topology.CubeComplex.Salvetti
import Canon.Lemmas.Topology.CubeComplex.DevelopmentGroup
import Canon.Lemmas.Topology.CubeComplex.Labelling.Relabel
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# The cubes and the fundamental group of a Salvetti complex

The `n`-cubes of the Salvetti complex of a graph `G` correspond to the cliques of `n` vertices,
the boundary of the square of an edge `{u, v}` reads `u v u⁻¹ v⁻¹`, and `π₁` is isomorphic to
`G.RightAngledArtinGroup`.
-/

noncomputable section

universe u

namespace FurtherTheory.CubeComplexes

open CubeComplex SimpleGraph SimpleGraph.RightAngledArtinGroup

variable {V : Type u} [LinearOrder V] {G : SimpleGraph V}

/-- The `n`-cubes of the Salvetti complex are the cliques of `n` vertices. -/
def cellEquivClique (n : ℕ) : Salvetti.Cell G n ≃ {s : Finset V // G.IsNClique n s} where
  toFun e := ⟨Finset.univ.map e.1.toEmbedding, by
    refine ⟨?_, by simp⟩
    simpa using e.2⟩
  invFun s := ⟨s.1.orderEmbOfFin s.2.2, by
    rw [Finset.range_orderEmbOfFin]
    exact s.2.1⟩
  left_inv e := Subtype.ext (OrderEmbedding.range_inj.1 (by simp))
  right_inv s := Subtype.ext (Finset.coe_injective (by simp))

variable [Fintype V] (G)

/-- The vertex of the Salvetti complex. -/
def basePoint : Salvetti.Space G :=
  ⟨fun _ => 0, by simp⟩

/-- The characteristic map of every cube sends the first corner to the vertex. -/
theorem map_corner_eq_basePoint {n : ℕ} (e : Salvetti.Cell G n) (c : Fin n → Bool) :
    (Salvetti.complex G).map e (corner c) = basePoint G := by
  refine Subtype.ext (funext fun v => ?_)
  change Salvetti.coord e (corner c) v = 0
  by_cases h : ∃ i, e.1 i = v
  · obtain ⟨i, rfl⟩ := h
    rw [Salvetti.coord_apply]
    exact Salvetti.toCircle_endPoint _
  · push Not at h
    exact Salvetti.coord_of_forall_ne e _ h

/-- All edges of the Salvetti complex start at its one vertex. -/
theorem origin_eq_basePoint (a : (Salvetti.complex G).End) : a.origin = basePoint G :=
  map_corner_eq_basePoint G (a.1 : Salvetti.Cell G 1) fun _ => a.2

/-- The square of two joined vertices: a side in direction `u` goes onto the loop of `u`, whatever
the value of the other coordinate, so the boundary reads `u v u⁻¹ v⁻¹`. -/
theorem exists_square_boundary {u v : V} (h : G.Adj u v) :
    ∃ (q : (Salvetti.complex G).cell 2) (i j : Fin 2), i ≠ j ∧ ∀ (b : Bool) (t : unitInterval),
      (Salvetti.complex G).map q (Function.update (corner fun _ => b) i t) =
          (Salvetti.complex G).map (Salvetti.endOf (G := G) u false).1 (fun _ => t) ∧
        (Salvetti.complex G).map q (Function.update (corner fun _ => b) j t) =
          (Salvetti.complex G).map (Salvetti.endOf (G := G) v false).1 (fun _ => t) := by
  classical
  have hn : G.IsNClique 2 ({u, v} : Finset V) :=
    ⟨by simpa [SimpleGraph.isClique_pair] using fun _ => h, Finset.card_pair h.ne⟩
  let q : Salvetti.Cell G 2 := (cellEquivClique 2).symm ⟨{u, v}, hn⟩
  have hr : Set.range q.1 = {u, v} := by
    change Set.range (Finset.orderEmbOfFin ({u, v} : Finset V) _) = _
    rw [Finset.range_orderEmbOfFin, Finset.coe_pair]
  obtain ⟨i, hi⟩ : u ∈ Set.range q.1 := hr ▸ Set.mem_insert u _
  obtain ⟨j, hj⟩ : v ∈ Set.range q.1 := hr ▸ Set.mem_insert_of_mem u rfl
  refine ⟨q, i, j, fun e => h.ne (by rw [← hi, ← hj, e]), fun b t => ?_⟩
  have key : ∀ (k : Fin 2) (w : V), q.1 k = w →
      (Salvetti.complex G).map q (Function.update (corner fun _ => b) k t) =
        (Salvetti.complex G).map (Salvetti.endOf (G := G) w false).1 (fun _ => t) := by
    rintro k w rfl
    refine Subtype.ext (funext fun x => ?_)
    change Salvetti.coord q (Function.update (corner fun _ => b) k t) x =
      Salvetti.coord (Salvetti.loopCell (G := G) (q.1 k)) (fun _ => t) x
    by_cases hx : x = q.1 k
    · subst hx
      rw [Salvetti.coord_apply, Function.update_self]
      exact (Salvetti.coord_apply (Salvetti.loopCell (G := G) (q.1 k)) (fun _ => t) 0).symm
    · rw [Salvetti.coord_of_forall_ne (Salvetti.loopCell (G := G) (q.1 k)) _ fun _ => Ne.symm hx]
      by_cases hx' : ∃ l, q.1 l = x
      · obtain ⟨l, rfl⟩ := hx'
        rw [Salvetti.coord_apply, Function.update_of_ne fun e => hx (by rw [e])]
        exact Salvetti.toCircle_endPoint _
      · push Not at hx'
        exact Salvetti.coord_of_forall_ne q _ hx'
  exact ⟨key i u hi, key j v hj⟩

/-- The hyperplanes of the Salvetti complex, with their crossings, are the vertices of the graph
with its edges. -/
def crossingGraphIso : (Salvetti.complex G).crossingGraph ≃g G where
  toFun h := Quotient.lift Salvetti.direction
    (fun a b hab => (Salvetti.sameHyperplane_iff a b).1 hab) h
  invFun v := hyperplaneOf (Salvetti.endOf v false)
  left_inv h := by
    induction h using Quotient.inductionOn with
    | h a =>
      exact hyperplaneOf_eq_iff.2 ((Salvetti.sameHyperplane_iff _ a).2
        (Salvetti.direction_endOf _ _))
  right_inv v := rfl
  map_rel_iff' := by
    intro h k
    induction h using Quotient.inductionOn with
    | h a =>
      induction k using Quotient.inductionOn with
      | h b =>
        change G.Adj (Salvetti.direction a) (Salvetti.direction b) ↔
          (Salvetti.complex G).crossingGraph.Adj (hyperplaneOf a) (hyperplaneOf b)
        constructor
        · intro hab
          exact crossingGraph_adj_of_adjacent (Salvetti.isSpecial G)
            ((Salvetti.adjacent_iff a b).2 hab)
        · rintro ⟨-, a', b', h', ha, hb⟩
          exact (Salvetti.crossing_iff a b).1 ⟨a', b', h',
            hyperplaneOf_eq_iff.1 ha.symm, hyperplaneOf_eq_iff.1 hb.symm⟩

/-- **Loops in a Salvetti complex**: up to homotopy they form the group presented by the vertices of
the graph with a commutation for each of its edges. -/
theorem nonempty_fundamentalGroup_mulEquiv :
    Nonempty (FundamentalGroup (Salvetti.Space G) (basePoint G) ≃*
      G.RightAngledArtinGroup) := by
  have := Salvetti.compactSpace G
  have hsp := Salvetti.isSpecial G
  let v : (Salvetti.complex G).cell 0 :=
    (cellEquivClique (G := G) 0).symm ⟨∅, by simp⟩
  have hv : (Salvetti.complex G).vertexPoint v = basePoint G := by
    rw [← map_corner_eq_basePoint G (v : Salvetti.Cell G 0) fun i => i.elim0]
    exact congrArg _ (funext fun i => i.elim0)
  obtain ⟨f, hf, hr⟩ := (hsp.isDeveloping ((Salvetti.complex G).vertexPoint v))
    |>.exists_injective_hom_vertexPoint hsp.1
  have hsurj : Function.Surjective f := fun g => by
    refine (hr g).2 (hsp.reach_iff.2 ?_)
    obtain ⟨w, -, rfl⟩ := exists_reduced_wordProd_eq g
    have hend : ∀ x : (Salvetti.complex G).Hyperplane × Bool,
        ∃ a : (Salvetti.complex G).End, endLetter a = x := by
      rintro ⟨h, b⟩
      induction h using Quotient.inductionOn with
      | h a =>
        by_cases hb : (endLetter a).2 = b
        · exact ⟨a, Prod.ext rfl hb⟩
        · refine ⟨a.reverse, ?_⟩
          rw [endLetter_reverse hsp]
          refine Prod.ext rfl ?_
          change (!(endLetter a).2) = b
          revert hb
          cases (endLetter a).2 <;> cases b <;> simp
    choose s hs using hend
    refine ⟨w.map s, ?_, by simp [Function.comp_def, hs]⟩
    induction w with
    | nil => exact rfl
    | cons x w ih =>
      refine ⟨(origin_eq_basePoint G _).trans hv.symm, ?_⟩
      rw [origin_eq_basePoint G, ← hv]
      exact ih
  exact hv ▸ ⟨(MulEquiv.ofBijective f ⟨hf, hsurj⟩).trans (mapEquiv (crossingGraphIso G))⟩

end FurtherTheory.CubeComplexes
