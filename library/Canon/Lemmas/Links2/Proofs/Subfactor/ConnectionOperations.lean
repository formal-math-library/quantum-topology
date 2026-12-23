/-
The identity, the conjugate and the product of biunitary connections between two graphs.
-/
import Canon.Lemmas.Links2.Proofs.Subfactor.Connection
import Canon.Lemmas.Subfactor.Connection.Ops
import Canon.Published2.Paragroup.ProductConnection

/-!
# Operations on biunitary connections

For graphs without multiple edges the connections of the proofs are the official ones, up to the
names of the vertical edges. The identity connection, the conjugate of a connection and the product
of two connections of the proofs are the official ones.

## Main results

* `Published2.Links.SubfactorConnection.sameUpToNames_one`
* `Published2.Links.SubfactorConnection.sameUpToNames_dual`
* `Published2.Links.SubfactorConnection.sameUpToNames_comp`
-/

open Published2.Paragroup

namespace Published2.Links.SubfactorConnection

variable {K L M : Subfactor.StringGraph}

/-- **Identity connections agree.** The vertical edges from a vertex to itself are named by the
vertex in the proofs. -/
theorem sameUpToNames_one (K : Subfactor.StringGraph) :
    SameUpToNames (official (Subfactor.Connection.one K))
      (BiunitaryConnection.one (weightedGraph K)) := by
  refine ⟨rfl, fun v w => ⟨fun e => ⟨e.2.1.symm.trans e.2.2⟩, fun h => ⟨v, rfl, h.down⟩,
    fun e => Subtype.ext e.2.1.symm, fun _ => rfl⟩, fun a b c d k m n l => ?_⟩
  refine (if_pos ?_).trans (if_pos ?_).symm
  · exact (eq_edge (adj_of_edge l) _).trans (eq_edge (adj_of_edge l) l).symm
  · obtain ⟨m, rfl, -⟩ := m
    obtain ⟨n, rfl, -⟩ := n
    exact adj_of_edge k

/-- **Conjugates agree.** In both versions the cells are turned by half a turn. -/
theorem sameUpToNames_dual (γ : Subfactor.Connection K L) :
    SameUpToNames (official γ.dual) (official γ).conjugate :=
  ⟨rfl, fun _ _ => .subtypeEquivRight fun _ => and_comm, fun _ _ _ _ _ _ _ _ => rfl⟩

/-- **Products agree.** The vertical edges of the product are the composable pairs of vertical edges
in both versions. -/
theorem sameUpToNames_comp (γ : Subfactor.Connection K L) (δ : Subfactor.Connection L M) :
    SameUpToNames (official (γ.comp δ)) ((official γ).product (official δ)) := by
  refine ⟨rfl, fun u w =>
    ⟨fun p => ⟨γ.t p.1.1.1, ⟨p.1.1.1, p.2.1, rfl⟩, ⟨p.1.1.2, p.1.2.symm, p.2.2⟩⟩,
      fun q => ⟨⟨(q.2.1.1, q.2.2.1), q.2.1.2.2.trans q.2.2.2.1.symm⟩, q.2.1.2.1, q.2.2.2.2⟩,
      fun _ => rfl, ?_⟩, fun _ _ _ _ _ m n _ => ?_⟩
  · rintro ⟨_, ⟨e, he, rfl⟩, f⟩
    rfl
  · change ∑ i : Fin ((weightedGraph L).graph.adj (γ.t m.1.1.1) (γ.t n.1.1.1)),
      γ.W m.1.1.1 n.1.1.1 * δ.W m.1.1.2 n.1.1.2 = γ.W m.1.1.1 n.1.1.1 * δ.W m.1.1.2 n.1.1.2
    by_cases h : L.adj (γ.t m.1.1.1) (γ.t n.1.1.1)
    · have h1 : (weightedGraph L).graph.adj (γ.t m.1.1.1) (γ.t n.1.1.1) = 1 := if_pos h
      rw [Finset.sum_const, Finset.card_fin, h1, one_smul]
    · rw [γ.W_eq_zero _ _ fun h' => h h'.2, zero_mul, Finset.sum_const_zero]

end Published2.Links.SubfactorConnection
