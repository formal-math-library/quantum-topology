import Canon.Lemmas.Complexity.PolyTime.Orbits
import Canon.Lemmas.Graph.SpinNetwork

/-!
# The counting network of a formula on spins, as a program

The list of the edges of the network `Graph.SpinNetwork.netEdges` of a formula in conjunctive
normal form is computed in polynomial time from the formula and the number of its variables,
and its number of vertices in unary, through the closed forms
`Graph.SpinNetwork.netEdges_eq` and `Graph.SpinNetwork.litsEdges_eq`.

* `Graph.SpinNetwork.polyTime_netEdges`: the edges.
* `Graph.SpinNetwork.polyTime_netSize`: the number of vertices, in unary.
-/

namespace Graph.SpinNetwork

open JonesDichotomy Complexity

variable {γ : Type} [PCode γ]

/-- The edges of an occurrence of a literal are written in polynomial time. -/
theorem polyTime_litEdges {V h g : γ → ℕ} {l : γ → ℕ × Bool} (hV : PolyTime V)
    (hh : PolyTime h) (hg : PolyTime g) (hl : PolyTime l) :
    PolyTime fun x => litEdges (V x) (h x) (g x) (l x) := by
  unfold litEdges
  simp only [← Bool.cond_eq_ite]
  fun_prop

/-- The edges of the literals of a clause are written in polynomial time. -/
theorem polyTime_litsEdges {V h g : γ → ℕ} {c : γ → List (ℕ × Bool)} (hV : PolyTime V)
    (hh : PolyTime h) (hg : PolyTime g) (hc : PolyTime c) :
    PolyTime fun x => litsEdges (V x) (h x) (g x) (c x) := by
  simp only [litsEdges_eq, List.zipIdx_eq_zip_range', ← List.range_eq_range']
  exact PolyTime.flatMap (g := fun x (p : (ℕ × Bool) × ℕ) =>
    litEdges (V x) (h x) (g x + p.2) p.1)
    (polyTime_litEdges (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)) (by fun_prop)

/-- The edges of a clause are written in polynomial time. -/
theorem polyTime_clauseEdges {V h : γ → ℕ} {c : γ → List (ℕ × Bool)} (hV : PolyTime V)
    (hh : PolyTime h) (hc : PolyTime c) :
    PolyTime fun x => clauseEdges (V x) (h x) (c x) := by
  unfold clauseEdges
  have := polyTime_litsEdges hV hh (g := fun x => h x + 1) (by fun_prop) hc
  fun_prop

/-- **The network is written in polynomial time.** The list of the edges of the network of a
formula is computed in polynomial time from the number of the variables and the formula. -/
theorem polyTime_netEdges {V : γ → ℕ} {Φ : γ → CNF} (hV : PolyTime V) (hΦ : PolyTime Φ) :
    PolyTime fun x => netEdges (V x) (Φ x) := by
  simp only [netEdges_eq]
  have htake : PolyTime fun p : γ × ℕ => (Φ p.1).take p.2 := by
    have h1 : PolyTime fun p : γ × ℕ => List.replicate (min p.2 (Φ p.1).length) () :=
      PolyTime.unaryMin (by fun_prop) (by fun_prop)
    refine (PolyTime.take h1 (l := fun p : γ × ℕ => Φ p.1) (by fun_prop)).congr fun p => ?_
    exact (List.take_eq_take_min ..).symm
  have hlen : PolyTime fun p : γ × ℕ => ((Φ p.1).take p.2).flatten.length := by
    have h2 : PolyTime fun p : γ × ℕ => ((Φ p.1).take p.2).flatMap id :=
      PolyTime.flatMap (g := fun _ (a : List (ℕ × Bool)) => id a) (by fun_prop) htake
    exact (h2.natLength).congr fun p => by rw [List.flatten_eq_flatMap]
  have hget : PolyTime fun p : γ × ℕ => (Φ p.1).getD p.2 [] :=
    PolyTime.listGetD_nat (by fun_prop) (by fun_prop) (polyTime_const _)
  exact PolyTime.flatMap (g := fun x k =>
    clauseEdges (V x) (V x + 1 + k + ((Φ x).take k).flatten.length) ((Φ x).getD k []))
    (polyTime_clauseEdges (by fun_prop) (by fun_prop) hget) (by fun_prop)

/-- The number of vertices of the network of a formula is computed in unary in polynomial time
from the number of the variables in unary and the formula. -/
theorem polyTime_netSize {V : γ → ℕ} {Φ : γ → CNF}
    (hV : PolyTime fun x => List.replicate (V x) ()) (hΦ : PolyTime Φ) :
    PolyTime fun x => List.replicate (netSize (V x) (Φ x)) () := by
  have h2 : PolyTime fun x => (Φ x).flatMap id :=
    PolyTime.flatMap (g := fun _ (a : List (ℕ × Bool)) => id a) (by fun_prop) hΦ
  refine (((hV.append (polyTime_const (List.replicate 1 ()))).append hΦ.length).append
    h2.length).congr fun x => ?_
  rw [List.replicate_append_replicate, List.replicate_append_replicate,
    List.replicate_append_replicate, netSize, List.flatten_eq_flatMap]

end Graph.SpinNetwork
