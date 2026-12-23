import Canon.Lemmas.Graph.Classed.Calculus
import Canon.Lemmas.Graph.Transfer.Connected

/-!
# The value of a word of letters as a cluster sum

For a word of letters without cuts over a row of sites, whose edges have nonzero weights of
absence, the value of the word at `(q, 1)` on the partition with one block is the product of
the weights of absence of its edges times the cluster sum `Graph.Classed.pottsConn q`,
normalised by the components, of the multigraph with classes that the word builds, the class
`x` weighted by the quotient of its two weights
(`Graph.Transfer.wordValue_top_eq_prod_mul_pottsConn`).
-/

namespace Graph

namespace Transfer

open Finset

variable {σ K : Type*} [Field K] {r : ℕ}

/-- The pair of weights of an edge with a nonzero weight of absence is that weight times the
pair of the quotient of the two weights and `1`. -/
theorem weight_eq_mul_div (wt : Fin r → K × K) (hwt : ∀ x, (wt x).2 ≠ 0) (G : Classed r) :
    G.weight wt = fun i => (G.weight (fun x => (wt x).2) i *
        (G.weight (fun x => ((wt x).1 / (wt x).2, (1 : K))) i).1,
      G.weight (fun x => (wt x).2) i *
        (G.weight (fun x => ((wt x).1 / (wt x).2, (1 : K))) i).2) := by
  funext i
  unfold Classed.weight
  cases G.2[i]? with
  | none => exact Prod.ext (by simp) (by simp)
  | some e =>
    refine Prod.ext ?_ ?_
    · simp only [Option.map_some, Option.getD_some]
      rw [mul_div_cancel₀ _ (hwt e.2)]
    · simp only [Option.map_some, Option.getD_some, mul_one]

/-- **The transfer formula for the cluster sum.** Let `w` be a word of letters without cuts,
with labels in `Fin r`, over a nonempty finite row of sites, every label with a nonzero weight
of absence, and `G` the multigraph with classes that it builds. The value of `w` at `(q, 1)` on
the partition with one block is the product of the weights of absence of the edges times the
cluster sum of `G` at `q`, normalised by the components, with the quotients of the two weights
of the classes. -/
theorem wordValue_top_eq_prod_mul_pottsConn [Finite σ] [DecidableEq σ] [Nonempty σ] (q : K)
    (wt : Fin r → K × K) (hwt : ∀ x, (wt x).2 ≠ 0) (w : List (Letter σ (Fin r)))
    (hw : ∀ i, Letter.cut i ∉ w) (G : Classed r) (hn : G.1 = wordVertices w)
    (hG : wordEdges w = G.2.map fun e => ((e.1.1 : ℕ), (e.1.2 : ℕ), e.2)) :
    wordValue q 1 wt w ⊤ = (∏ i : Fin G.edges.length, G.weight (fun x => (wt x).2) i) *
      G.pottsConn q fun x => (wt x).1 / (wt x).2 := by
  have h := Classed.pow_mul_tutteSum_eq_pottsConn (q + 1) (1 + 1)
    (fun x => (wt x).1 / (wt x).2) G
  simp only [add_sub_cancel_right, one_pow, one_mul, mul_one] at h
  rw [wordValue_top_eq_tutteSum_of_no_cut q 1 wt w hw G hn hG, weight_eq_mul_div wt hwt G,
    tutteSum_mul, h]

end Transfer

end Graph
