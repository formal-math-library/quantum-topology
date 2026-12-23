import Canon.Graph.EdgeListCode
import Canon.Lemmas.Graph.TutteCoordinateLength
import Canon.Lemmas.TM2.Run

/-!
# The length of the word of a value of the Tutte polynomial, against the edge-list code

Let `K` be a field that is a rational vector space with a finite basis `β`, for instance a
number field with a basis over `ℚ`, and let `a`, `b` be two of its elements. The word
`Complexity.coordinateCode β` of the value at `(a, b)` of the Tutte polynomial of a multigraph
has a length that is linear in the number of edges, whatever the number of vertices
(`Graph.exists_polynomial_length_coordinateCode_aeval_tuttePolynomial_le`). The edge-list code
of the multigraph writes the number of vertices in binary, but it has at least one letter for
each edge, so the length of the word of the value is at most a polynomial in the length of the
code.

* `Graph.length_le_length_edgeListCode`: a multigraph has at most as many edges as its code
  has letters.
* `Graph.exists_polynomial_length_coordinateCode_tutte_le`: the length of the word of the
  value, for a multigraph given as an instance of the evaluation problem.
-/

namespace Graph

open Complexity MvPolynomial

/-- The edge-list code of a multigraph has at least as many letters as the multigraph has
edges. -/
theorem length_le_length_edgeListCode (G : Σ n : ℕ, List (Sym2 (Fin n))) :
    G.2.length ≤ (edgeListCode G).length := by
  have h : ∀ l : List (Sym2 (Fin G.1)), l.length ≤ (l.flatMap fun e =>
      selfDelimitingNat ((e.inf : ℕ) + 1) ++ selfDelimitingNat ((e.sup : ℕ) + 1)).length := by
    intro l
    induction l with
    | nil => simp
    | cons e l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, selfDelimitingNat,
        List.length_nil] at ih ⊢
      omega
  unfold edgeListCode
  rw [List.length_append]
  exact (h G.2).trans (Nat.le_add_left _ _)

/-- The word that writes, in a basis `β` of `K` over `ℚ`, the value at a point `(a, b)` of the
Tutte polynomial of a multigraph has length at most a polynomial in the length of the edge-list
code of the multigraph. -/
theorem exists_polynomial_length_coordinateCode_tutte_le {K : Type*} [Field K] [Algebra ℚ K]
    {m : ℕ} (β : Module.Basis (Fin m) ℚ K) (a b : K) :
    ∃ B : Polynomial ℕ, ∀ G : Σ n : ℕ, List (Sym2 (Fin n)),
      (coordinateCode β (aeval ![a, b]
        (Code.toGraph (G.2.map fun e => (e.inf, e.sup))).tuttePolynomialB)).length ≤
          B.eval (edgeListCode G).length := by
  obtain ⟨q, hq⟩ := exists_polynomial_length_coordinateCode_aeval_tuttePolynomial_le β a b
  refine ⟨q, fun G => (hq _).trans ?_⟩
  rw [List.length_map]
  exact q.eval_mono_nat (length_le_length_edgeListCode G)

end Graph
