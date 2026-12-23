import Canon.Lemmas.Complexity.NumberField.Computable
import Canon.Lemmas.Graph.EdgeListTrees
import Canon.Lemmas.Graph.TutteHyperbola

/-!
# The Tutte polynomial on the hyperbola `(x - 1) (y - 1) = 1`, in polynomial time

At a point `(a, b)` with `(a - 1) * (b - 1) = 1` the value of the Tutte polynomial of the
multigraph of an edge list with `n` vertices and `m` edges is `(a - 1) ^ (n - k) * b ^ m`, where
`k` is the number of its connected components. So this value, an element of a field with a finite
basis over `ℚ`, is computed in polynomial time from the number of vertices in unary and the
pairs of the numbers of the ends, as soon as the number of components is.
-/

namespace Graph

open Complexity MvPolynomial

/-- On the hyperbola `(x - 1) * (y - 1) = 1` the Tutte polynomial of the multigraph of an edge
list with `n` vertices takes the value `(x - 1) ^ (n - k) * y ^ m`, where `m` is the length of
the list and `k` the number of connected components of the multigraph. -/
theorem aeval_tuttePolynomial_toGraph_of_hyperbola {R : Type*} [CommRing R] {a b : R}
    (h : (a - 1) * (b - 1) = 1) {n : ℕ} (es : List (Fin n × Fin n)) :
    aeval ![a, b] (Code.toGraph es).tuttePolynomialB =
      (a - 1) ^ (n - (Code.toGraph es).numComponentsB) * b ^ es.length := by
  have hE : E(Code.toGraph es) = ((Finset.univ : Finset (Fin es.length)) : Set (Fin es.length)) :=
    Finset.coe_univ.symm
  rw [aeval_tuttePolynomial_of_hyperbola (Set.toFinite _) (Set.toFinite _) h, hE,
    rank_toGraph, Set.ncard_coe_finset, Finset.card_univ, Fintype.card_fin,
    numComponentsB_toGraph]

variable {d : ℕ} {K : Type*} [Field K] [Algebra ℚ K]

/-- On the hyperbola `(a - 1) * (b - 1) = 1` the value at `(a, b)` of the Tutte polynomial of the
multigraph of an edge list is computed in polynomial time from the number of vertices in unary
and the pairs of the numbers of the ends, given a function that computes the number of connected
components in unary in polynomial time. -/
theorem exists_fieldPolyTime_tutte_of_hyperbola_of_count (β : Module.Basis (Fin d) ℚ K)
    {a b : K} (h : (a - 1) * (b - 1) = 1) {κ : List Unit × List (ℕ × ℕ) → ℕ}
    (hκ : PolyTime fun x => List.replicate (κ x) ())
    (hκ' : ∀ {n : ℕ} (es : List (Fin n × Fin n)),
      κ (List.replicate n (), es.map fun p => ((p.1 : ℕ), (p.2 : ℕ))) =
        (Code.toGraph es).numComponentsB) :
    ∃ F : List Unit × List (ℕ × ℕ) → K, FieldPolyTime β F ∧
      ∀ {n : ℕ} (es : List (Fin n × Fin n)),
        F (List.replicate n (), es.map fun p => ((p.1 : ℕ), (p.2 : ℕ))) =
          aeval ![a, b] (Code.toGraph es).tuttePolynomialB := by
  have hr : PolyTime fun x : List Unit × List (ℕ × ℕ) =>
      List.replicate (x.1.length - κ x) () :=
    (PolyTime.drop hκ PolyTime.fst').congr fun x =>
      List.eq_replicate_iff.2 ⟨List.length_drop, fun _ _ => rfl⟩
  refine ⟨fun x => (a - 1) ^ (x.1.length - κ x) * b ^ x.2.length,
    ((FieldPolyTime.const β (a - 1)).pow hr).mul
      ((FieldPolyTime.const β b).pow PolyTime.snd'.length), fun {n} es => ?_⟩
  rw [aeval_tuttePolynomial_toGraph_of_hyperbola h]
  change (a - 1) ^ ((List.replicate n ()).length - κ _) * b ^ (es.map _).length = _
  rw [hκ', List.length_replicate, List.length_map]

end Graph
