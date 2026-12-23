import Canon.Lemmas.Graph.TutteNegOnePolyTime
import Canon.Lemmas.JonesCounting.GaussFourReal

/-!
# The Tutte polynomial at `(-1, -1)` in polynomial time

The value at `(-1, -1)` of the Tutte polynomial of the multigraph of a list of `m` edges on `n`
vertices with `k` components is an integer, and `(-1) ^ (m + k + n) * 2 ^ (k + n)` times it is
the Gaussian integer that the code `Graph.negOneGauss` of a Gauss sum modulo `4` writes
(`Graph.intCast_mul_two_pow_eq_codeVal_negOneGauss`). The integer is therefore read off the real
part of the code (`JonesCounting.eq_codeSgn_mul_of_intCast_eq_codeVal`): it is
`(-1) ^ (m + k + n)` times a sign times a power of `2`, and each of the three is computed in
polynomial time from the number of the vertices in unary, the list of the edges and the number
of the components.

* `Graph.aeval_neg_one_neg_one_tuttePolynomial_toGraph`: the value, an integer.
* `Graph.exists_fieldPolyTime_tutte_neg_one_neg_one_of_count`: the value, in a field with a
  basis over `ℚ`, is computed in polynomial time, given the number of the components in unary.
-/

namespace Graph

open Complexity JonesCounting MvPolynomial

/-- **The Tutte polynomial at `(-1, -1)`, read off the code of a Gauss sum.** For the
multigraph of a list of `m` edges on `n` vertices with `k` components, the value at `(-1, -1)`
is `(-1) ^ (m + k + n)` times the sign of the code `Graph.negOneGauss` times `2` to the power
half the exponent of that code, rounded down, less `k + n`. -/
theorem aeval_neg_one_neg_one_tuttePolynomial_toGraph {n : ℕ} (es : List (Fin n × Fin n)) :
    aeval ![(-1 : ℤ), -1] (Code.toGraph es).tuttePolynomialB =
      (-1) ^ (es.length + ((Code.toGraph es).numComponentsB + n)) *
        (codeSgn (negOneGauss n (es.map fun e => ((e.1 : ℕ), (e.2 : ℕ)))) *
          2 ^ ((negOneGauss n (es.map fun e => ((e.1 : ℕ), (e.2 : ℕ)))).2.2.length / 2 -
            ((Code.toGraph es).numComponentsB + n))) := by
  rw [← eq_codeSgn_mul_of_intCast_eq_codeVal (intCast_mul_two_pow_eq_codeVal_negOneGauss es),
    ← mul_assoc, ← mul_pow]
  norm_num

variable {d : ℕ} {K : Type*} [Field K] [Algebra ℚ K]

/-- **The Tutte polynomial at `(-1, -1)` in polynomial time.** Let `K` be a field with a basis
over `ℚ`, and let the number of the components of the multigraph of a list of edges be computed
in unary, in polynomial time, from the number of the vertices in unary and the list of the pairs
of the numbers of the ends. Then the value at `(-1, -1)` of the Tutte polynomial of the
multigraph is computed in polynomial time from the same input. -/
theorem exists_fieldPolyTime_tutte_neg_one_neg_one_of_count (β : Module.Basis (Fin d) ℚ K)
    {κ : List Unit × List (ℕ × ℕ) → ℕ} (hκ : PolyTime fun x => List.replicate (κ x) ())
    (hκ' : ∀ {n : ℕ} (es : List (Fin n × Fin n)),
      κ (List.replicate n (), es.map fun p => ((p.1 : ℕ), (p.2 : ℕ))) =
        (Code.toGraph es).numComponentsB) :
    ∃ F : List Unit × List (ℕ × ℕ) → K, FieldPolyTime β F ∧
      ∀ {n : ℕ} (es : List (Fin n × Fin n)),
        F (List.replicate n (), es.map fun p => ((p.1 : ℕ), (p.2 : ℕ))) =
          aeval ![(-1 : K), -1] (Code.toGraph es).tuttePolynomialB := by
  have hexp : PolyTime fun x : List Unit × List (ℕ × ℕ) =>
      List.replicate (x.2.length + (κ x + x.1.length)) () :=
    ((PolyTime.snd'.length).append (hκ.append PolyTime.fst')).congr fun x => by
      rw [List.replicate_add, List.replicate_add, ← eq_replicate_length_unit]
  have hm : PolyTime fun x : List Unit × List (ℕ × ℕ) => κ x + x.1.length :=
    (PolyTime.of_unary hκ).add PolyTime.fst'.natLength
  refine ⟨fun x => (-1) ^ (x.2.length + (κ x + x.1.length)) *
      ((codeSgn (negOneGauss x.1.length x.2) *
        2 ^ ((negOneGauss x.1.length x.2).2.2.length / 2 - (κ x + x.1.length)) : ℤ) : K),
    ((FieldPolyTime.const β (-1)).pow hexp).mul
      (fieldPolyTime_codeSgn_mul_two_pow β polyTime_negOneGauss hm), fun {n} es => ?_⟩
  have hv : ⇑(algebraMap ℤ K) ∘ ![(-1 : ℤ), -1] = ![(-1 : K), -1] := by
    funext i
    fin_cases i <;> simp
  rw [← hv, aeval_algebraMap_apply, eq_intCast,
    aeval_neg_one_neg_one_tuttePolynomial_toGraph es]
  simp only [hκ' es, List.length_replicate, List.length_map]
  push_cast
  rfl

end Graph
