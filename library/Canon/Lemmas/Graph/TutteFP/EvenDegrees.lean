import Canon.Lemmas.Complexity.NumberField.Computable
import Canon.Lemmas.Complexity.PolyTime.NatDiv
import Canon.Lemmas.Graph.EdgeListOrbits
import Canon.Lemmas.Graph.TutteTwoColourings

/-!
# The Tutte polynomial at `(0, -1)` in polynomial time

The value at `(0, -1)` of the Tutte polynomial of the multigraph of a list of `m` edges on `n`
vertices with `k` components is `(-1) ^ (m + n + k)` when every vertex is an end of an even
number of edges, a loop counted twice, and `0` otherwise
(`Graph.aeval_zero_neg_one_tuttePolynomial_toGraph`).

* `Graph.evenEndsTest`, `Graph.evenEndsTest_eq_true_iff`, `Graph.polyTime_evenEndsTest`: the
  test of the parities, its meaning, and its computation in polynomial time.
* `Graph.exists_fieldPolyTime_tutte_zero_neg_one`: the value at `(0, -1)`, as an element of a
  field with a basis over `ℚ`, is computed in polynomial time from the number of vertices in
  unary and the pairs of the numbers of the ends (`Graph.rawEdgeList`).
-/

namespace Graph

open Complexity MvPolynomial

variable {n : ℕ}

/-- The test that every number below `n` is an entry of the pairs an even number of times, on
the number `n` in unary and the pairs. -/
def evenEndsTest (p : List Unit × List (ℕ × ℕ)) : Bool :=
  (List.range p.1.length).all fun j =>
    decide (((p.2.filter fun e => decide (e.1 = j)).length +
      (p.2.filter fun e => decide (e.2 = j)).length) % 2 = 0)

/-- The test holds exactly when every vertex of the edge list is an entry of the pairs an even
number of times. -/
theorem evenEndsTest_eq_true_iff (es : List (Fin n × Fin n)) :
    evenEndsTest (rawEdgeList es) = true ↔
      ∀ j : Fin n, Even (es.countP (fun e => e.1 = j) + es.countP (fun e => e.2 = j)) := by
  unfold rawEdgeList
  have hcount : ∀ j : Fin n,
      ((es.map fun p => ((p.1 : ℕ), (p.2 : ℕ))).filter fun e => decide (e.1 = (j : ℕ))).length +
        ((es.map fun p => ((p.1 : ℕ), (p.2 : ℕ))).filter fun e =>
          decide (e.2 = (j : ℕ))).length =
      es.countP (fun e => e.1 = j) + es.countP (fun e => e.2 = j) := by
    intro j
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, List.countP_map,
      List.countP_map]
    congr 1
    · exact List.countP_congr fun e _ => by simp [Fin.ext_iff]
    · exact List.countP_congr fun e _ => by simp [Fin.ext_iff]
  simp only [evenEndsTest, List.length_replicate, List.all_eq_true, List.mem_range,
    decide_eq_true_eq]
  refine ⟨fun h j => ?_, fun h j hj => ?_⟩
  · rw [← hcount j]
    exact Nat.even_iff.mpr (h j j.2)
  · have hj' := h ⟨j, hj⟩
    rw [← hcount ⟨j, hj⟩] at hj'
    exact Nat.even_iff.mp hj'

/-- A list of units is the list of as many units as its length. -/
private theorem replicate_length_unit (l : List Unit) : List.replicate l.length () = l :=
  (List.eq_replicate_iff.mpr ⟨rfl, fun _ _ => rfl⟩).symm

/-- The test of the parities is computed in polynomial time. -/
theorem polyTime_evenEndsTest : PolyTime evenEndsTest := by
  have h₁ : PolyTime fun x : (List Unit × List (ℕ × ℕ)) × ℕ =>
      (x.1.2.filter fun e => decide (e.1 = x.2)).length :=
    (PolyTime.filter (p := fun (x : (List Unit × List (ℕ × ℕ)) × ℕ) (e : ℕ × ℕ) =>
      decide (e.1 = x.2)) (PolyTime.snd'.fst.natEq PolyTime.fst'.snd)
      PolyTime.fst'.snd).natLength
  have h₂ : PolyTime fun x : (List Unit × List (ℕ × ℕ)) × ℕ =>
      (x.1.2.filter fun e => decide (e.2 = x.2)).length :=
    (PolyTime.filter (p := fun (x : (List Unit × List (ℕ × ℕ)) × ℕ) (e : ℕ × ℕ) =>
      decide (e.2 = x.2)) (PolyTime.snd'.snd.natEq PolyTime.fst'.snd)
      PolyTime.fst'.snd).natLength
  exact PolyTime.all (p := fun (p : List Unit × List (ℕ × ℕ)) (j : ℕ) =>
      decide (((p.2.filter fun e => decide (e.1 = j)).length +
        (p.2.filter fun e => decide (e.2 = j)).length) % 2 = 0))
    (PolyTime.natEq (PolyTime.natMod (PolyTime.add h₁ h₂) (polyTime_const 2)) (polyTime_const 0))
    (PolyTime.listRange (PolyTime.fst'.congr fun p => (replicate_length_unit p.1).symm))

variable {d : ℕ} {K : Type*} [Field K] [Algebra ℚ K]

/-- **The value at `(0, -1)` in polynomial time.** The value at `(0, -1)` of the Tutte
polynomial of the multigraph of an edge list, as an element of a field with a basis over `ℚ`,
is computed in polynomial time from the number of vertices in unary and the pairs of the
numbers of the ends: it is `(-1) ^ (m + n + k)`, for `m` edges and `k` components, when the
test of the parities holds, and `0` otherwise. -/
theorem exists_fieldPolyTime_tutte_zero_neg_one (β : Module.Basis (Fin d) ℚ K) :
    ∃ F : List Unit × List (ℕ × ℕ) → K, FieldPolyTime β F ∧
      ∀ {n : ℕ} (es : List (Fin n × Fin n)),
        F (rawEdgeList es) = aeval ![(0 : K), -1] (Code.toGraph es).tuttePolynomialB := by
  have hm : PolyTime fun p : List Unit × List (ℕ × ℕ) => List.replicate p.2.length () :=
    (PolyTime.map (g := fun (_ : List Unit × List (ℕ × ℕ)) (_ : ℕ × ℕ) => ())
      (polyTime_const ()) PolyTime.snd').congr fun p =>
        List.eq_replicate_iff.mpr ⟨List.length_map _, fun _ _ => rfl⟩
  have hk : PolyTime fun p : List Unit × List (ℕ × ℕ) =>
      List.replicate (p.2.length + p.1.length + componentCount p.1.length p.2) () :=
    ((hm.append PolyTime.fst').append polyTime_replicate_componentCount).congr fun p => by
      rw [List.replicate_add, List.replicate_add, replicate_length_unit]
  refine ⟨fun p => bif evenEndsTest p then
      (-1 : K) ^ (p.2.length + p.1.length + componentCount p.1.length p.2) else 0,
    FieldPolyTime.cond polyTime_evenEndsTest ((FieldPolyTime.const β (-1)).pow hk)
      (FieldPolyTime.const β 0), fun {n} es => ?_⟩
  have hT := aeval_intCast_intCast (A := K) 0 (-1) (Code.toGraph es).tuttePolynomialB
  rw [aeval_zero_neg_one_tuttePolynomial_toGraph] at hT
  push_cast at hT
  rw [hT]
  have hlen : (rawEdgeList es).1.length = n := List.length_replicate
  have hlen' : (rawEdgeList es).2.length = es.length := List.length_map _
  have hcount : componentCount n (rawEdgeList es).2 = (Code.toGraph es).numComponentsB :=
    (numComponentsB_toGraph_eq_componentCount es).symm
  dsimp only
  rw [hlen, hlen', hcount]
  by_cases h : ∀ j : Fin n, Even (es.countP (fun e => e.1 = j) + es.countP (fun e => e.2 = j))
  · rw [(evenEndsTest_eq_true_iff es).mpr h, if_pos h]
    simp
  · rw [Bool.eq_false_iff.mpr fun h' => h ((evenEndsTest_eq_true_iff es).mp h'), if_neg h]
    simp

end Graph
