import Canon.Lemmas.Complexity.NumberField.Computable
import Canon.Lemmas.Graph.EdgeListOrbits
import Canon.Lemmas.Graph.TutteTwoColourings

/-!
# The Tutte polynomial at `(-1, 0)` in polynomial time

The value at `(-1, 0)` of the Tutte polynomial of the multigraph of an edge list on `n` vertices
with `k` components is `(-1) ^ (n + k)` when the graph has a colouring with two colours in which
the two ends of every edge differ, and `0` otherwise
(`Graph.aeval_neg_one_zero_tuttePolynomial_toGraph`). Such a colouring exists exactly when no
vertex is joined to its twin in the double cover, the graph on two copies of the vertices in
which every edge joins the first copy of each of its ends to the second copy of the other end.
The test reads this off the labels of the components of the double cover.

* `Graph.doubleCover`, `Graph.doubleCoverPairs`: the double cover of an edge list, and the
  pairs of the numbers of the ends of its edges.
* `Graph.exists_forall_ne_iff_forall_ne`: the criterion.
* `Graph.bipartiteTest`, `Graph.bipartiteTest_eq_true_iff`, `Graph.polyTime_bipartiteTest`: the
  test, its meaning, and its computation in polynomial time.
* `Graph.exists_fieldPolyTime_tutte_neg_one_zero`: the value at `(-1, 0)`, as an element of a
  field with a basis over `ℚ`, is computed in polynomial time from the number of vertices in
  unary and the pairs of the numbers of the ends (`Graph.rawEdgeList`).
-/

namespace Graph

open Complexity MvPolynomial Relation

variable {n : ℕ}

/-- The double cover of an edge list on `n` vertices: the edge list on `n + n` vertices in
which every pair `(u, w)` gives the pair of `u` in the first copy and `w` in the second copy,
and the pair of `u` in the second copy and `w` in the first copy. -/
def doubleCover (es : List (Fin n × Fin n)) : List (Fin (n + n) × Fin (n + n)) :=
  es.flatMap fun p =>
    [(Fin.castAdd n p.1, Fin.natAdd n p.2), (Fin.natAdd n p.1, Fin.castAdd n p.2)]

/-- The pairs of the numbers of the ends of the edges of the double cover of a list of pairs of
numbers below `n`. -/
def doubleCoverPairs (n : ℕ) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  l.flatMap fun p => [(p.1, p.2 + n), (p.1 + n, p.2)]

/-- The numbers of the ends of the edges of the double cover. -/
theorem map_doubleCover (es : List (Fin n × Fin n)) :
    ((doubleCover es).map fun p => ((p.1 : ℕ), (p.2 : ℕ))) =
      doubleCoverPairs n (es.map fun p => ((p.1 : ℕ), (p.2 : ℕ))) := by
  simp [doubleCover, doubleCoverPairs, List.map_flatMap, List.flatMap_map]

/-- **Colourings with two colours and the double cover.** Let `lab` give the same number to two
vertices of the double cover of an edge list exactly when a chain of edges joins them. The
vertices of the edge list have a colouring with two colours in which the two entries of every
pair differ if and only if no vertex has the same number as its twin. -/
theorem exists_forall_ne_iff_forall_ne (es : List (Fin n × Fin n)) (lab : Fin (n + n) → ℕ)
    (hlab : ∀ x y, lab x = lab y ↔
      EqvGen (fun x y : Fin (n + n) => ∃ p ∈ doubleCover es, x = p.1 ∧ y = p.2) x y) :
    (∃ σ : Fin n → Bool, ∀ p ∈ es, σ p.1 ≠ σ p.2) ↔
      ∀ j : Fin n, lab (Fin.castAdd n j) ≠ lab (Fin.natAdd n j) := by
  constructor
  · rintro ⟨σ, hσ⟩ j hj
    have hf : ∀ x y,
        EqvGen (fun x y : Fin (n + n) => ∃ p ∈ doubleCover es, x = p.1 ∧ y = p.2) x y →
        (Fin.addCases (fun i => σ i) (fun i => !σ i) x : Bool) =
          Fin.addCases (fun i => σ i) (fun i => !σ i) y := by
      intro x y h
      induction h with
      | rel x y h =>
        obtain ⟨p, hp, rfl, rfl⟩ := h
        obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.mp hp
        have hne := hσ q hq
        rcases List.mem_pair.mp hpq with rfl | rfl
        · simp only [Fin.addCases_left, Fin.addCases_right]
          revert hne
          cases σ q.1 <;> cases σ q.2 <;> simp
        · simp only [Fin.addCases_left, Fin.addCases_right]
          revert hne
          cases σ q.1 <;> cases σ q.2 <;> simp
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have h := hf _ _ ((hlab _ _).mp hj)
    simp only [Fin.addCases_left, Fin.addCases_right] at h
    cases hj' : σ j <;> simp [hj'] at h
  · intro h
    refine ⟨fun j => decide (lab (Fin.castAdd n j) < lab (Fin.natAdd n j)), fun p hp => ?_⟩
    have h₁ : lab (Fin.castAdd n p.1) = lab (Fin.natAdd n p.2) :=
      (hlab _ _).mpr (EqvGen.rel _ _ ⟨(Fin.castAdd n p.1, Fin.natAdd n p.2),
        List.mem_flatMap.mpr ⟨p, hp, by simp⟩, rfl, rfl⟩)
    have h₂ : lab (Fin.natAdd n p.1) = lab (Fin.castAdd n p.2) :=
      (hlab _ _).mpr (EqvGen.rel _ _ ⟨(Fin.natAdd n p.1, Fin.castAdd n p.2),
        List.mem_flatMap.mpr ⟨p, hp, by simp⟩, rfl, rfl⟩)
    have h₃ := h p.2
    change decide (lab (Fin.castAdd n p.1) < lab (Fin.natAdd n p.1)) ≠
      decide (lab (Fin.castAdd n p.2) < lab (Fin.natAdd n p.2))
    rw [h₁, h₂]
    intro heq
    have := decide_eq_decide.mp heq
    omega

/-- The test for a colouring with two colours in which the ends of every edge differ, on the
number of vertices in unary and the pairs of the numbers of the ends: no number below `n` has
the label of its twin among the labels of the components of the double cover. -/
def bipartiteTest (p : List Unit × List (ℕ × ℕ)) : Bool :=
  (List.range p.1.length).all fun j =>
    !decide ((componentLabels (p.1.length + p.1.length)
        (doubleCoverPairs p.1.length p.2)).getD j 0 =
      (componentLabels (p.1.length + p.1.length)
        (doubleCoverPairs p.1.length p.2)).getD (j + p.1.length) 0)

/-- The test holds exactly when the vertices of the edge list have a colouring with two colours
in which the two entries of every pair differ. -/
theorem bipartiteTest_eq_true_iff (es : List (Fin n × Fin n)) :
    bipartiteTest (rawEdgeList es) = true ↔ ∃ σ : Fin n → Bool, ∀ p ∈ es, σ p.1 ≠ σ p.2 := by
  unfold rawEdgeList
  rw [exists_forall_ne_iff_forall_ne es
    (fun x => (componentLabels (n + n)
      ((doubleCover es).map fun p => ((p.1 : ℕ), (p.2 : ℕ)))).getD x 0)
    (fun x y => getD_componentLabels_eq_iff (doubleCover es) x y)]
  simp only [bipartiteTest, List.length_replicate, List.all_eq_true, List.mem_range,
    map_doubleCover, Bool.not_eq_true', decide_eq_false_iff_not, Fin.val_castAdd,
    Fin.val_natAdd]
  refine ⟨fun h j => ?_, fun h j hj => ?_⟩
  · rw [Nat.add_comm n j]
    exact h j j.2
  · have hj' := h ⟨j, hj⟩
    rwa [Nat.add_comm n j] at hj'

/-- A list of units is the list of as many units as its length. -/
private theorem replicate_length_unit (l : List Unit) : List.replicate l.length () = l :=
  (List.eq_replicate_iff.mpr ⟨rfl, fun _ _ => rfl⟩).symm

/-- The test is computed in polynomial time. -/
theorem polyTime_bipartiteTest : PolyTime bipartiteTest := by
  have hdc : PolyTime fun p : List Unit × List (ℕ × ℕ) =>
      (p.1 ++ p.1, doubleCoverPairs p.1.length p.2) := by
    unfold doubleCoverPairs
    fun_prop
  have hlab : PolyTime fun p : List Unit × List (ℕ × ℕ) =>
      componentLabels (p.1.length + p.1.length) (doubleCoverPairs p.1.length p.2) :=
    (polyTime_componentLabels.comp hdc).congr fun p => by simp
  have hlab' : PolyTime fun x : (List Unit × List (ℕ × ℕ)) × ℕ =>
      componentLabels (x.1.1.length + x.1.1.length) (doubleCoverPairs x.1.1.length x.1.2) :=
    hlab.comp PolyTime.fst'
  have hn : PolyTime fun x : (List Unit × List (ℕ × ℕ)) × ℕ => x.1.1.length :=
    PolyTime.fst'.fst.natLength
  have h₁ := PolyTime.listGetD_nat hlab' PolyTime.snd' (polyTime_const 0)
  have h₂ := PolyTime.listGetD_nat hlab' (PolyTime.snd'.add hn) (polyTime_const 0)
  exact PolyTime.all (p := fun (p : List Unit × List (ℕ × ℕ)) (j : ℕ) =>
      !decide ((componentLabels (p.1.length + p.1.length)
          (doubleCoverPairs p.1.length p.2)).getD j 0 =
        (componentLabels (p.1.length + p.1.length)
          (doubleCoverPairs p.1.length p.2)).getD (j + p.1.length) 0))
    (h₁.natEq h₂).bnot
    (PolyTime.listRange (PolyTime.fst'.congr fun p => (replicate_length_unit p.1).symm))

variable {d : ℕ} {K : Type*} [Field K] [Algebra ℚ K]

/-- **The value at `(-1, 0)` in polynomial time.** The value at `(-1, 0)` of the Tutte
polynomial of the multigraph of an edge list, as an element of a field with a basis over `ℚ`,
is computed in polynomial time from the number of vertices in unary and the pairs of the
numbers of the ends: it is `(-1) ^ (n + k)`, for `k` components, when the test for a colouring
with two colours holds, and `0` otherwise. -/
theorem exists_fieldPolyTime_tutte_neg_one_zero (β : Module.Basis (Fin d) ℚ K) :
    ∃ F : List Unit × List (ℕ × ℕ) → K, FieldPolyTime β F ∧
      ∀ {n : ℕ} (es : List (Fin n × Fin n)),
        F (rawEdgeList es) = aeval ![(-1 : K), 0] (Code.toGraph es).tuttePolynomialB := by
  have hk : PolyTime fun p : List Unit × List (ℕ × ℕ) =>
      List.replicate (p.1.length + componentCount p.1.length p.2) () :=
    (PolyTime.fst'.append polyTime_replicate_componentCount).congr fun p => by
      rw [List.replicate_add, replicate_length_unit]
  refine ⟨fun p => bif bipartiteTest p then
      (-1 : K) ^ (p.1.length + componentCount p.1.length p.2) else 0,
    FieldPolyTime.cond polyTime_bipartiteTest ((FieldPolyTime.const β (-1)).pow hk)
      (FieldPolyTime.const β 0), fun {n} es => ?_⟩
  have hT := aeval_intCast_intCast (A := K) (-1) 0 (Code.toGraph es).tuttePolynomialB
  rw [aeval_neg_one_zero_tuttePolynomial_toGraph] at hT
  push_cast at hT
  rw [hT]
  have hlen : (rawEdgeList es).1.length = n := List.length_replicate
  have hcount : componentCount n (rawEdgeList es).2 = (Code.toGraph es).numComponentsB :=
    (numComponentsB_toGraph_eq_componentCount es).symm
  dsimp only
  rw [hlen, hcount]
  by_cases h : ∃ σ : Fin n → Bool, ∀ p ∈ es, σ p.1 ≠ σ p.2
  · rw [(bipartiteTest_eq_true_iff es).mpr h, if_pos h]
    simp
  · rw [Bool.eq_false_iff.mpr fun h' => h ((bipartiteTest_eq_true_iff es).mp h'), if_neg h]
    simp

end Graph
