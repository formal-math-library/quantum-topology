import Canon.Lemmas.Complexity.NumberField.Computable
import Canon.Lemmas.Complexity.PolyTime.IntDet
import Canon.Lemmas.Graph.EdgeListOrbits
import Canon.Lemmas.Graph.TutteForest
import Canon.Lemmas.JonesCounting.LaplacianTables
import Canon.Lemmas.LinkPoly.TaitLaplacian

/-!
# The Tutte polynomial at `(1, 1)` in polynomial time

The value at `x = y = 1` of the Tutte polynomial of the multigraph of an edge list is the number
of its maximal forests, the determinant of the Laplacian with `1` added on the diagonal at one
vertex of every connected component (`Graph.eval_one_one_tuttePolynomial_toGraph`). Here the
vertex of a component is the one with the least number, read from a list `lab` that gives to
every vertex the least number of a vertex of its component: the vertices `i` with
`lab[i] = i`.

* `Graph.forestTable`: the table of this matrix, with entries written as pairs of natural
  numbers `(a, b)` standing for `a - b`, built from the list of labels, the pairs of the numbers
  of the ends of the edges and the number of vertices.
* `Graph.intDet_forestTable`: `Complexity.intDet` of the table is the value of the Tutte
  polynomial at `(1, 1)`.
* `Graph.polyTime_forestTable`: the table is computed in polynomial time.
* `Graph.exists_fieldPolyTime_tutte_one_one`: the value at `(1, 1)`, as an element of any field
  with a basis over `ℚ`, is computed in polynomial time from the number of vertices in unary and
  the pairs, with the labels `Graph.componentLabels`.
-/

namespace Graph

open Complexity JonesCounting MvPolynomial Relation

/-- The pairs of numbers of a list as edges with the sign `+`, the form in which
`JonesCounting.lapEntry` reads the edges of a multigraph. -/
def plusEdges (ps : List (ℕ × ℕ)) : List (ℕ × ℕ × Bool) :=
  ps.map fun p => (p.1, p.2, true)

/-- The table of the Laplacian of the multigraph with the pairs `ps` of numbers below `N` as
edges, with `1` added on the diagonal at every `i` with `lab[i] = i`. The entries are pairs of
natural numbers `(a, b)` standing for `a - b`. -/
def forestTable (lab : List ℕ) (ps : List (ℕ × ℕ)) (N : ℕ) : List (List (ℕ × ℕ)) :=
  (List.range N).map fun i => (List.range N).map fun j =>
    (((plusEdges ps).filter (lapPlus i j)).length +
        (if i = j ∧ lab.getD i 0 = i then 1 else 0),
      ((plusEdges ps).filter (lapMinus i j)).length)

/-- The value of `forestTable`: the rows of a function on `Fin N × Fin N` whose entries stand
for those of the Laplacian plus the diagonal of the numbers that are their own label. -/
theorem forestTable_eq (lab : List ℕ) (ps : List (ℕ × ℕ)) (N : ℕ) :
    ∃ T : Fin N → Fin N → ℕ × ℕ, forestTable lab ps N = List.ofFn (fun i => List.ofFn (T i)) ∧
      ∀ i j : Fin N, ((T i j).1 : ℤ) - (T i j).2 =
        lapEntry (plusEdges ps) i j +
          if (i : ℕ) = j ∧ lab.getD i 0 = i then 1 else 0 := by
  refine ⟨fun i j => (((plusEdges ps).filter (lapPlus i j)).length +
      (if (i : ℕ) = j ∧ lab.getD i 0 = i then 1 else 0),
    ((plusEdges ps).filter (lapMinus i j)).length),
    map_range_map_range_eq_ofFn (fun i j : ℕ =>
      (((plusEdges ps).filter (lapPlus i j)).length +
        (if i = j ∧ lab.getD i 0 = i then 1 else 0),
      ((plusEdges ps).filter (lapMinus i j)).length)) N, fun i j => ?_⟩
  rw [lapEntry_eq_sub]
  push_cast
  ring

/-- The table `forestTable` is computed in polynomial time from the labels, the pairs and the
number of its rows in unary. -/
theorem polyTime_forestTable {γ : Type} [PCode γ] {lab : γ → List ℕ} {ps : γ → List (ℕ × ℕ)}
    {N : γ → ℕ} (hlab : PolyTime lab) (hps : PolyTime ps)
    (hN : PolyTime fun c => List.replicate (N c) ()) :
    PolyTime fun c => forestTable (lab c) (ps c) (N c) := by
  have hes : PolyTime fun c => plusEdges (ps c) :=
    PolyTime.map (g := fun (_ : γ) (p : ℕ × ℕ) => (p.1, p.2, true))
      (PolyTime.snd'.fst.prodMk (PolyTime.snd'.snd.prodMk (polyTime_const true))) hps
  refine PolyTime.rangeTable hN ?_
  have hi : PolyTime fun q : (γ × ℕ) × ℕ => q.1.2 := PolyTime.fst'.snd
  have hj : PolyTime fun q : (γ × ℕ) × ℕ => q.2 := PolyTime.snd'
  have hl : PolyTime fun q : (γ × ℕ) × ℕ => (lab q.1.1).getD q.1.2 0 :=
    PolyTime.listGetD_nat (hlab.comp PolyTime.fst'.fst) hi (polyTime_const 0)
  have hcond : PolyTime fun q : (γ × ℕ) × ℕ =>
      decide (q.1.2 = q.2 ∧ (lab q.1.1).getD q.1.2 0 = q.1.2) :=
    ((hi.natEq hj).band (hl.natEq hi)).congr fun q => by simp
  exact ((polyTime_length_filter_lapPlus hes).add
    (PolyTime.ite hcond (polyTime_const 1) (polyTime_const 0))).prodMk
      (polyTime_length_filter_lapMinus hes)

/-- The Laplacian of the list of the pairs of numbers of an edge list, all with the sign `+`, is
the Laplacian of the multigraph with the positions of the list as edges. -/
theorem lapEntry_map_val {n : ℕ} (es : List (Fin n × Fin n)) (i j : Fin n) :
    lapEntry (plusEdges (es.map fun p => ((p.1 : ℕ), (p.2 : ℕ)))) i j =
      MatrixTree.laplacian (fun k : Fin es.length => es[k].1) (fun k => es[k].2)
        (fun _ => (1 : ℤ)) i j := by
  rw [plusEdges, List.map_map, ← List.ofFn_getElem_eq_map, lapEntry_ofFn, MatrixTree.laplacian,
    Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [MatrixTree.inc, Fin.val_inj]

/-- **The Tutte polynomial at `(1, 1)` as a determinant computed from a table.** Let `lab` give
to every vertex of the multigraph of an edge list the least number of a vertex joined to it by a
chain of edges. Then `Complexity.intDet` of the table `Graph.forestTable` is the value of the
Tutte polynomial at `x = y = 1`. -/
theorem intDet_forestTable {n : ℕ} (es : List (Fin n × Fin n)) (lab : List ℕ)
    (hlab : ∀ u : Fin n, IsLeast {j : ℕ | ∃ w : Fin n, (w : ℕ) = j ∧
      EqvGen (fun x y : Fin n => ∃ p ∈ es, x = p.1 ∧ y = p.2) u w} (lab.getD u 0)) :
    intDet (forestTable lab (es.map fun p => ((p.1 : ℕ), (p.2 : ℕ))) n) =
      NatDiff.ofInt (eval ![1, 1] (Code.toGraph es).tuttePolynomialB) := by
  classical
  have hrel : ∀ u w : Fin n, EqvGen (fun x y : Fin n => ∃ p ∈ es, x = p.1 ∧ y = p.2) u w ↔
      EqvGen (fun a b => (a, b) ∈ es) u w := by
    intro u w
    constructor
    · refine EqvGen.of_le ?_
      rintro a b ⟨p, hp, rfl, rfl⟩
      exact EqvGen.rel _ _ hp
    · exact EqvGen.of_le fun a b hab => EqvGen.rel _ _ ⟨(a, b), hab, rfl, rfl⟩
  have hsame : ∀ u w : Fin n, EqvGen (fun a b => (a, b) ∈ es) u w →
      lab.getD u 0 = lab.getD w 0 := by
    intro u w huw
    have huw' := (hrel u w).2 huw
    refine (hlab u).unique ?_
    have hw := hlab w
    refine ⟨?_, fun j hj => hw.2 ?_⟩
    · obtain ⟨x, hx, hwx⟩ := hw.1
      exact ⟨x, hx, EqvGen.trans _ _ _ huw' hwx⟩
    · obtain ⟨x, hx, hux⟩ := hj
      exact ⟨x, hx, EqvGen.trans _ _ _ (EqvGen.symm _ _ huw') hux⟩
  have hR : ∀ v, ∃! r, r ∈ (Finset.univ.filter fun v : Fin n => lab.getD v 0 = v) ∧
      EqvGen (fun a b => (a, b) ∈ es) v r := by
    intro v
    obtain ⟨w, hw, hvw⟩ := (hlab v).1
    have hvw' := (hrel v w).1 hvw
    refine ⟨w, ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hvw'⟩, ?_⟩
    · rw [← hsame v w hvw', hw]
    · rintro r ⟨hr, hvr⟩
      rw [Finset.mem_filter] at hr
      exact Fin.ext (by rw [← hr.2, ← hsame v r hvr, hw])
  obtain ⟨T, hT, hT'⟩ := forestTable_eq lab (es.map fun p => ((p.1 : ℕ), (p.2 : ℕ))) n
  rw [hT, intDet_ofFn, eval_one_one_tuttePolynomial_toGraph es _ hR]
  congr 2
  ext i j
  rw [Matrix.of_apply, NatDiff.val, hT', lapEntry_map_val, Matrix.add_apply,
    Matrix.diagonal_apply]
  congr 1
  by_cases hij : i = j
  · subst hij
    simp
  · have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    simp [hij, hij']

variable {d : ℕ} {K : Type*} [Field K] [Algebra ℚ K]

/-- The value at `(1, 1)` in a ring of a polynomial with integer coefficients is the image of
its value at `(1, 1)` in the integers. -/
theorem aeval_one_one_eq_intCast {A : Type*} [CommRing A] (p : MvPolynomial (Fin 2) ℤ) :
    aeval ![(1 : A), 1] p = ((eval ![1, 1] p : ℤ) : A) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

/-- **The value at `(1, 1)` in polynomial time.** The value at `x = y = 1` of the Tutte
polynomial of the multigraph of an edge list, as an element of a field with a basis over `ℚ`, is
computed in polynomial time from the number of vertices in unary and the pairs of the numbers of
the ends: it is the determinant of the table `Graph.forestTable` for the labels
`Graph.componentLabels` of the components. -/
theorem exists_fieldPolyTime_tutte_one_one (β : Module.Basis (Fin d) ℚ K) :
    ∃ F : List Unit × List (ℕ × ℕ) → K, FieldPolyTime β F ∧
      ∀ {n : ℕ} (es : List (Fin n × Fin n)),
        F (rawEdgeList es) = aeval ![(1 : K), 1] (Code.toGraph es).tuttePolynomialB := by
  have htab : PolyTime fun x : List Unit × List (ℕ × ℕ) =>
      forestTable (componentLabels x.1.length x.2) x.2 x.1.length :=
    polyTime_forestTable polyTime_componentLabels PolyTime.snd'
      (PolyTime.unary_of_length PolyTime.fst' fun _ => rfl)
  have hdet := polyTime_intDet.comp htab
  refine ⟨fun x =>
    ((intDet (forestTable (componentLabels x.1.length x.2) x.2 x.1.length)).1 : K) -
      ((intDet (forestTable (componentLabels x.1.length x.2) x.2 x.1.length)).2 : K),
    (FieldPolyTime.natCast β hdet.fst).sub (FieldPolyTime.natCast β hdet.snd), fun {n} es => ?_⟩
  dsimp only [rawEdgeList]
  rw [List.length_replicate, intDet_forestTable es _ (isLeast_getD_componentLabels es),
    aeval_one_one_eq_intCast]
  have h := NatDiff.val_ofInt (eval ![1, 1] (Code.toGraph es).tuttePolynomialB)
  rw [NatDiff.val] at h
  have h' := congrArg (Int.cast : ℤ → K) h
  push_cast at h'
  exact h'

end Graph
