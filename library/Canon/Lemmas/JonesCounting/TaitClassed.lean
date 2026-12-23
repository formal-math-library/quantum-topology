import Canon.Lemmas.Graph.Classed.PottsConn
import Canon.Lemmas.Graph.EdgeListOrbits
import Canon.Lemmas.Graph.TaitPlanar
import Canon.Lemmas.JonesCounting.ClassedTransfer
import Canon.Lemmas.JonesCounting.TableCounts
import Canon.Lemmas.JonesCounting.TaitColouring
import Canon.Lemmas.LinkPoly.JonesExactValues

/-!
# Questions about the Jones polynomial as questions about the checkerboard graph

The value at `t ^ (1 / 2) = x` of the Jones polynomial of an oriented diagram is a monomial
factor times the cluster sum of its checkerboard graph, a multigraph with two classes of edges
on the numbers of the darts: with `δ = -x - x⁻¹` the sum is taken at `q = δ ^ 2` with the weights
`δ * x` and `δ * x⁻¹` of the two classes. The graph and the factor are read from the word of the
diagram in polynomial time, so a reduction by questions to the Jones polynomial is a reduction
by questions to the cluster sum of multigraphs with two classes of edges.

* `JonesCounting.taitClassed`: the checkerboard graph of a code as a multigraph with classes.
* `JonesCounting.taitNumbers`, `JonesCounting.polyTime_taitNumbers`,
  `JonesCounting.IsRecordOf.natListCode_taitNumbers`: its word, read from the word of a diagram.
* `JonesCounting.taitFactor`, `JonesCounting.fieldPolyTime_taitFactor`,
  `JonesCounting.IsRecordOf.taitFactor_mul_pottsConn`: the factor, and the value of the Jones
  polynomial as the factor times the cluster sum.
* `Complexity.QueryReducible.pottsConn_of_jones`: the reduction by questions is carried over, by
  `Complexity.QueryReducible.classed_of_jones`.
-/

namespace JonesCounting

open Complexity Computability Diagram Diagram.PD LinkPoly

attribute [local instance] Complexity.instPCodeMachineLetter

/-! ### The graph -/

/-- The checkerboard graph of a code as a multigraph with two classes of edges: its vertices
are the numbers of the darts, the edge of a crossing joins the labels of the circles of the
checkerboard state through its darts `0` and `2`, and its class is `1` where the state has the
bit `true` and `0` elsewhere. The numbers that label no circle are vertices without edges. -/
noncomputable def taitClassed (D : PD) : Graph.Classed 2 :=
  ⟨4 * D.numCrossings, List.ofFn fun c : D.Crossing =>
    ((circleLabel D (c, 0), circleLabel D (c, 2)),
      if D.checkerState (checker D) c = true then 1 else 0)⟩

/-- **The checkerboard graph of a code is a planar instance.** -/
theorem isPlanarInstance_taitClassed (D : PD) : Graph.IsPlanarInstance (taitClassed D).toSym := by
  refine Graph.isPlanar_toGraph_map_inf_sup_of_isCircleLabel D (checker_rot_edge D)
    (checker_edge D) (isCircleLabel_circleLabel D) _
    ((List.length_map _).trans List.length_ofFn) ?_
  rintro ⟨k, hk⟩
  have hk' : k < (List.map
      (fun e : (Fin (4 * D.numCrossings) × Fin (4 * D.numCrossings)) × Fin 2 => s(e.1.1, e.1.2))
      (List.ofFn fun c : D.Crossing => ((circleLabel D (c, 0), circleLabel D (c, 2)),
        (if D.checkerState (checker D) c = true then 1 else 0 : Fin 2)))).length := hk
  change (List.map _ (List.ofFn _))[k]'hk' = _
  rw [List.getElem_map, List.getElem_ofFn]
  rfl

/-- The numbers of the word of the checkerboard graph, read from the numbers and bits of the
word of a diagram: the number of the darts, then the two ends and the class of every edge. -/
def taitNumbers (p : List ℕ × List Bool) : List ℕ :=
  4 * crossingsOf p ::
    (taitEdges (edgeTable p) (overTable p)).flatMap fun e => [e.1, e.2.1, bif e.2.2 then 0 else 1]

/-- The numbers of the word of the checkerboard graph are read in polynomial time. -/
theorem polyTime_taitNumbers : PolyTime taitNumbers := by
  have hid : PolyTime fun p : List ℕ × List Bool => p := polyTime_id
  have hn : PolyTime fun p : List ℕ × List Bool => crossingsOf p := polyTime_crossingsOf hid
  have he : PolyTime fun p : List ℕ × List Bool => taitEdges (edgeTable p) (overTable p) :=
    PolyTime.taitEdges (polyTime_edgeTable hid) (polyTime_overTable hid)
  unfold taitNumbers
  fun_prop

variable {D : PD} {o : D.Orientation} {p : List ℕ × List Bool}

/-- **The word of the checkerboard graph is read from the word of the diagram.** -/
theorem IsRecordOf.natListCode_taitNumbers (h : IsRecordOf D o p) :
    natListCode (taitNumbers p) = (taitClassed D).code := by
  rw [taitNumbers, h.crossingsOf_eq, h.edgeTable_eq_edgeTableOf, h.overTable_eq_overTableOf,
    taitEdges_eq]
  unfold Graph.Classed.code taitClassed
  dsimp only
  rw [List.ofFn_eq_map, List.ofFn_eq_map, List.flatMap_map, List.flatMap_map]
  congr 2
  refine List.flatMap_congr fun c _ => ?_
  cases D.checkerState (checker D) c <;> rfl

/-- The pairs of ends of the edges of the checkerboard graph read from the word of a diagram are
those of the checkerboard graph of the diagram. -/
theorem IsRecordOf.map_taitEdges_eq (h : IsRecordOf D o p) :
    ((taitEdges (edgeTable p) (overTable p)).map fun e => (e.1, e.2.1)) =
      (taitClassed D).edges.map fun e => ((e.1 : ℕ), (e.2 : ℕ)) := by
  rw [h.edgeTable_eq_edgeTableOf, h.overTable_eq_overTableOf, taitEdges_eq]
  unfold Graph.Classed.edges taitClassed
  dsimp only
  rw [List.map_ofFn, List.map_ofFn, List.map_ofFn]
  rfl

/-! ### The factor -/

section Factor

variable {K : Type*} [Field K]

/-- The factor between the value at `x` of the Jones polynomial of a diagram and the cluster sum
of its checkerboard graph, read from the numbers and bits of the word of the diagram: with
`δ = -x - x⁻¹`, `n` crossings of which `P` are positive and `M` negative, `l` components without
crossings, `a` crossings where the checkerboard state has the bit `true`, `v` circles of that
state and `k` components of the checkerboard graph on the `4 * n` numbers of the darts, it is
`(-1) ^ n * x ^ P * x⁻¹ ^ (2 * M) * δ ^ l * x ^ a / ((δ ^ 2) ^ (4 * n - v) * δ ^ (v + 1))` times
`(δ ^ 2) ^ k`. -/
noncomputable def taitFactor (x : K) (p : List ℕ × List Bool) : K :=
  (-1) ^ crossingsOf p * x ^ positiveCount p * x⁻¹ ^ (2 * negativeCount p) *
        ((-x - x⁻¹) ^ loopsOf p * x ^ stateTrueCount p) /
      (((-x - x⁻¹) ^ 2) ^ (4 * crossingsOf p - numVerts (edgeTable p)) *
        (-x - x⁻¹) ^ (numVerts (edgeTable p) + 1)) *
    ((-x - x⁻¹) ^ 2) ^ Graph.componentCount (4 * crossingsOf p)
      ((taitEdges (edgeTable p) (overTable p)).map fun e => (e.1, e.2.1))

/-- The table of the arcs read from a word has one entry for each dart. -/
theorem length_edgeTable (p : List ℕ × List Bool) : (edgeTable p).length = 4 * crossingsOf p := by
  rw [edgeTable, List.length_map, dartRange, List.length_range]

/-- The number of bits `true` of a list computed in polynomial time, in unary. -/
theorem polyTime_replicate_trueCount {γ : Type} [PCode γ] {l : γ → List Bool} (hl : PolyTime l) :
    PolyTime fun c => List.replicate (trueCount (l c)) () :=
  (PolyTime.filter (p := fun (_ : γ) (b : Bool) => b) PolyTime.snd' hl).length

/-- The number of bits `false` of a list computed in polynomial time, in unary. -/
theorem polyTime_replicate_falseCount {γ : Type} [PCode γ] {l : γ → List Bool}
    (hl : PolyTime l) : PolyTime fun c => List.replicate (falseCount (l c)) () :=
  (PolyTime.filter (p := fun (_ : γ) (b : Bool) => !b) (by fun_prop) hl).length

/-- **The factor is computed in polynomial time** in the arithmetic of a field with a finite
basis over `ℚ`, from the numbers and bits of a word. -/
theorem fieldPolyTime_taitFactor [Algebra ℚ K] {n : ℕ} (b : Module.Basis (Fin n) ℚ K) (x : K) :
    FieldPolyTime b (taitFactor x) := by
  have hid : PolyTime fun p : List ℕ × List Bool => p := polyTime_id
  have hn := polyTime_replicate_crossingsOf hid
  have h4n := polyTime_replicate_four_mul_crossingsOf hid
  have hP : PolyTime fun p : List ℕ × List Bool => List.replicate (positiveCount p) () :=
    polyTime_replicate_trueCount (polyTime_signTable hid)
  have hM : PolyTime fun p : List ℕ × List Bool => List.replicate (2 * negativeCount p) () :=
    PolyTime.unaryMul (a := fun _ => 2) (polyTime_const _)
      (polyTime_replicate_falseCount (polyTime_signTable hid))
  have hl : PolyTime fun p : List ℕ × List Bool => List.replicate (loopsOf p) () :=
    PolyTime.unary_of_le (b := fun p : List ℕ × List Bool => p.1.length) (polyTime_loopsOf hid)
      (by fun_prop) fun p => by
        change p.1.length - 1 - 5 * crossingsOf p ≤ p.1.length
        omega
  have ha : PolyTime fun p : List ℕ × List Bool => List.replicate (stateTrueCount p) () :=
    polyTime_replicate_trueCount (polyTime_checkerStateBits_tables hid)
  have hv : PolyTime fun p : List ℕ × List Bool => numVerts (edgeTable p) :=
    PolyTime.numVerts (polyTime_edgeTable hid)
  have hv1 : PolyTime fun p : List ℕ × List Bool =>
      List.replicate (numVerts (edgeTable p) + 1) () :=
    ((polyTime_const ()).cons (PolyTime.unary_of_le hv h4n fun p =>
      (numVerts_le _).trans (length_edgeTable p).le)).congr fun p => rfl
  have hd : PolyTime fun p : List ℕ × List Bool =>
      List.replicate (4 * crossingsOf p - numVerts (edgeTable p)) () :=
    PolyTime.unary_of_le (by fun_prop) h4n fun p => Nat.sub_le _ _
  have hpairs : PolyTime fun p : List ℕ × List Bool =>
      (taitEdges (edgeTable p) (overTable p)).map fun e => (e.1, e.2.1) :=
    PolyTime.map (g := fun (_ : List ℕ × List Bool) (e : ℕ × ℕ × Bool) => (e.1, e.2.1))
      (by fun_prop) (PolyTime.taitEdges (polyTime_edgeTable hid) (polyTime_overTable hid))
  have hk : PolyTime fun p : List ℕ × List Bool =>
      List.replicate (Graph.componentCount (4 * crossingsOf p)
        ((taitEdges (edgeTable p) (overTable p)).map fun e => (e.1, e.2.1))) () :=
    (Graph.polyTime_replicate_componentCount.comp (h4n.prodMk hpairs)).congr fun p => by
      rw [List.length_replicate]
  have hδ : FieldPolyTime b fun _ : List ℕ × List Bool => -x - x⁻¹ := FieldPolyTime.const b _
  have hx : FieldPolyTime b fun _ : List ℕ × List Bool => x := FieldPolyTime.const b _
  have hx' : FieldPolyTime b fun _ : List ℕ × List Bool => x⁻¹ := FieldPolyTime.const b _
  have h1 : FieldPolyTime b fun _ : List ℕ × List Bool => (-1 : K) := FieldPolyTime.const b _
  have h2 : FieldPolyTime b fun _ : List ℕ × List Bool => (-x - x⁻¹) ^ 2 :=
    FieldPolyTime.const b _
  exact (((((h1.pow hn).mul (hx.pow hP)).mul (hx'.pow hM)).mul
    ((hδ.pow hl).mul (hx.pow ha))).div ((h2.pow hd).mul (hδ.pow hv1))).mul (h2.pow hk)

/-- **The value of the Jones polynomial from the checkerboard graph read from the word.** Let
`x` be a nonzero element of a field with `δ = -x - x⁻¹` nonzero, and `p` the numbers and bits
of the word of an oriented diagram with at least one component. The factor
`JonesCounting.taitFactor x p` times the cluster sum of the checkerboard graph of the diagram at
`q = δ ^ 2`, with the weights `δ * x` of the class `0` and `δ * x⁻¹` of the class `1`, is the
value at `t ^ (1 / 2) = x` of the Jones polynomial. -/
theorem IsRecordOf.taitFactor_mul_pottsConn (h : IsRecordOf D o p) (hD : 0 < D.numComponentsB)
    (x : Kˣ) (hδ : -(x : K) - (x : K)⁻¹ ≠ 0) :
    taitFactor (x : K) p * (taitClassed D).pottsConn ((-(x : K) - (x : K)⁻¹) ^ 2)
        ![(-(x : K) - (x : K)⁻¹) * x, (-(x : K) - (x : K)⁻¹) * (x : K)⁻¹] =
      LaurentPolynomial.eval₂ (Int.castRingHom K) x (jones D o) := by
  have key := pow_mul_jonesAt_eq_sum_finset D o hD (checker_rot_edge D) (checker_edge D) x
  rw [← numVerts_eq, Units.val_inv_eq_inv_val] at key
  have hv : numVerts (edgeTableOf D) ≤ 4 * D.numCrossings :=
    (numVerts_le _).trans (length_edgeTableOf D).le
  set δ : K := -(x : K) - (x : K)⁻¹ with hδdef
  -- the components of the graph on the numbers of the darts
  have hk : Graph.componentCount (4 * crossingsOf p)
      ((taitEdges (edgeTable p) (overTable p)).map fun e => (e.1, e.2.1)) =
      Graph.edgeListComponents (taitClassed D).edges Finset.univ := by
    rw [h.map_taitEdges_eq, h.crossingsOf_eq, ← Graph.numComponentsB_toGraph]
    exact (Graph.numComponentsB_toGraph_eq_componentCount (taitClassed D).edges).symm
  -- the cluster sum as a sum over the sets of crossings
  have hsum := Graph.Classed.pow_mul_pottsConn_ofFn (fun c : D.Crossing =>
    ((circleLabel D (c, 0), circleLabel D (c, 2)),
      (if D.checkerState (checker D) c = true then 1 else 0 : Fin 2))) (δ ^ 2)
    ![δ * (x : K), δ * (x : K)⁻¹]
  dsimp only at hsum
  have hsum' : (δ ^ 2) ^ Graph.edgeListComponents (taitClassed D).edges Finset.univ *
      (taitClassed D).pottsConn (δ ^ 2) ![δ * (x : K), δ * (x : K)⁻¹] =
      (δ ^ 2) ^ (4 * D.numCrossings - numVerts (edgeTableOf D)) *
        ∑ T : Finset D.Crossing,
          (δ ^ 2) ^ StateCircles.numComponentsB D.edge
              (D.smooth (D.compState (D.checkerState (checker D))))
              (D.smooth (D.checkerState (checker D))) (Prod.fst : D.Dart → D.Crossing) T *
            ∏ c ∈ T, (δ * if D.checkerState (checker D) c = true then (x : K)⁻¹ else (x : K)) := by
    rw [taitClassed, hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hT := (isCircleLabel_circleLabel D).natCard_quotient_add T
    rw [← numVerts_eq, Nat.card_fin] at hT
    rw [← mul_assoc, ← pow_add]
    congr 1
    · congr 1
      have aux : ∀ f d v N : ℕ, f + v = d + N → v ≤ N → f = N - v + d := fun f d v N h₁ h₂ => by
        omega
      exact aux _ _ _ _ hT hv
    · refine Finset.prod_congr rfl fun c _ => ?_
      cases D.checkerState (checker D) c <;> simp
  have h1 : (δ ^ 2) ^ (4 * D.numCrossings - numVerts (edgeTableOf D)) ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ hδ)
  have h2 : δ ^ (numVerts (edgeTableOf D) + 1) ≠ 0 := pow_ne_zero _ hδ
  rw [eval₂_jones_eq_jonesAt, taitFactor, hk, h.crossingsOf_eq, h.positiveCount_eq,
    h.negativeCount_eq, h.loopsOf_eq, h.stateTrueCount_eq (getD_checkerStateBits D),
    h.edgeTable_eq_edgeTableOf, ← hδdef, mul_assoc, hsum', div_mul_eq_mul_div,
    div_eq_iff (mul_ne_zero h1 h2)]
  linear_combination (-(δ ^ 2) ^ (4 * D.numCrossings - numVerts (edgeTableOf D))) * key

end Factor

end JonesCounting

namespace Complexity

open Computability Diagram JonesCounting LinkPoly

attribute [local instance] Complexity.instPCodeMachineLetter

/-- **The questions about the Jones polynomial are carried to the checkerboard graph.** Let `x`
be a nonzero element of a field `K` with a finite basis `b` over `ℚ` and `δ = -x - x⁻¹` nonzero.
Let a function `g` be computed by questions to the problem of writing in the basis `b` the value
at `t ^ (1 / 2) = x` of the Jones polynomial of the oriented diagrams `ι a`, each with at least
one component and given by its record word followed by its three rows of bits. Let `P` be a
property of multigraphs that the checkerboard graphs `JonesCounting.taitClassed` of these
diagrams have. Then `g` is computed by questions to the problem of writing in the basis `b` the
cluster sum, at `q = δ ^ 2` with the weights `δ * x` and `δ * x⁻¹` of the two classes, of a
multigraph with two classes of edges that has the property `P`, given by its word. -/
theorem QueryReducible.pottsConn_of_jones {n : ℕ} {K : Type} [Field K] [Algebra ℚ K]
    (b : Module.Basis (Fin n) ℚ K) (x : Kˣ) (hδ : -(x : K) - (x : K)⁻¹ ≠ 0)
    {α₂ : Type} {ι : α₂ → Σ D : PD, D.Orientation} (hι : ∀ a, 0 < (ι a).1.numComponentsB)
    {g : List Bool → ℕ}
    (h : QueryReducible g
      (fun a : α₂ => (ι a).1.recordCode (ι a).2 ++
        ((List.ofFn fun c => (ι a).1.isOver ((c, 0) : Fin (ι a).1.numCrossings × ZMod 4)) ++
          (List.ofFn fun c => (ι a).2.out ((c, 0) : Fin (ι a).1.numCrossings × ZMod 4)) ++
          List.ofFn (ι a).2.loopDir).map Γ'.bit)
      (coordinateCode b)
      (fun a : α₂ => LaurentPolynomial.eval₂ (Int.castRingHom K) x (jones (ι a).1 (ι a).2)))
    {P : (Σ n : ℕ, List (Sym2 (Fin n))) → Prop} (hP : ∀ a, P (taitClassed (ι a).1).toSym) :
    QueryReducible g (fun G : {G : Graph.Classed 2 // P G.toSym} => G.1.code) (coordinateCode b)
      fun G => G.1.pottsConn ((-(x : K) - (x : K)⁻¹) ^ 2)
        ![(-(x : K) - (x : K)⁻¹) * x, (-(x : K) - (x : K)⁻¹) * (x : K)⁻¹] := by
  obtain ⟨B, hB⟩ := Graph.Classed.exists_polynomial_length_coordinateCode_pottsConn_le b
    ((-(x : K) - (x : K)⁻¹) ^ 2)
    ![(-(x : K) - (x : K)⁻¹) * x, (-(x : K) - (x : K)⁻¹) * (x : K)⁻¹]
  refine h.classed_of_jones b x B hB polyTime_taitNumbers (fieldPolyTime_taitFactor b (x : K))
    (fun a => taitClassed (ι a).1) Polynomial.X (fun a => ?_)
    (fun a p hp => hp.natListCode_taitNumbers)
    (fun a p hp => hp.taitFactor_mul_pottsConn (hι a) x hδ) hP
  have h2 : (taitClassed (ι a).1).2.length = (ι a).1.numCrossings := List.length_ofFn
  rw [Polynomial.eval_X, h2]
  exact Nat.le_add_right _ _

end Complexity
