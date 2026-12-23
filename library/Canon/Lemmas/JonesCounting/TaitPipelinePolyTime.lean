import Canon.Lemmas.JonesCounting.TaitTables

/-!
# The checkerboard graph of a diagram in polynomial time

The list functions of `Canon/Lemmas/JonesCounting/TaitTables.lean` are computed in polynomial
time; the length of the table of the arcs is the parameter in unary of the searches for the
orbit labels.  The tables read from the word of a diagram are the tables of the diagram.

* `JonesCounting.IsRecordOf.edgeTable_eq_edgeTableOf`,
  `JonesCounting.IsRecordOf.overTable_eq_overTableOf`: the tables read from a word.
* `JonesCounting.polyTime_checkerBits`, `JonesCounting.polyTime_checkerTable`: the colouring and
  the smoothing of its state.
* `JonesCounting.polyTime_circleLabels`, `JonesCounting.polyTime_numVerts`: the labels of the
  circles and their number.
* `JonesCounting.polyTime_checkerStateBits`, `JonesCounting.polyTime_taitEdges`: the state of
  the colouring and the list of edges of the checkerboard graph.
-/

namespace JonesCounting

open Complexity Diagram Diagram.PD

attribute [local fun_prop] PolyTime.listGetD_nat

/-! ### The tables read from a word -/

section Record

variable {D : PD} {o : D.Orientation} {p : List ℕ × List Bool}

/-- The table of the arcs read from the word of a diagram is the table of the arcs of the
diagram. -/
theorem IsRecordOf.edgeTable_eq_edgeTableOf (h : IsRecordOf D o p) :
    edgeTable p = edgeTableOf D :=
  h.edgeTable_eq

/-- The table of the over darts read from the word of a diagram is the table of the over darts
of the diagram. -/
theorem IsRecordOf.overTable_eq_overTableOf (h : IsRecordOf D o p) :
    overTable p = overTableOf D := by
  apply List.ext_getElem
  · rw [overTable, List.length_map, dartRange, List.length_range, h.crossingsOf_eq, overTableOf,
      List.length_ofFn]
  · intro i h₁ h₂
    have hi : i < 4 * D.numCrossings := by
      rwa [overTableOf, List.length_ofFn] at h₂
    have h₃ := h.getD_overTable (D.dartEquiv.symm ⟨i, hi⟩)
    have h₄ : dartNumber (D.dartEquiv.symm ⟨i, hi⟩) = i := by
      rw [← coe_dartEquiv, Equiv.apply_symm_apply]
    rw [h₄, List.getD_eq_getElem _ _ h₁] at h₃
    rw [h₃]
    simp only [overTableOf, List.getElem_ofFn]

end Record

/-! ### Polynomial time -/

variable {γ : Type} [PCode γ]

/-- The numbers below the length of a list computed in polynomial time. -/
theorem polyTime_range_length {E : γ → List ℕ} (hE : PolyTime E) :
    PolyTime fun x => List.range (E x).length :=
  PolyTime.listRange hE.length

/-- The table of a fixed number of quarter turns on the numbers below the length of a list. -/
theorem polyTime_map_range_turnAt (k : ℕ) {E : γ → List ℕ} (hE : PolyTime E) :
    PolyTime fun x => (List.range (E x).length).map (turnAt k) :=
  PolyTime.map (g := fun _ i => turnAt k i) (by fun_prop) (polyTime_range_length hE)

/-- The checkerboard colouring of the darts is computed in polynomial time from the table of
the arcs. -/
theorem polyTime_checkerBits : PolyTime checkerBits := by
  have hmap : PolyTime fun E : List ℕ => E.map (turnAt 1) :=
    PolyTime.map (g := fun _ i => turnAt 1 i) (by fun_prop) polyTime_id
  have h₁ : PolyTime fun E : List ℕ =>
      orbitLabels [E.map (turnAt 1), (List.range E.length).map (turnAt 2)] E.length :=
    PolyTime.orbitLabels
      (PolyTime.cons hmap (PolyTime.cons (polyTime_map_range_turnAt 2 polyTime_id)
        (polyTime_const [])))
      (PolyTime.length polyTime_id)
  have h₂ : PolyTime fun E : List ℕ =>
      orbitLabels [E, (List.range E.length).map (turnAt 1)] E.length :=
    PolyTime.orbitLabels
      (PolyTime.cons polyTime_id (PolyTime.cons (polyTime_map_range_turnAt 1 polyTime_id)
        (polyTime_const [])))
      (PolyTime.length polyTime_id)
  have heq : PolyTime fun p : List ℕ × ℕ × ℕ => p.2.1 == p.2.2 :=
    (PolyTime.natEq (f := fun p : List ℕ × ℕ × ℕ => p.2.1) (g := fun p => p.2.2)
      (by fun_prop) (by fun_prop)).congr fun p => (beq_eq_decide _ _).symm
  exact PolyTime.zipWith (g := fun (_ : List ℕ) (a b : ℕ) => a == b) heq h₁ h₂

/-- The smoothing of the state of a colouring is computed in polynomial time as a table. -/
theorem polyTime_checkerTable : PolyTime checkerTable := by
  have hg : PolyTime fun p : List Bool × ℕ =>
      bif p.1.getD p.2 false then turnAt 3 p.2 else turnAt 1 p.2 := by fun_prop
  have hg' : PolyTime fun p : List Bool × ℕ =>
      if p.1.getD p.2 false then turnAt 3 p.2 else turnAt 1 p.2 :=
    hg.congr fun p => by cases p.1.getD p.2 false <;> rfl
  exact PolyTime.map (g := fun (χ : List Bool) (k : ℕ) =>
    if χ.getD k false then turnAt 3 k else turnAt 1 k) hg'
    (PolyTime.listRange (PolyTime.length polyTime_id))

/-- The two tables whose orbits are the circles of the checkerboard state are computed in
polynomial time. -/
theorem polyTime_circleTables :
    PolyTime fun E : List ℕ => [E, checkerTable (checkerBits E)] :=
  PolyTime.cons polyTime_id
    (PolyTime.cons (polyTime_checkerTable.comp polyTime_checkerBits) (polyTime_const []))

/-- The labels of the circles of the checkerboard state are computed in polynomial time from
the table of the arcs. -/
theorem polyTime_circleLabels : PolyTime circleLabels :=
  PolyTime.orbitLabels polyTime_circleTables (PolyTime.length polyTime_id)

/-- The number of circles of the checkerboard state is computed in polynomial time from the
table of the arcs. -/
theorem polyTime_numVerts : PolyTime numVerts :=
  PolyTime.cycleCount polyTime_circleTables (PolyTime.length polyTime_id)

/-- The numbers of the crossings, the numbers below a quarter of the length of the table of the
arcs, are computed in polynomial time. -/
theorem polyTime_range_length_div_four {E : γ → List ℕ} (hE : PolyTime E) :
    PolyTime fun x => List.range ((E x).length / 4) := by
  have hn : PolyTime fun x => (E x).length / 4 := by fun_prop
  exact PolyTime.listRange
    (PolyTime.unary_of_le hn hE.length fun x => Nat.div_le_self _ _)

/-- The checkerboard state is computed in polynomial time from the table of the arcs and the
table of the over darts. -/
theorem polyTime_checkerStateBits :
    PolyTime fun p : List ℕ × List Bool => checkerStateBits p.1 p.2 := by
  have hχ : PolyTime fun q : (List ℕ × List Bool) × ℕ => checkerBits q.1.1 :=
    polyTime_checkerBits.comp (by fun_prop)
  have hg : PolyTime fun q : (List ℕ × List Bool) × ℕ =>
      bif q.1.2.getD (4 * q.2) false then !(checkerBits q.1.1).getD (4 * q.2) false
      else (checkerBits q.1.1).getD (4 * q.2) false := by fun_prop
  have hg' : PolyTime fun q : (List ℕ × List Bool) × ℕ =>
      q.1.2.getD (4 * q.2) false != (checkerBits q.1.1).getD (4 * q.2) false :=
    hg.congr fun q => by
      cases q.1.2.getD (4 * q.2) false <;> cases (checkerBits q.1.1).getD (4 * q.2) false <;> rfl
  exact PolyTime.map (g := fun (p : List ℕ × List Bool) (c : ℕ) =>
    p.2.getD (4 * c) false != (checkerBits p.1).getD (4 * c) false) hg'
    (polyTime_range_length_div_four PolyTime.fst')

/-- **The edges of the checkerboard graph are computed in polynomial time** from the table of
the arcs and the table of the over darts. -/
theorem polyTime_taitEdges : PolyTime fun p : List ℕ × List Bool => taitEdges p.1 p.2 := by
  have hL : PolyTime fun q : (List ℕ × List Bool) × ℕ => circleLabels q.1.1 :=
    polyTime_circleLabels.comp (by fun_prop)
  have hS : PolyTime fun q : (List ℕ × List Bool) × ℕ => checkerStateBits q.1.1 q.1.2 :=
    polyTime_checkerStateBits.comp (by fun_prop)
  have hg : PolyTime fun q : (List ℕ × List Bool) × ℕ =>
      ((circleLabels q.1.1).getD (4 * q.2) 0, (circleLabels q.1.1).getD (4 * q.2 + 2) 0,
        !(checkerStateBits q.1.1 q.1.2).getD q.2 false) := by fun_prop
  exact PolyTime.map (g := fun (p : List ℕ × List Bool) (c : ℕ) =>
    ((circleLabels p.1).getD (4 * c) 0, (circleLabels p.1).getD (4 * c + 2) 0,
      !(checkerStateBits p.1 p.2).getD c false)) hg
    (polyTime_range_length_div_four PolyTime.fst')

/-! ### Composite forms

The same statements for tables that are themselves computed in polynomial time from a
parameter, in the form that `fun_prop` applies. -/

/-- The number of circles of the checkerboard state of a table of arcs computed in polynomial
time. -/
@[fun_prop]
theorem _root_.Complexity.PolyTime.numVerts {E : γ → List ℕ} (hE : PolyTime E) :
    PolyTime fun x => JonesCounting.numVerts (E x) :=
  PolyTime.comp (f := JonesCounting.numVerts) (g := E) polyTime_numVerts hE

/-- The edges of the checkerboard graph of two tables computed in polynomial time. -/
@[fun_prop]
theorem _root_.Complexity.PolyTime.taitEdges {E : γ → List ℕ} {O : γ → List Bool}
    (hE : PolyTime E) (hO : PolyTime O) :
    PolyTime fun x => JonesCounting.taitEdges (E x) (O x) :=
  PolyTime.comp (f := fun q : List ℕ × List Bool => JonesCounting.taitEdges q.1 q.2)
    (g := fun x => (E x, O x)) polyTime_taitEdges (hE.prodMk hO)

/-- There are at most as many circles as darts. -/
theorem numVerts_le (E : List ℕ) : numVerts E ≤ E.length := by
  unfold numVerts cycleCount
  exact (List.length_filter_le _ _).trans List.length_range.le

end JonesCounting
