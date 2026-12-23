import Canon.Lemmas.Complexity.PolyTime.Orbits
import Canon.Lemmas.Complexity.PolyTime.NatDiv
import Canon.Lemmas.Diagram.RecordCodeIso
import Canon.Lemmas.LinkPoly.JonesTableNat

/-!
# The tables of a link diagram read from its word

The word of an oriented link diagram (`Diagram.PD.recordCode`, followed by three rows of bits)
holds a list of numbers, namely the number of crossings, the records of the crossings and one
`0` for each component without crossings, and a list of bits, namely for each crossing whether
its first end lies on the over strand and whether the strand leaves there, and the directions
of the components without crossings.  This file reads from such a pair of lists the tables of
the diagram on the numbers `4 c + i` of its darts, by programs on lists that run in polynomial
time, and proves that the tables are those of the diagram.

* `JonesCounting.IsRecordOf`: the pair of lists is that of an oriented diagram.
* `JonesCounting.edgeTable`, `JonesCounting.edgeTable_eq`: the table of the arcs; the other end
  of an arc is found as the other dart with the same label.
* `JonesCounting.overTable`, `JonesCounting.signTable`: the over strands and the signs of the
  crossings.
* `JonesCounting.turnEdgeTable`: the tables of the arcs followed by a turn about the crossing;
  `JonesCounting.componentsOf`, `JonesCounting.componentsOf_eq`: the number of components.
* `JonesCounting.polyTime_edgeTable` and its companions: the programs run in polynomial time.
-/

namespace Diagram.PD

/-- The numbering `4 c + i` of the darts of a diagram, as an equivalence between the darts and
the numbers below four times the number of crossings. -/
noncomputable def dartEquiv (D : PD) : D.Dart ≃ Fin (4 * D.numCrossings) :=
  Equiv.ofBijective (fun d => ⟨dartNumber d, D.dartNumber_lt d⟩)
    ⟨fun _ _ h => dartNumber_injective (Fin.mk.inj h), fun j => by
      obtain ⟨d, hd⟩ := D.exists_dartNumber_eq j.isLt
      exact ⟨d, Fin.ext hd⟩⟩

/-- The number of a dart under `Diagram.PD.dartEquiv`. -/
@[simp]
theorem coe_dartEquiv (D : PD) (d : D.Dart) : (D.dartEquiv d : ℕ) = dartNumber d :=
  rfl

/-- The crossing of a dart from its number. -/
theorem dartNumber_div (D : PD) (d : D.Dart) : dartNumber d / 4 = d.1.val := by
  have h := ZMod.val_lt d.2
  simp only [dartNumber]
  omega

/-- The place of a dart at its crossing from its number. -/
theorem dartNumber_mod (D : PD) (d : D.Dart) : dartNumber d % 4 = ZMod.val d.2 := by
  have h := ZMod.val_lt d.2
  simp only [dartNumber]
  omega

variable (D : PD) (o : D.Orientation)

/-- The strand leaves a crossing at the leaving end of an edge. -/
theorem out_leavingEnd_eq_true (d : D.Dart) : o.out (D.leavingEnd o d) = true := by
  unfold leavingEnd
  split_ifs with h
  · exact h
  · rw [o.out_edge, Bool.not_eq_true']
    simpa using h

/-- The two ends of an edge have the same leaving end. -/
theorem leavingEnd_edge_eq (d : D.Dart) : D.leavingEnd o (D.edge d) = D.leavingEnd o d := by
  unfold leavingEnd
  rw [o.out_edge, D.edge_edge]
  cases h : o.out d <;> simp

/-- Two darts carry the same edge label exactly when they are the two ends of one edge, or
equal. -/
theorem edgeLabel_eq_iff_eq_or (d d' : D.Dart) :
    D.edgeLabel o d' = D.edgeLabel o d ↔ d' = d ∨ d' = D.edge d := by
  constructor
  · intro h
    have hl : D.leavingEnd o d' = D.leavingEnd o d := by
      unfold edgeLabel at h
      refine D.eq_of_isOver_eq_of_out o (Fin.ext ?_) ?_ (D.out_leavingEnd_eq_true o d')
        (D.out_leavingEnd_eq_true o d)
      · split_ifs at h <;> omega
      · cases h₁ : D.isOver (D.leavingEnd o d') <;> cases h₂ : D.isOver (D.leavingEnd o d) <;>
          simp only [h₁, h₂, Bool.false_eq_true, if_false, if_true] at h <;>
          first | rfl | omega
    unfold leavingEnd at hl
    split_ifs at hl with h₁ h₂ h₂
    · exact Or.inl hl
    · exact Or.inr hl
    · exact Or.inr (by rw [← hl, D.edge_edge])
    · exact Or.inl (by rw [← D.edge_edge d', hl, D.edge_edge])
  · rintro (rfl | rfl)
    · rfl
    · unfold edgeLabel
      rw [D.leavingEnd_edge_eq o d]

end Diagram.PD

namespace JonesCounting

open Diagram Diagram.PD Complexity

/-- The pair `p` of a list of numbers and a list of bits is that of the word of the oriented
diagram `(D, o)`: the numbers are the number of crossings, the records of the crossings and one
`0` for each component without crossings; the bits tell for each crossing whether its first end
lies on the over strand, then for each crossing whether the strand leaves there, then the
directions of the components without crossings. -/
def IsRecordOf (D : PD) (o : D.Orientation) (p : List ℕ × List Bool) : Prop :=
  p.1 = D.numCrossings ::
      ((List.finRange D.numCrossings).flatMap (D.recordList o) ++ List.replicate D.loops 0) ∧
    p.2 = (List.ofFn fun c => D.isOver ((c, 0) : Fin D.numCrossings × ZMod 4)) ++
      (List.ofFn fun c => o.out ((c, 0) : Fin D.numCrossings × ZMod 4)) ++ List.ofFn o.loopDir

/-- The number of crossings read from the numbers of a word, cut off at the length of the
list. -/
def crossingsOf (p : List ℕ × List Bool) : ℕ :=
  min (p.1.getD 0 0) p.1.length

/-- The numbers of the crossings read from a word. -/
def crossingRange (p : List ℕ × List Bool) : List ℕ :=
  List.range (crossingsOf p)

/-- The numbers of the darts read from a word. -/
def dartRange (p : List ℕ × List Bool) : List ℕ :=
  List.range (4 * crossingsOf p)

/-- The number at the place `k` of the record of the crossing `c`. -/
def recordAt (p : List ℕ × List Bool) (c k : ℕ) : ℕ :=
  p.1.getD (1 + 5 * c + k) 0

/-- Whether the first end of the crossing `c` lies on the over strand. -/
def overZero (p : List ℕ × List Bool) (c : ℕ) : Bool :=
  p.2.getD c false

/-- Whether the strand leaves the crossing `c` at its first end. -/
def outZero (p : List ℕ × List Bool) (c : ℕ) : Bool :=
  p.2.getD (crossingsOf p + c) false

/-- Whether the crossing `c` is positive: the last number of its record is `1`. -/
def isPositive (p : List ℕ × List Bool) (c : ℕ) : Bool :=
  decide (recordAt p c 4 = 1)

/-- Whether the strand leaves the crossing `c` at its second end, recovered from the direction
at the first end, the over strand and the sign. -/
def outOne (p : List ℕ × List Bool) (c : ℕ) : Bool :=
  bif (bif isPositive p c then overZero p c else !overZero p c) then outZero p c
  else !outZero p c

/-- Whether the dart with the number `d` lies on the over strand. -/
def overAt (p : List ℕ × List Bool) (d : ℕ) : Bool :=
  bif decide (d % 2 = 0) then overZero p (d / 4) else !overZero p (d / 4)

/-- The place at the crossing `c` of the dart at which the under strand enters, where the record
of the crossing begins. -/
def underStart (p : List ℕ × List Bool) (c : ℕ) : ℕ :=
  bif overZero p c then (bif outOne p c then 3 else 1) else (bif outZero p c then 2 else 0)

/-- The label of the edge at the dart with the number `d`, read from the record of its
crossing. -/
def labelAt (p : List ℕ × List Bool) (d : ℕ) : ℕ :=
  recordAt p (d / 4) ((d % 4 + 4 - underStart p (d / 4)) % 4)

/-- The number of the dart at the other end of the arc at the dart with the number `d`: the
other dart with the same label. -/
def edgeAt (p : List ℕ × List Bool) (d : ℕ) : ℕ :=
  ((dartRange p).filter fun d' =>
    !decide (d' = d) && decide (labelAt p d' = labelAt p d)).head?.getD 0

/-- The table of the arcs on the numbers of the darts. -/
def edgeTable (p : List ℕ × List Bool) : List ℕ :=
  (dartRange p).map (edgeAt p)

/-- The table of the over strands on the numbers of the darts. -/
def overTable (p : List ℕ × List Bool) : List Bool :=
  (dartRange p).map (overAt p)

/-- The table of the signs of the crossings: `true` at a positive crossing. -/
def signTable (p : List ℕ × List Bool) : List Bool :=
  (crossingRange p).map (isPositive p)

/-- The number of components without crossings read from a word. -/
def loopsOf (p : List ℕ × List Bool) : ℕ :=
  p.1.length - 1 - 5 * crossingsOf p

/-- The number of the dart reached from the dart with the number `d` by `k` quarter turns about
its crossing. -/
def turnAt (k d : ℕ) : ℕ :=
  4 * (d / 4) + (d % 4 + k) % 4

/-- The table of the arcs followed by `k` quarter turns about the crossing: for `k = 1` the
passage around the faces, for `k = 2` the passage along the strands. -/
def turnEdgeTable (k : ℕ) (p : List ℕ × List Bool) : List ℕ :=
  (edgeTable p).map (turnAt k)

/-- The number of components of the link read from a word. -/
def componentsOf (p : List ℕ × List Bool) : ℕ :=
  cycleCount [turnEdgeTable 2 p] (4 * crossingsOf p) / 2 + loopsOf p

/-! ### The tables are those of the diagram -/

/-- The member at the place `m * c + k` of the concatenation of lists of length `m`. -/
theorem getD_flatMap_of_length {α β : Type*} {m : ℕ} (f : α → List β) (d : β) :
    ∀ (l : List α), (∀ a ∈ l, (f a).length = m) → ∀ (c k : ℕ) (hc : c < l.length), k < m →
      (l.flatMap f).getD (m * c + k) d = (f l[c]).getD k d := by
  intro l
  induction l with
  | nil => intro _ c k hc; exact absurd hc (Nat.not_lt_zero _)
  | cons a l ih =>
    intro hl c k hc hk
    have ha : (f a).length = m := hl a List.mem_cons_self
    rw [List.flatMap_cons]
    cases c with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, List.getD_append _ _ _ _ (ha ▸ hk)]
      rfl
    | succ c =>
      have hc' : c < l.length := Nat.lt_of_succ_lt_succ hc
      rw [List.getD_append_right _ _ _ _ (by rw [ha, Nat.mul_succ]; omega), ha,
        show m * (c + 1) + k - m = m * c + k by rw [Nat.mul_succ]; omega]
      exact ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) c k hc' hk

variable {D : PD} {o : D.Orientation} {p : List ℕ × List Bool}

/-- The records of the crossings of a diagram hold five numbers each. -/
theorem length_flatMap_recordList (D : PD) (o : D.Orientation) :
    ((List.finRange D.numCrossings).flatMap (D.recordList o)).length = 5 * D.numCrossings := by
  simp [List.length_flatMap, recordList, Nat.mul_comm]

/-- The number of crossings is read from the word. -/
theorem IsRecordOf.crossingsOf_eq (h : IsRecordOf D o p) : crossingsOf p = D.numCrossings := by
  unfold crossingsOf
  rw [h.1, List.getD_cons_zero]
  refine min_eq_left ?_
  simp only [List.length_cons, List.length_append]
  have := length_flatMap_recordList D o
  omega

/-- The number of components without crossings is read from the word. -/
theorem IsRecordOf.loopsOf_eq (h : IsRecordOf D o p) : loopsOf p = D.loops := by
  unfold loopsOf
  rw [h.crossingsOf_eq, h.1]
  have := length_flatMap_recordList D o
  simp only [List.length_cons, List.length_append, List.length_replicate]
  omega

/-- The records of the crossings are read from the word. -/
theorem IsRecordOf.recordAt_eq (h : IsRecordOf D o p) (c : D.Crossing) {k : ℕ} (hk : k < 5) :
    recordAt p c k = (D.recordList o c).getD k 0 := by
  have hlen := length_flatMap_recordList D o
  unfold recordAt
  rw [h.1, show 1 + 5 * (c : ℕ) + k = (5 * (c : ℕ) + k) + 1 by omega, List.getD_cons_succ,
    List.getD_append _ _ _ _ (by rw [hlen]; have := c.isLt; omega),
    getD_flatMap_of_length (D.recordList o) 0 (List.finRange D.numCrossings)
      (fun a _ => by simp [recordList]) c k (by simp) hk]
  simp

/-- The first row of bits tells the over strands at the first ends. -/
theorem IsRecordOf.overZero_eq (h : IsRecordOf D o p) (c : D.Crossing) :
    overZero p c = D.isOver (c, 0) := by
  have hc := c.isLt
  unfold overZero
  rw [h.2, List.getD_append _ _ _ _ (by rw [List.length_append, List.length_ofFn]; omega),
    List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact hc),
    List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hc), List.getElem_ofFn]

/-- The second row of bits tells the directions at the first ends. -/
theorem IsRecordOf.outZero_eq (h : IsRecordOf D o p) (c : D.Crossing) :
    outZero p c = o.out (c, 0) := by
  have hc := c.isLt
  unfold outZero
  rw [h.crossingsOf_eq, h.2,
    List.getD_append _ _ _ _ (by
      rw [List.length_append, List.length_ofFn, List.length_ofFn]; omega),
    List.getD_append_right _ _ _ _ (by rw [List.length_ofFn]; omega),
    List.getD_eq_getElem _ _ (by rw [List.length_ofFn, List.length_ofFn]; omega),
    List.getElem_ofFn]
  simp

/-- The last number of a record tells the sign of the crossing. -/
theorem IsRecordOf.isPositive_eq (h : IsRecordOf D o p) (c : D.Crossing) :
    isPositive p c = decide (D.sign o c = 1) := by
  unfold isPositive
  rw [h.recordAt_eq c (by norm_num : 4 < 5)]
  by_cases hs : D.sign o c = 1 <;> simp [recordList, hs]

/-- The direction at the second end of a crossing is recovered from the word. -/
theorem IsRecordOf.outOne_eq (h : IsRecordOf D o p) (c : D.Crossing) :
    outOne p c = o.out (c, 1) := by
  have hodd : D.oddOver c = !D.isOver (c, 0) := D.isOver_rot c 0
  have hs : decide (D.sign o c = 1) = ((o.out (c, 0) == o.out (c, 1)) != D.oddOver c) := by
    unfold sign
    cases (o.out (c, 0) == o.out (c, 1)) != D.oddOver c <;> simp
  unfold outOne
  rw [h.isPositive_eq, h.overZero_eq, h.outZero_eq, hs, hodd]
  cases D.isOver (c, 0) <;> cases o.out (c, 0) <;> cases o.out (c, 1) <;> rfl

/-- The over strands are read from the word. -/
theorem IsRecordOf.overAt_eq (h : IsRecordOf D o p) (d : D.Dart) :
    overAt p (dartNumber d) = D.isOver d := by
  obtain ⟨c, i⟩ := d
  have hodd : D.oddOver c = !D.isOver (c, 0) := D.isOver_rot c 0
  have key : ∀ (b : Bool) (i : ZMod 4),
      (bif decide (ZMod.val i % 2 = 0) then b else !b) = (decide (i = 1 ∨ i = 3) == !b) := by
    decide
  have hm : dartNumber (c, i) % 2 = ZMod.val i % 2 := by
    simp only [dartNumber]
    omega
  have hi := D.isOver_eq c i
  rw [hodd] at hi
  unfold overAt
  rw [D.dartNumber_div, hm, h.overZero_eq, hi]
  exact key _ i

/-- The place at which the record of a crossing begins is read from the word. -/
theorem IsRecordOf.underStart_eq (h : IsRecordOf D o p) (c : D.Crossing) :
    underStart p c = ZMod.val (D.underIn o c).2 := by
  have hodd : D.oddOver c = !D.isOver (c, 0) := D.isOver_rot c 0
  unfold underStart underIn
  rw [h.overZero_eq, h.outZero_eq, h.outOne_eq, hodd]
  cases D.isOver (c, 0) <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false,
      cond_true, cond_false] <;>
    cases o.out (c, 0) <;> cases o.out (c, 1) <;> rfl

/-- The labels of the edges are read from the word. -/
theorem IsRecordOf.labelAt_eq (h : IsRecordOf D o p) (d : D.Dart) :
    labelAt p (dartNumber d) = D.edgeLabel o d := by
  obtain ⟨c, i⟩ := d
  obtain ⟨j, hj⟩ : ∃ j, D.underIn o c = (c, j) :=
    ⟨(D.underIn o c).2, Prod.ext (D.fst_underIn o c) rfl⟩
  have key : ∀ i j : ZMod 4,
      ((ZMod.val i + 4 - ZMod.val j) % 4 = 0 ∧ i = j) ∨
      ((ZMod.val i + 4 - ZMod.val j) % 4 = 1 ∧ i = j + 1) ∨
      ((ZMod.val i + 4 - ZMod.val j) % 4 = 2 ∧ i = j + 2) ∨
      ((ZMod.val i + 4 - ZMod.val j) % 4 = 3 ∧ i = j + 2 + 1) := by decide
  unfold labelAt
  rw [D.dartNumber_div, D.dartNumber_mod, h.underStart_eq, hj]
  rcases key i j with ⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨hk, rfl⟩ <;>
    rw [hk, h.recordAt_eq c (by norm_num)] <;> simp [recordList, hj, rot, opp]

/-- The arcs are read from the word: the other end of the arc at a dart is the other dart with
the same label. -/
theorem IsRecordOf.edgeAt_eq (h : IsRecordOf D o p) (d : D.Dart) :
    edgeAt p (dartNumber d) = dartNumber (D.edge d) := by
  have hmem : dartNumber (D.edge d) ∈ (dartRange p).filter fun d' =>
      !decide (d' = dartNumber d) && decide (labelAt p d' = labelAt p (dartNumber d)) := by
    rw [List.mem_filter, dartRange, h.crossingsOf_eq, List.mem_range]
    refine ⟨D.dartNumber_lt _, ?_⟩
    rw [h.labelAt_eq, h.labelAt_eq, (D.edgeLabel_eq_iff_eq_or o d (D.edge d)).2 (Or.inr rfl)]
    simpa using fun h' => D.edge_ne d (dartNumber_injective h')
  have hall : ∀ x ∈ (dartRange p).filter fun d' =>
      !decide (d' = dartNumber d) && decide (labelAt p d' = labelAt p (dartNumber d)),
      x = dartNumber (D.edge d) := by
    intro x hx
    rw [List.mem_filter, dartRange, h.crossingsOf_eq, List.mem_range] at hx
    obtain ⟨d', rfl⟩ := D.exists_dartNumber_eq hx.1
    have hx2 := hx.2
    rw [h.labelAt_eq, h.labelAt_eq] at hx2
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at hx2
    rcases (D.edgeLabel_eq_iff_eq_or o d d').1 hx2.2 with rfl | rfl
    · exact absurd rfl hx2.1
    · rfl
  unfold edgeAt
  cases hL : (dartRange p).filter fun d' =>
      !decide (d' = dartNumber d) && decide (labelAt p d' = labelAt p (dartNumber d)) with
  | nil => rw [hL] at hmem; cases hmem
  | cons a t =>
    have := hall a (by rw [hL]; exact List.mem_cons_self)
    rw [List.head?_cons, Option.getD_some, this]

/-- The member of a table on the numbers of the darts. -/
theorem getD_map_dartRange (h : IsRecordOf D o p) {β : Type*} (f : ℕ → β) (b : β)
    (d : D.Dart) : ((dartRange p).map f).getD (dartNumber d) b = f (dartNumber d) := by
  have hd : dartNumber d < ((dartRange p).map f).length := by
    rw [List.length_map, dartRange, List.length_range, h.crossingsOf_eq]
    exact D.dartNumber_lt d
  rw [List.getD_eq_getElem _ _ hd, List.getElem_map]
  simp [dartRange]

/-- **The table of the arcs read from the word** is the table of the arcs of the diagram on the
numbers of its darts. -/
theorem IsRecordOf.edgeTable_eq (h : IsRecordOf D o p) :
    edgeTable p = permTable D.dartEquiv D.edgePerm := by
  refine eq_permTable_of_getD D.dartEquiv D.edgePerm ?_ fun d => ?_
  · rw [edgeTable, List.length_map, dartRange, List.length_range, h.crossingsOf_eq]
  · rw [coe_dartEquiv, coe_dartEquiv, edgeTable, getD_map_dartRange h, h.edgeAt_eq]
    rfl

/-- The table of the over strands read from the word is that of the diagram. -/
theorem IsRecordOf.getD_overTable (h : IsRecordOf D o p) (d : D.Dart) :
    (overTable p).getD (dartNumber d) false = D.isOver d := by
  rw [overTable, getD_map_dartRange h, h.overAt_eq]

/-- The table of the signs read from the word is that of the diagram. -/
theorem IsRecordOf.getD_signTable (h : IsRecordOf D o p) (c : D.Crossing) :
    (signTable p).getD c false = decide (D.sign o c = 1) := by
  have hc : (c : ℕ) < ((crossingRange p).map (isPositive p)).length := by
    rw [List.length_map, crossingRange, List.length_range, h.crossingsOf_eq]
    exact c.isLt
  rw [signTable, List.getD_eq_getElem _ _ hc, List.getElem_map]
  simp only [crossingRange, List.getElem_range]
  exact h.isPositive_eq c

/-- The number of the dart reached by quarter turns about the crossing. -/
theorem turnAt_dartNumber (D : PD) (k : ℕ) (d : D.Dart) :
    turnAt k (dartNumber d) = dartNumber ((d.1, d.2 + (k : ZMod 4)) : D.Dart) := by
  obtain ⟨c, i⟩ := d
  unfold turnAt
  rw [D.dartNumber_div, D.dartNumber_mod]
  simp only [dartNumber, ZMod.val_add, ZMod.val_natCast]
  have := ZMod.val_lt i
  omega

/-- The table of the arcs followed by quarter turns, read from the word, is the table of the
permutation of the darts `(c, i) ↦ (c', i' + k)`, where `(c', i')` is the other end of the arc
at `(c, i)`. -/
theorem IsRecordOf.turnEdgeTable_eq (h : IsRecordOf D o p) (k : ℕ) (σ : Equiv.Perm D.Dart)
    (hσ : ∀ d, σ d = ((D.edge d).1, (D.edge d).2 + (k : ZMod 4))) :
    turnEdgeTable k p = permTable D.dartEquiv σ := by
  refine eq_permTable_of_getD D.dartEquiv σ ?_ fun d => ?_
  · rw [turnEdgeTable, List.length_map, h.edgeTable_eq, permTable, List.length_ofFn]
  · have hd : dartNumber d < (edgeTable p).length := by
      rw [h.edgeTable_eq, permTable, List.length_ofFn]
      exact D.dartNumber_lt d
    have hv : (edgeTable p)[dartNumber d] = dartNumber (D.edge d) := by
      rw [← List.getD_eq_getElem _ 0 hd, edgeTable, getD_map_dartRange h, h.edgeAt_eq]
    rw [coe_dartEquiv, coe_dartEquiv, turnEdgeTable,
      List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hd), List.getElem_map, hv,
      turnAt_dartNumber, hσ]

/-- The table of the passage along the strands. -/
theorem IsRecordOf.turnEdgeTable_two (h : IsRecordOf D o p) :
    turnEdgeTable 2 p = permTable D.dartEquiv (D.oppPerm * D.edgePerm) :=
  h.turnEdgeTable_eq 2 _ fun d => by
    rw [Equiv.Perm.mul_apply, D.edgePerm_apply, D.oppPerm_apply]
    simp [opp]

/-- **The number of components read from the word** is the number of components of the
diagram. -/
theorem IsRecordOf.componentsOf_eq (h : IsRecordOf D o p) :
    componentsOf p = D.numComponentsB := by
  rw [componentsOf, h.turnEdgeTable_two, h.crossingsOf_eq, h.loopsOf_eq,
    cycleCount_eq_numCycles D.dartEquiv (D.oppPerm * D.edgePerm)]
  rfl

/-! ### The programs run in polynomial time -/

section PolyTime

attribute [local fun_prop] PolyTime.listGetD_nat

variable {γ : Type} [PCode γ] {p : γ → List ℕ × List Bool}

/-- The number of crossings is read in polynomial time. -/
@[fun_prop]
theorem polyTime_crossingsOf (hp : PolyTime p) : PolyTime fun x => crossingsOf (p x) := by
  unfold crossingsOf
  fun_prop

/-- The number of crossings is read in polynomial time, in unary. -/
theorem polyTime_replicate_crossingsOf (hp : PolyTime p) :
    PolyTime fun x => List.replicate (crossingsOf (p x)) () :=
  PolyTime.unaryMin (n := fun x => (p x).1.getD 0 0) (b := fun x => (p x).1.length)
    (by fun_prop) (by fun_prop)

/-- The number of darts is read in polynomial time, in unary. -/
theorem polyTime_replicate_four_mul_crossingsOf (hp : PolyTime p) :
    PolyTime fun x => List.replicate (4 * crossingsOf (p x)) () :=
  PolyTime.unaryMul (a := fun _ => 4) (polyTime_const _) (polyTime_replicate_crossingsOf hp)

/-- The numbers of the crossings are listed in polynomial time. -/
@[fun_prop]
theorem polyTime_crossingRange (hp : PolyTime p) : PolyTime fun x => crossingRange (p x) :=
  PolyTime.listRange (polyTime_replicate_crossingsOf hp)

/-- The numbers of the darts are listed in polynomial time. -/
@[fun_prop]
theorem polyTime_dartRange (hp : PolyTime p) : PolyTime fun x => dartRange (p x) :=
  PolyTime.listRange (polyTime_replicate_four_mul_crossingsOf hp)

variable {c k d : γ → ℕ}

/-- The numbers of the records are read in polynomial time. -/
@[fun_prop]
theorem polyTime_recordAt (hp : PolyTime p) (hc : PolyTime c) (hk : PolyTime k) :
    PolyTime fun x => recordAt (p x) (c x) (k x) := by
  unfold recordAt
  fun_prop

/-- The over strands at the first ends are read in polynomial time. -/
@[fun_prop]
theorem polyTime_overZero (hp : PolyTime p) (hc : PolyTime c) :
    PolyTime fun x => overZero (p x) (c x) := by
  unfold overZero
  fun_prop

/-- The directions at the first ends are read in polynomial time. -/
@[fun_prop]
theorem polyTime_outZero (hp : PolyTime p) (hc : PolyTime c) :
    PolyTime fun x => outZero (p x) (c x) := by
  unfold outZero
  fun_prop

/-- The signs are read in polynomial time. -/
@[fun_prop]
theorem polyTime_isPositive (hp : PolyTime p) (hc : PolyTime c) :
    PolyTime fun x => isPositive (p x) (c x) := by
  unfold isPositive
  fun_prop

/-- The directions at the second ends are computed in polynomial time. -/
@[fun_prop]
theorem polyTime_outOne (hp : PolyTime p) (hc : PolyTime c) :
    PolyTime fun x => outOne (p x) (c x) := by
  unfold outOne
  fun_prop

/-- The over strands are computed in polynomial time. -/
@[fun_prop]
theorem polyTime_overAt (hp : PolyTime p) (hd : PolyTime d) :
    PolyTime fun x => overAt (p x) (d x) := by
  unfold overAt
  fun_prop

/-- The places at which the records begin are computed in polynomial time. -/
@[fun_prop]
theorem polyTime_underStart (hp : PolyTime p) (hc : PolyTime c) :
    PolyTime fun x => underStart (p x) (c x) := by
  unfold underStart
  fun_prop

/-- The labels of the edges are computed in polynomial time. -/
@[fun_prop]
theorem polyTime_labelAt (hp : PolyTime p) (hd : PolyTime d) :
    PolyTime fun x => labelAt (p x) (d x) := by
  unfold labelAt
  fun_prop

/-- The other end of an arc is found in polynomial time. -/
@[fun_prop]
theorem polyTime_edgeAt (hp : PolyTime p) (hd : PolyTime d) :
    PolyTime fun x => edgeAt (p x) (d x) := by
  unfold edgeAt
  fun_prop

/-- **The table of the arcs is computed in polynomial time.** -/
@[fun_prop]
theorem polyTime_edgeTable (hp : PolyTime p) : PolyTime fun x => edgeTable (p x) := by
  unfold edgeTable
  fun_prop

/-- The table of the over strands is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_overTable (hp : PolyTime p) : PolyTime fun x => overTable (p x) := by
  unfold overTable
  fun_prop

/-- The table of the signs is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_signTable (hp : PolyTime p) : PolyTime fun x => signTable (p x) := by
  unfold signTable
  fun_prop

/-- The number of components without crossings is read in polynomial time. -/
@[fun_prop]
theorem polyTime_loopsOf (hp : PolyTime p) : PolyTime fun x => loopsOf (p x) := by
  unfold loopsOf
  fun_prop

/-- Quarter turns on the numbers of the darts are computed in polynomial time. -/
@[fun_prop]
theorem polyTime_turnAt (hk : PolyTime k) (hd : PolyTime d) :
    PolyTime fun x => turnAt (k x) (d x) := by
  unfold turnAt
  fun_prop

/-- The tables of the arcs followed by quarter turns are computed in polynomial time. -/
@[fun_prop]
theorem polyTime_turnEdgeTable (k : ℕ) (hp : PolyTime p) :
    PolyTime fun x => turnEdgeTable k (p x) := by
  unfold turnEdgeTable
  fun_prop

/-- **The number of components of the link is computed in polynomial time** from the numbers
and the bits of the word. -/
@[fun_prop]
theorem polyTime_componentsOf (hp : PolyTime p) : PolyTime fun x => componentsOf (p x) := by
  have hts : PolyTime fun x => [turnEdgeTable 2 (p x)] := by fun_prop
  have hc : PolyTime fun x => cycleCount [turnEdgeTable 2 (p x)] (4 * crossingsOf (p x)) :=
    PolyTime.cycleCount hts (polyTime_replicate_four_mul_crossingsOf hp)
  unfold componentsOf
  fun_prop

end PolyTime

end JonesCounting
