/-
The two words of a link diagram are computed from one another in polynomial time.
-/
import Canon.Diagram.Code
import Canon.Lemmas.Diagram.CodeWord
import Canon.Lemmas.Diagram.Orientable
import Canon.Lemmas.JonesCounting.DartTables
import Canon.Lemmas.JonesCounting.ReadWord
import Canon.Lemmas.JonesCounting.WriteWord

/-!
# The record word and the word without directions

The word `Diagram.PD.code` of a diagram and the word `Diagram.PD.recordCode` of its crossing
records, with the labels `1, …, 2 n` and the signs, are computed from one another in polynomial
time.  Directions are found by following each component: of its two passages the one with the
least number of a dart is taken.

## Main results

* `FurtherTheory.exists_polyTime_recordCode_of_code`: one program turns the word of every diagram
  into the record word of that diagram with some orientation.
* `FurtherTheory.exists_polyTime_code_of_recordCode`: one program turns a record word into the
  word of the diagram whose crossings are numbered from the end at which the under strand enters.
-/

open Diagram Complexity Computability JonesCounting

namespace FurtherTheory

namespace PDCodeFormats

/-- The number of crossings read from a list of numbers, cut off at its length. -/
def count (l : List ℕ) : ℕ := min (l.getD 0 0) l.length

/-- The number of the dart at the other end of the arc at the dart numbered `d`. -/
def partner (l : List ℕ) (d : ℕ) : ℕ := l.getD (1 + d) 0

/-- Whether the second end of the crossing `c` is over. -/
def oddBit (l : List ℕ) (c : ℕ) : Bool := decide (l.getD (1 + 4 * count l + c) 0 = 1)

/-- Whether the dart numbered `d` is over. -/
def overDart (l : List ℕ) (d : ℕ) : Bool :=
  bif decide (d % 2 = 1) then oddBit l (d / 4) else !oddBit l (d / 4)

/-- The table of the passage along the strands. -/
def strandTable (l : List ℕ) : List ℕ :=
  (List.range (4 * count l)).map fun d => turnAt 2 (partner l d)

/-- The least number on the passage through each dart. -/
def strandLabels (l : List ℕ) : List ℕ := orbitLabels [strandTable l] (4 * count l)

/-- Whether the chosen direction leaves at the dart numbered `d`. -/
def leaves (l : List ℕ) (d : ℕ) : Bool :=
  decide ((strandLabels l).getD d 0 < (strandLabels l).getD (partner l d) 0)

/-- The number of the end at which the arc at the dart numbered `d` leaves a crossing. -/
def leavingDart (l : List ℕ) (d : ℕ) : ℕ := bif leaves l d then d else partner l d

/-- The label, among `1, …, 2 n`, of the edge at the dart numbered `d`. -/
def labelOf (l : List ℕ) (d : ℕ) : ℕ :=
  2 * (leavingDart l d / 4) + bif overDart l (leavingDart l d) then 2 else 1

/-- The place of the first end of the under strand at the crossing `c`. -/
def underFirst (l : List ℕ) (c : ℕ) : ℕ := bif oddBit l c then 0 else 1

/-- The number of the dart at which the under strand enters the crossing `c`. -/
def underDart (l : List ℕ) (c : ℕ) : ℕ :=
  bif leaves l (4 * c + underFirst l c) then 4 * c + (underFirst l c + 2)
  else 4 * c + underFirst l c

/-- Whether the crossing `c` is positive. -/
def positive (l : List ℕ) (c : ℕ) : Bool :=
  bif oddBit l c then
    (bif leaves l (4 * c) then !leaves l (4 * c + 1) else leaves l (4 * c + 1))
  else (bif leaves l (4 * c) then leaves l (4 * c + 1) else !leaves l (4 * c + 1))

/-- The record of the crossing `c`. -/
def recordOf (l : List ℕ) (c : ℕ) : List ℕ :=
  [labelOf l (underDart l c), labelOf l (turnAt 1 (underDart l c)),
    labelOf l (turnAt 2 (underDart l c)), labelOf l (turnAt 1 (turnAt 2 (underDart l c))),
    bif positive l c then 1 else 0]

/-- The number of components without crossings. -/
def loopCount (l : List ℕ) : ℕ := l.length - 1 - 5 * count l

/-- The numbers of the record word, from those of the word without directions. -/
def recordNumbers (l : List ℕ) : List ℕ :=
  count l :: ((List.range (count l)).flatMap (recordOf l) ++ List.replicate (loopCount l) 0)

/-- The numbers of the word without directions, from those of a record word: the arcs join the
two places of each label. -/
def codeNumbers (l : List ℕ) : List ℕ :=
  crossingsOf (l, []) ::
    (edgeTable (l, []) ++ (crossingRange (l, [])).map (fun _ => 1) ++
      List.replicate (loopsOf (l, [])) 0)

section Correctness

variable (D : PD)

/-- The number of crossings is read back. -/
theorem count_codeList : count D.codeList = D.numCrossings := by
  have hlen := PD.CodeWord.length_codeList D
  rw [count, show D.codeList.getD 0 0 = D.numCrossings by simp [PD.codeList]]
  exact min_eq_left (by omega)

/-- The number of loops is read back. -/
theorem loopCount_codeList : loopCount D.codeList = D.loops := by
  rw [loopCount, count_codeList, PD.CodeWord.length_codeList]
  omega

/-- The arcs are read back. -/
theorem partner_codeList (d : D.Dart) :
    partner D.codeList (PD.dartNumber d) = PD.dartNumber (D.edge d) := by
  rw [partner, List.getD_eq_getElem?_getD,
    show 1 + PD.dartNumber d = 1 + D.dartIndex d from rfl, PD.CodeWord.getElem?_edge]
  rfl

/-- The over bits are read back. -/
theorem oddBit_codeList (c : D.Crossing) : oddBit D.codeList c = D.oddOver c := by
  rw [oddBit, count_codeList, List.getD_eq_getElem?_getD, PD.CodeWord.getElem?_oddOver]
  cases D.oddOver c <;> rfl

/-- The over ends are read back. -/
theorem overDart_codeList (d : D.Dart) :
    overDart D.codeList (PD.dartNumber d) = D.isOver d := by
  obtain ⟨c, i⟩ := d
  have key : ∀ (b : Bool) (i : ZMod 4),
      (bif decide (ZMod.val i % 2 = 1) then b else !b) = (decide (i = 1 ∨ i = 3) == b) := by
    decide
  have hm : PD.dartNumber (c, i) % 2 = ZMod.val i % 2 := by
    simp only [PD.dartNumber]
    omega
  rw [overDart, D.dartNumber_div, hm, oddBit_codeList, D.isOver_eq]
  exact key _ i

/-- The table of the passage along the strands is that of the diagram. -/
theorem strandTable_codeList :
    strandTable D.codeList = permTable D.dartEquiv (D.oppPerm * D.edgePerm) := by
  refine eq_permTable_of_getD D.dartEquiv _ ?_ fun d => ?_
  · simp [strandTable, count_codeList]
  · rw [PD.coe_dartEquiv, PD.coe_dartEquiv, List.getD_eq_getElem?_getD, strandTable]
    simp [count_codeList, D.dartNumber_lt d, partner_codeList, turnAt_dartNumber,
      PD.opp, PD.oppPerm, PD.edgePerm]
    rfl

/-- Two darts have one least number exactly when one passage runs through both. -/
theorem strandLabels_eq_iff (a b : D.Dart) :
    (strandLabels D.codeList).getD (PD.dartNumber a) 0 =
        (strandLabels D.codeList).getD (PD.dartNumber b) 0 ↔
      (D.oppPerm * D.edgePerm).SameCycle a b := by
  have h := getD_orbitLabels_eq_iff D.dartEquiv [D.oppPerm * D.edgePerm] a b
  rw [reflTransGen_singleton_iff] at h
  simpa [strandLabels, strandTable_codeList, count_codeList] using h

/-- The directions chosen by the program make an orientation. -/
theorem exists_orientation_leaves :
    ∃ o : D.Orientation, ∀ d, leaves D.codeList (PD.dartNumber d) = o.out d := by
  let f : Equiv.Perm D.Dart := D.oppPerm * D.edgePerm
  let c : D.Dart → ℕ := fun d => (strandLabels D.codeList).getD (PD.dartNumber d) 0
  have hc : ∀ d d', c d = c d' ↔ f.SameCycle d d' := strandLabels_eq_iff D
  have hne : ∀ d, c (D.edge d) ≠ c d := fun d h =>
    StateCircles.not_sameCycle_alpha (α := D.edgePerm) (τ := D.oppPerm) D.edge_edge D.edge_ne
      D.opp_opp D.opp_ne d ((hc _ _).1 h).symm
  have hopp : ∀ d, c (D.opp d) = c (D.edge d) := fun d =>
    (hc _ _).2 ⟨-1, by
      rw [zpow_neg_one, Equiv.Perm.inv_eq_iff_eq]
      show D.opp d = D.opp (D.edge (D.edge d))
      rw [D.edge_edge]⟩
  have hedge : ∀ d, c (D.edge (D.opp d)) = c d := fun d =>
    (hc _ _).2 ⟨1, by
      rw [zpow_one]
      show D.opp (D.edge (D.edge (D.opp d))) = d
      rw [D.edge_edge, D.opp_opp]⟩
  refine ⟨{ out := fun d => decide (c d < c (D.edge d))
            out_edge := fun d => ?_
            out_opp := fun d => ?_
            loopDir := fun _ => false }, fun d => ?_⟩
  · rw [D.edge_edge]
    by_cases h : c d < c (D.edge d)
    · simp [h, not_lt.2 h.le]
    · simp [h, lt_of_le_of_ne (not_lt.1 h) (hne d)]
  · rw [hopp, hedge]
    by_cases h : c d < c (D.edge d)
    · simp [h, not_lt.2 h.le]
    · simp [h, lt_of_le_of_ne (not_lt.1 h) (hne d)]
  · simp only [leaves, partner_codeList, c]

variable {D} {o : D.Orientation}

/-- The label of an edge is computed. -/
theorem labelOf_codeList (ho : ∀ d, leaves D.codeList (PD.dartNumber d) = o.out d) (d : D.Dart) :
    labelOf D.codeList (PD.dartNumber d) = D.edgeLabel o d := by
  have hl : leavingDart D.codeList (PD.dartNumber d) = PD.dartNumber (D.leavingEnd o d) := by
    rw [leavingDart, ho, partner_codeList, PD.leavingEnd]
    cases o.out d <;> simp
  rw [labelOf, hl, D.dartNumber_div, overDart_codeList, PD.edgeLabel]
  cases D.isOver (D.leavingEnd o d) <;> simp

/-- The end at which the under strand enters is computed. -/
theorem underDart_codeList (ho : ∀ d, leaves D.codeList (PD.dartNumber d) = o.out d)
    (c : D.Crossing) : underDart D.codeList c = PD.dartNumber (D.underIn o c) := by
  have h0 := ho (c, 0)
  have h1 := ho (c, 1)
  rw [show PD.dartNumber ((c, 0) : D.Dart) = 4 * (c : ℕ) + 0 from rfl] at h0
  rw [show PD.dartNumber ((c, 1) : D.Dart) = 4 * (c : ℕ) + 1 from rfl] at h1
  rw [underDart, underFirst, oddBit_codeList, PD.underIn]
  cases D.oddOver c
  · simp only [cond_false, Bool.false_eq_true, if_false, h1]
    cases o.out (c, 1) <;> rfl
  · simp only [cond_true, if_true, h0]
    cases o.out (c, 0) <;> rfl

/-- The sign is computed. -/
theorem positive_codeList (ho : ∀ d, leaves D.codeList (PD.dartNumber d) = o.out d)
    (c : D.Crossing) : positive D.codeList c = decide (D.sign o c = 1) := by
  have h0 := ho (c, 0)
  have h1 := ho (c, 1)
  rw [show PD.dartNumber ((c, 0) : D.Dart) = 4 * (c : ℕ) from rfl] at h0
  rw [show PD.dartNumber ((c, 1) : D.Dart) = 4 * (c : ℕ) + 1 from rfl] at h1
  rw [positive, oddBit_codeList, h0, h1, PD.sign]
  cases D.oddOver c <;> cases o.out (c, 0) <;> cases o.out (c, 1) <;> simp

/-- The record of a crossing is computed. -/
theorem recordOf_codeList (ho : ∀ d, leaves D.codeList (PD.dartNumber d) = o.out d)
    (c : D.Crossing) : recordOf D.codeList c = D.recordList o c := by
  simp only [recordOf, PD.recordList, underDart_codeList ho, turnAt_dartNumber,
    labelOf_codeList ho, positive_codeList ho, PD.rot, PD.opp, Nat.cast_one, Nat.cast_ofNat]
  by_cases h : D.sign o c = 1 <;> simp [h]

/-- The numbers of the record word are computed. -/
theorem recordNumbers_codeList (ho : ∀ d, leaves D.codeList (PD.dartNumber d) = o.out d) :
    recordNumbers D.codeList = D.numCrossings ::
      ((List.finRange D.numCrossings).flatMap (D.recordList o) ++
        List.replicate D.loops 0) := by
  rw [recordNumbers, count_codeList, loopCount_codeList, ← List.map_coe_finRange_eq_range,
    List.flatMap_map]
  simp only [recordOf_codeList ho]

/-- The numbers of the word without directions are computed from the records of a diagram whose
crossings are numbered from the end at which the under strand enters. -/
theorem codeNumbers_eq (h0 : ∀ c, D.isOver (c, 0) = false ∧ o.out (c, 0) = false) :
    codeNumbers (D.numCrossings :: ((List.finRange D.numCrossings).flatMap (D.recordList o) ++
      List.replicate D.loops 0)) = D.codeList := by
  set l := D.numCrossings :: ((List.finRange D.numCrossings).flatMap (D.recordList o) ++
    List.replicate D.loops 0) with hl
  let o' : D.Orientation := ⟨o.out, o.out_edge, o.out_opp, fun _ => false⟩
  let bits : List Bool := (List.ofFn fun c => D.isOver ((c, 0) : D.Dart)) ++
    (List.ofFn fun c => o'.out ((c, 0) : D.Dart)) ++ List.ofFn o'.loopDir
  have hp : IsRecordOf D o' (l, bits) := ⟨rfl, rfl⟩
  have hbits : bits = List.replicate (D.numCrossings + D.numCrossings + D.loops) false := by
    simp only [bits, o', (h0 _).1, (h0 _).2, List.ofFn_const, List.replicate_append_replicate]
  have hget : ∀ j, bits.getD j false = false := fun j => by
    rw [hbits, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl
  have hedge : edgeTable (l, []) = edgeTable (l, bits) := by
    have he : edgeAt (l, []) = edgeAt (l, bits) := funext fun d => by
      simp only [edgeAt, dartRange, crossingsOf, labelAt, recordAt, underStart, outOne,
        isPositive, overZero, outZero, hget, List.getD_nil, cond_false]
      rfl
    simp only [edgeTable, dartRange, crossingsOf, he]
  have hc : crossingsOf (l, []) = D.numCrossings := hp.crossingsOf_eq
  have hf : loopsOf (l, []) = D.loops := hp.loopsOf_eq
  have hodd : ∀ c, D.oddOver c = true := fun c => by
    have h := D.isOver_rot c 0
    rw [(h0 c).1, zero_add] at h
    exact h
  have hone : (crossingRange (l, [])).map (fun _ => 1) =
      (List.finRange D.numCrossings).map fun c => (D.oddOver c).toNat := by
    rw [crossingRange, hc, ← List.map_coe_finRange_eq_range, List.map_map]
    exact List.map_congr_left fun c _ => by simp [hodd c]
  rw [codeNumbers, hc, hf, hone, hedge, edgeTable, dartRange, hp.crossingsOf_eq,
    ← PD.CodeWord.map_dartIndex D, List.map_map, PD.codeList]
  congr 3
  exact List.map_congr_left fun d _ => hp.edgeAt_eq d

end Correctness

section PolynomialTime

attribute [local instance] Complexity.instPCodeMachineLetter
attribute [local fun_prop] PolyTime.listGetD_nat

variable {γ : Type} [PCode γ] {l : γ → List ℕ} {d : γ → ℕ}

/-- The number of crossings is read in polynomial time. -/
@[fun_prop]
theorem polyTime_count (hl : PolyTime l) : PolyTime fun x => count (l x) := by
  unfold count
  fun_prop

/-- The numbers below four times the crossings are listed in polynomial time. -/
theorem polyTime_range_four_count (hl : PolyTime l) :
    PolyTime fun x => List.range (4 * count (l x)) :=
  PolyTime.listRange (PolyTime.unaryMul (a := fun _ => 4) (polyTime_const _)
    (PolyTime.unaryMin (n := fun x => (l x).getD 0 0) (b := fun x => (l x).length)
      (by fun_prop) (by fun_prop)))

/-- An arc is read in polynomial time. -/
@[fun_prop]
theorem polyTime_partner (hl : PolyTime l) (hd : PolyTime d) :
    PolyTime fun x => partner (l x) (d x) := by
  unfold partner
  fun_prop

/-- An over bit is read in polynomial time. -/
@[fun_prop]
theorem polyTime_oddBit (hl : PolyTime l) (hd : PolyTime d) :
    PolyTime fun x => oddBit (l x) (d x) := by
  unfold oddBit
  fun_prop

/-- Whether an end is over is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_overDart (hl : PolyTime l) (hd : PolyTime d) :
    PolyTime fun x => overDart (l x) (d x) := by
  unfold overDart
  fun_prop

/-- The table of the passage along the strands is computed in polynomial time. -/
theorem polyTime_strandTable (hl : PolyTime l) : PolyTime fun x => strandTable (l x) :=
  PolyTime.map (g := fun x d => turnAt 2 (partner (l x) d))
    (by fun_prop) (polyTime_range_four_count hl)

/-- The least numbers on the passages are computed in polynomial time. -/
@[fun_prop]
theorem polyTime_strandLabels (hl : PolyTime l) : PolyTime fun x => strandLabels (l x) :=
  PolyTime.orbitLabels ((polyTime_strandTable hl).cons (polyTime_const []))
    (PolyTime.unaryMul (a := fun _ => 4) (polyTime_const _)
      (PolyTime.unaryMin (n := fun x => (l x).getD 0 0) (b := fun x => (l x).length)
        (by fun_prop) (by fun_prop)))

/-- The directions are computed in polynomial time. -/
@[fun_prop]
theorem polyTime_leaves (hl : PolyTime l) (hd : PolyTime d) :
    PolyTime fun x => leaves (l x) (d x) := by
  unfold leaves
  fun_prop

/-- The leaving end of an arc is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_leavingDart (hl : PolyTime l) (hd : PolyTime d) :
    PolyTime fun x => leavingDart (l x) (d x) := by
  unfold leavingDart
  fun_prop

/-- A label is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_labelOf (hl : PolyTime l) (hd : PolyTime d) :
    PolyTime fun x => labelOf (l x) (d x) := by
  unfold labelOf
  fun_prop

/-- The first end of an under strand is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_underFirst (hl : PolyTime l) (hd : PolyTime d) :
    PolyTime fun x => underFirst (l x) (d x) := by
  unfold underFirst
  fun_prop

/-- The entering end of an under strand is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_underDart (hl : PolyTime l) (hd : PolyTime d) :
    PolyTime fun x => underDart (l x) (d x) := by
  unfold underDart
  fun_prop

/-- A sign is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_positive (hl : PolyTime l) (hd : PolyTime d) :
    PolyTime fun x => positive (l x) (d x) := by
  unfold positive
  fun_prop

/-- A record is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_recordOf (hl : PolyTime l) (hd : PolyTime d) :
    PolyTime fun x => recordOf (l x) (d x) := by
  unfold recordOf
  fun_prop

/-- The numbers of the record word are computed in polynomial time. -/
theorem polyTime_recordNumbers : PolyTime recordNumbers := by
  have hu : PolyTime fun l : List ℕ => List.replicate (count l) () :=
    PolyTime.unaryMin (n := fun l : List ℕ => l.getD 0 0) (b := fun l => l.length)
      (by fun_prop) (by fun_prop)
  have hrec : PolyTime fun l : List ℕ => (List.range (count l)).flatMap (recordOf l) :=
    PolyTime.flatMap (g := fun (l : List ℕ) c => recordOf l c) (by fun_prop)
      (PolyTime.listRange hu)
  have hz : PolyTime fun l : List ℕ => List.replicate (loopCount l) 0 := by
    have hk : PolyTime fun l : List ℕ =>
        (List.replicate (min (loopCount l) l.length) ()).map fun _ => 0 :=
      PolyTime.map (g := fun (_ : List ℕ) (_ : Unit) => 0) (by fun_prop)
        (PolyTime.unaryMin (n := fun l : List ℕ => loopCount l) (b := fun l => l.length)
          (by unfold loopCount; fun_prop) (by fun_prop))
    refine hk.congr fun l => ?_
    rw [List.map_replicate, min_eq_left (by unfold loopCount; omega)]
  exact (polyTime_count polyTime_id).cons (hrec.append hz)

/-- The numbers of the word without directions are computed in polynomial time. -/
theorem polyTime_codeNumbers : PolyTime codeNumbers := by
  have hp : PolyTime fun l : List ℕ => (l, ([] : List Bool)) :=
    polyTime_id.prodMk (polyTime_const [])
  have hone : PolyTime fun l : List ℕ => (crossingRange (l, [])).map fun _ => 1 :=
    PolyTime.map (g := fun (_ : List ℕ) (_ : ℕ) => 1) (by fun_prop) (polyTime_crossingRange hp)
  have hz : PolyTime fun l : List ℕ => List.replicate (loopsOf (l, [])) 0 := by
    have hk : PolyTime fun l : List ℕ =>
        (List.replicate (min (loopsOf (l, [])) l.length) ()).map fun _ => 0 :=
      PolyTime.map (g := fun (_ : List ℕ) (_ : Unit) => 0) (by fun_prop)
        (PolyTime.unaryMin (n := fun l : List ℕ => loopsOf (l, [])) (b := fun l => l.length)
          (polyTime_loopsOf hp) (by fun_prop))
    refine hk.congr fun l => ?_
    rw [List.map_replicate, min_eq_left (by simp only [loopsOf]; omega)]
  exact (polyTime_crossingsOf hp).cons (((polyTime_edgeTable hp).append hone).append hz)

/-- Writing the numbers read from a word, after a program on them, is polynomial time. -/
theorem polyTime_rewrite {F : List ℕ → List ℕ} (hF : PolyTime F) :
    PolyTime fun w : List Γ' => natListCode (F (readNatsBits w).1) :=
  PolyTime.flatMap (g := fun (_ : List Γ') (m : ℕ) => binaryNat m ++ [Γ'.comma])
    ((polyTime_binaryNat.comp PolyTime.snd').append (polyTime_const _))
    (hF.comp polyTime_readNatsBits.fst)

end PolynomialTime

end PDCodeFormats

section Main

attribute [local instance] Complexity.instPCodeMachineLetter

open PDCodeFormats

/-- **From the word without directions to a record word.**  One program in polynomial time takes
the word of every diagram to the word of crossing records of that diagram for an orientation of
it: labels `1, …, 2 n` from the entering under end, and signs. -/
theorem exists_polyTime_recordCode_of_code :
    ∃ f : List Γ' → List Γ', PolyTime f ∧
      ∀ D : PD, ∃ o : D.Orientation, f D.code = D.recordCode o := by
  refine ⟨fun w => natListCode (recordNumbers (readNatsBits w).1),
    polyTime_rewrite polyTime_recordNumbers, fun D => ?_⟩
  obtain ⟨o, ho⟩ := exists_orientation_leaves D
  refine ⟨o, ?_⟩
  show natListCode (recordNumbers (readNatsBits D.code).1) = _
  rw [PD.code, readNatsBits_natListCode, recordNumbers_codeList ho]
  rfl

/-- **From a record word to the word without directions.**  One program in polynomial time takes
the record word of every oriented diagram to the word without directions of the diagram that has
the same records with every crossing numbered from the end at which the under strand enters. -/
theorem exists_polyTime_code_of_recordCode :
    ∃ g : List Γ' → List Γ', PolyTime g ∧
      ∀ (D : PD) (o : D.Orientation), (∀ c, D.isOver (c, 0) = false ∧ o.out (c, 0) = false) →
        g (D.recordCode o) = D.code := by
  refine ⟨fun w => natListCode (codeNumbers (readNatsBits w).1),
    polyTime_rewrite polyTime_codeNumbers, fun D o h0 => ?_⟩
  show natListCode (codeNumbers (readNatsBits (D.recordCode o)).1) = _
  rw [PD.recordCode, readNatsBits_natListCode, codeNumbers_eq h0]
  rfl

end Main

end FurtherTheory
