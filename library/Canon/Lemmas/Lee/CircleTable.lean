/-
Tables of the circles of the states of a diagram, in natural numbers.
-/
import Canon.Diagram.Circle
import Mathlib.Data.Nat.Bitwise
import Mathlib.Logic.Function.Iterate

/-!
# Tables of circles

The darts of a diagram without circles that miss the crossings are numbered by
`Diagram.PD.dartRank`.  A table of a state gives for each number the number of its circle, a
neighbour nearer to a chosen dart of that circle, and the chosen darts, all packed into natural
numbers, so that a table is checked fast by the kernel.

* `KhovanovB.CircleTable`, `KhovanovB.CircleTable.IsValid`: the tables and their check.
* `KhovanovB.CircleTable.id_eq_iff`: two darts have one number exactly when they lie on one
  circle.
* `KhovanovB.CircleTable.bijective_circle`: the circles of the state are the numbers of the table.
-/

namespace KhovanovB

open Diagram

/-- A table of the circles of the state whose bits are `bits`. -/
structure CircleTable where
  /-- The state: bit `c` tells whether the crossing `c` carries the 1-smoothing. -/
  bits : ℕ
  /-- The number of circles. -/
  num : ℕ
  /-- The numbers of the circles of the darts, four bits each. -/
  idCode : ℕ
  /-- A neighbour of each dart, six bits each. -/
  parCode : ℕ
  /-- A dart on each circle, six bits each. -/
  repCode : ℕ

namespace CircleTable

/-- The number of the circle through a dart. -/
def id (T : CircleTable) (i : ℕ) : ℕ := (T.idCode >>> (4 * i)) % 16

/-- The chosen neighbour of a dart. -/
def par (T : CircleTable) (i : ℕ) : ℕ := (T.parCode >>> (6 * i)) % 64

/-- The chosen dart of a circle. -/
def rep (T : CircleTable) (j : ℕ) : ℕ := (T.repCode >>> (6 * j)) % 64

/-- The smoothing of a state on the numbers of the darts. -/
def smoothNum (over : ℕ → Bool) (m i : ℕ) : ℕ :=
  if over i = m.testBit (i / 4) then 4 * (i / 4) + (i % 4 + 1) % 4
  else 4 * (i / 4) + (i % 4 + 3) % 4

/-- The check of a table, for a diagram with `n` crossings whose arcs and upper strands are given
on the numbers of the darts; the chosen darts are reached within `depth` steps. -/
def IsValid (n : ℕ) (edge : ℕ → ℕ) (over : ℕ → Bool) (depth : ℕ) (T : CircleTable) :
    Prop :=
  T.bits < 2 ^ n ∧
    (∀ i < 4 * n, T.id (edge i) = T.id i ∧ T.id (smoothNum over T.bits i) = T.id i ∧
      T.id i < T.num ∧
      (T.par i = i ∨ T.par i = edge i ∨ T.par i = smoothNum over T.bits i) ∧
      T.par^[depth] i = T.rep (T.id i)) ∧
    ∀ j < T.num, T.rep j < 4 * n ∧ T.id (T.rep j) = j

instance (n : ℕ) (edge : ℕ → ℕ) (over : ℕ → Bool) (depth : ℕ) (T : CircleTable) :
    Decidable (T.IsValid n edge over depth) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

end CircleTable

/-- The arcs and the upper strands of a diagram on the numbers of the darts. -/
structure Numbering (D : PD) where
  /-- The arcs. -/
  edge : ℕ → ℕ
  /-- Whether the dart is on the upper strand. -/
  over : ℕ → Bool
  /-- The arcs are those of the diagram. -/
  edge_eq : ∀ d : D.Dart, edge (D.dartRank d) = D.dartRank (D.edge d)
  /-- The upper strands are those of the diagram. -/
  over_eq : ∀ d : D.Dart, over (D.dartRank d) = D.isOver d
  /-- Every component meets a crossing. -/
  loops_eq : D.loops = 0

/-- The state with the given bits. -/
def stateOf (D : PD) (m : ℕ) : D.State := fun c => m.testBit c.val

variable {D : PD}

/-- A dart has a number below four times the number of crossings. -/
theorem dartRank_lt (d : D.Dart) : D.dartRank d < 4 * D.numCrossings := by
  have h1 := d.1.isLt
  have h2 : d.2.val < 4 := ZMod.val_lt d.2
  simp only [PD.dartRank]
  omega

/-- Every number below four times the number of crossings is that of a dart. -/
theorem exists_dartRank_eq {i : ℕ} (h : i < 4 * D.numCrossings) :
    ∃ d : D.Dart, D.dartRank d = i := by
  refine ⟨(⟨i / 4, by omega⟩, ((i % 4 : ℕ) : ZMod 4)), ?_⟩
  simp only [PD.dartRank]
  rw [ZMod.val_natCast, Nat.mod_mod]
  omega

/-- The states with bits below two to the number of crossings are different. -/
theorem stateOf_inj {m m' : ℕ} (h : m < 2 ^ D.numCrossings) (h' : m' < 2 ^ D.numCrossings)
    (e : stateOf D m = stateOf D m') : m = m' := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < D.numCrossings
  · exact congrFun e ⟨i, hi⟩
  · have hp : 2 ^ D.numCrossings ≤ 2 ^ i := Nat.pow_le_pow_right two_pos (by omega)
    rw [Nat.testBit_eq_false_of_lt (h.trans_le hp), Nat.testBit_eq_false_of_lt (h'.trans_le hp)]

/-- Changing a crossing to the 1-smoothing sets a bit. -/
theorem update_stateOf (m : ℕ) (c : D.Crossing) :
    Function.update (stateOf D m) c true = stateOf D (m ||| 2 ^ c.val) := by
  funext k
  rw [Function.update_apply]
  simp only [stateOf, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hk : k = c
  · simp [hk]
  · simp [hk, Fin.val_ne_iff.2 (Ne.symm hk)]

namespace CircleTable

variable (K : Numbering D) {depth : ℕ} {T : CircleTable}

/-- The smoothing of a state is the smoothing of its bits. -/
theorem dartRank_smooth (m : ℕ) (d : D.Dart) :
    D.dartRank (D.smooth (stateOf D m) d) = smoothNum K.over m (D.dartRank d) := by
  obtain ⟨c, i⟩ := d
  have h4 : ∀ j : ZMod 4, (j + 1).val = (j.val + 1) % 4 ∧ (j - 1).val = (j.val + 3) % 4 := by
    decide
  have hi : i.val < 4 := ZMod.val_lt i
  have hdiv : (4 * c.val + i.val) / 4 = c.val := by omega
  have hmod : (4 * c.val + i.val) % 4 = i.val := by omega
  have ho := K.over_eq (c, i)
  simp only [PD.dartRank] at ho
  by_cases hb : D.isOver (c, i) = m.testBit c.val
  · have e : D.smooth (stateOf D m) (c, i) = (c, i + 1) := if_pos hb
    simp only [e, smoothNum, PD.dartRank, hdiv, hmod, ho, if_pos hb, (h4 i).1]
  · have e : D.smooth (stateOf D m) (c, i) = (c, i - 1) := if_neg hb
    simp only [e, smoothNum, PD.dartRank, hdiv, hmod, ho, if_neg hb, (h4 i).2]

variable (hT : T.IsValid D.numCrossings K.edge K.over depth)

include hT

/-- Darts on one circle have one number. -/
theorem id_eq_of_circleSetoid {d d' : D.Dart}
    (h : StateCircles.circleSetoid D.edge (D.smooth (stateOf D T.bits)) d d') :
    T.id (D.dartRank d) = T.id (D.dartRank d') := by
  induction h with
  | rel x y hxy =>
    have hx := hT.2.1 _ (dartRank_lt x)
    rcases hxy with rfl | rfl
    · rw [← K.edge_eq x, hx.1]
    · rw [dartRank_smooth K, hx.2.1]
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- A dart and its chosen neighbour lie on one circle, and so does the end of the way. -/
theorem exists_iterate_par (k : ℕ) (d : D.Dart) :
    ∃ d' : D.Dart, D.dartRank d' = T.par^[k] (D.dartRank d) ∧
      D.dartCircle (stateOf D T.bits) d' = D.dartCircle (stateOf D T.bits) d := by
  induction k generalizing d with
  | zero => exact ⟨d, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨e, he, hec⟩ : ∃ e : D.Dart, D.dartRank e = T.par (D.dartRank d) ∧
        D.dartCircle (stateOf D T.bits) e = D.dartCircle (stateOf D T.bits) d := by
      rcases (hT.2.1 _ (dartRank_lt d)).2.2.2.1 with h | h | h
      · exact ⟨d, h.symm, rfl⟩
      · exact ⟨D.edge d, by rw [h, K.edge_eq], D.dartCircle_edge _ d⟩
      · exact ⟨D.smooth (stateOf D T.bits) d, by rw [h, dartRank_smooth K],
          D.dartCircle_smooth _ d⟩
    obtain ⟨d', hd', hc⟩ := ih e
    exact ⟨d', by rw [hd', he, Function.iterate_succ_apply], hc.trans hec⟩

/-- **The numbers are the circles.**  Two darts have one number exactly when they lie on one
circle. -/
theorem id_eq_iff (d d' : D.Dart) : T.id (D.dartRank d) = T.id (D.dartRank d') ↔
    D.dartCircle (stateOf D T.bits) d = D.dartCircle (stateOf D T.bits) d' := by
  constructor
  · intro h
    obtain ⟨e, he, hec⟩ := exists_iterate_par K hT depth d
    obtain ⟨e', he', hec'⟩ := exists_iterate_par K hT depth d'
    have hee : e = e' := D.dartRank_injective (by
      rw [he, he', (hT.2.1 _ (dartRank_lt d)).2.2.2.2, (hT.2.1 _ (dartRank_lt d')).2.2.2.2, h])
    rw [← hec, hee, hec']
  · exact fun h => id_eq_of_circleSetoid K hT ((D.dartCircle_eq_iff_circleSetoid _ d d').1 h)

omit hT in
/-- The number of a circle, read off its first dart. -/
def circleId (T : CircleTable) : D.Circle (stateOf D T.bits) → ℕ
  | Sum.inl d => T.id (D.dartRank d.1)
  | Sum.inr _ => 0

/-- The number of the circle through a dart is the number of the dart. -/
theorem circleId_dartCircle (d : D.Dart) :
    circleId T (D.dartCircle (stateOf D T.bits) d) = T.id (D.dartRank d) :=
  (id_eq_of_circleSetoid K hT (D.circleSetoid_circleRoot _ d)).symm

omit hT in
include K in
/-- Every circle passes through a dart. -/
theorem exists_eq_dartCircle (C : D.Circle (stateOf D T.bits)) :
    ∃ d, C = D.dartCircle (stateOf D T.bits) d := by
  rcases D.exists_eq_dartCircle_or_eq_loopCircle _ C with h | ⟨l, -⟩
  · exact h
  · have h := K.loops_eq
    exact absurd l.isLt (by omega)

/-- The number of a circle is below the number of circles. -/
theorem circleId_lt (C : D.Circle (stateOf D T.bits)) : circleId T C < T.num := by
  obtain ⟨d, rfl⟩ := exists_eq_dartCircle K C
  rw [circleId_dartCircle K hT]
  exact (hT.2.1 _ (dartRank_lt d)).2.2.1

/-- **The circles are the numbers of the table.** -/
theorem bijective_circle :
    Function.Bijective (fun C : D.Circle (stateOf D T.bits) =>
      (⟨circleId T C, circleId_lt K hT C⟩ : Fin T.num)) := by
  refine ⟨fun C C' h => ?_, fun j => ?_⟩
  · obtain ⟨d, rfl⟩ := exists_eq_dartCircle K C
    obtain ⟨d', rfl⟩ := exists_eq_dartCircle K C'
    simp only [Fin.mk.injEq, circleId_dartCircle K hT] at h
    exact (id_eq_iff K hT d d').1 h
  · obtain ⟨d, hd⟩ := exists_dartRank_eq (hT.2.2 j j.isLt).1
    refine ⟨D.dartCircle _ d, Fin.ext ?_⟩
    simp only
    rw [circleId_dartCircle K hT, hd, (hT.2.2 j j.isLt).2]

end CircleTable

end KhovanovB
