import Canon.Lemmas.JonesCounting.TaitTables
import Canon.Lemmas.JonesCounting.Decode

/-!
# The tables of the signed Laplacian of the checkerboard graph

The checkerboard graph of a diagram is given by a list of edges `(u, w, bit)`
(`JonesCounting.taitEdges`); the entry `(i, j)` of its signed Laplacian is
`JonesCounting.lapEntry`. This file writes the Laplacian as tables of rows, in the three forms
that the closed forms of the Jones polynomial at the special points consume, and shows that the
tables are computed in polynomial time from the list of the edges and the number `N` of the
rows in unary:

* `JonesCounting.lapThree`, `JonesCounting.lapThree_eq`, `JonesCounting.polyTime_lapThree`: the
  entries modulo `3`;
* `JonesCounting.lapFour`, `JonesCounting.lapFour_eq`, `JonesCounting.polyTime_lapFour`: the
  entries modulo `4`;
* `JonesCounting.lapRooted`, `JonesCounting.lapRooted_eq`, `JonesCounting.polyTime_lapRooted`:
  the integer entries as pairs `(a, b)` standing for `a - b`, with the row and the column of a
  root and of every number that is not its own label replaced by those of the identity matrix.

An edge adds `1`, `-1` or `0` to an entry (`JonesCounting.lapTerm_eq`): on the diagonal an edge
with exactly one end at `i` adds its sign, off the diagonal an edge that joins `i` and `j` adds
the opposite of its sign. So an entry is the difference of two numbers of edges
(`JonesCounting.lapEntry_eq_sub`), each the length of a filtered list.
-/

namespace Complexity

variable {α β γ : Type} [PCode α] [PCode β] [PCode γ]

/-- The residue modulo `m` of a number computed in polynomial time, as a member of `Fin m`. -/
theorem PolyTime.finOfNat (m : ℕ) [NeZero m] {f : α → ℕ} (hf : PolyTime f) :
    PolyTime fun a => Fin.ofNat m (f a) := by
  have h := PolyTime.natLookup (hf.natMod (polyTime_const m))
    (F := fun j (_ : α) => Fin.ofNat m j) m fun j _ => polyTime_const _
  refine h.congr fun a => Fin.ext ?_
  rw [Fin.val_ofNat, Fin.val_ofNat, min_eq_left (Nat.mod_lt _ (NeZero.pos m)).le, Nat.mod_mod]

/-- A square table of values `f i j`, `i, j < n`, is computed in polynomial time when the
number `n` is given in unary and the values are computed in polynomial time. -/
theorem PolyTime.rangeTable {n : γ → ℕ} {f : γ → ℕ → ℕ → β}
    (hn : PolyTime fun c => List.replicate (n c) ())
    (hf : PolyTime fun q : (γ × ℕ) × ℕ => f q.1.1 q.1.2 q.2) :
    PolyTime fun c => (List.range (n c)).map fun i => (List.range (n c)).map fun j => f c i j :=
  PolyTime.map (g := fun c i => (List.range (n c)).map fun j => f c i j)
    (PolyTime.map (g := fun (q : γ × ℕ) j => f q.1 q.2 j) hf
      (PolyTime.listRange (hn.comp PolyTime.fst')))
    (PolyTime.listRange hn)

end Complexity

namespace JonesCounting

open Complexity PCode

/-! ### The two counts of an entry -/

/-- Whether an edge `(u, w, bit)` adds `1` to the entry `(i, j)` of the signed Laplacian: on the
diagonal, a `true` edge with exactly one end at `i`; off the diagonal, a `false` edge that
joins `i` and `j`. -/
def lapPlus (i j : ℕ) (e : ℕ × ℕ × Bool) : Bool :=
  bif decide (i = j) then e.2.2 && (decide (e.1 = i) != decide (e.2.1 = i))
  else !e.2.2 &&
    ((decide (e.1 = i) && decide (e.2.1 = j)) || (decide (e.1 = j) && decide (e.2.1 = i)))

/-- Whether an edge `(u, w, bit)` adds `-1` to the entry `(i, j)` of the signed Laplacian: the
edge with the other bit adds `1`. -/
def lapMinus (i j : ℕ) (e : ℕ × ℕ × Bool) : Bool :=
  lapPlus i j (e.1, e.2.1, !e.2.2)

/-- The summand of an edge in an entry of the signed Laplacian is `1`, `-1` or `0`. -/
theorem lapTerm_eq (i j : ℕ) (e : ℕ × ℕ × Bool) :
    ((if e.2.2 then 1 else -1) *
      (((if e.1 = i then 1 else 0) - (if e.2.1 = i then 1 else 0)) *
        ((if e.1 = j then 1 else 0) - (if e.2.1 = j then 1 else 0))) : ℤ) =
      (if lapPlus i j e then 1 else 0) - (if lapMinus i j e then 1 else 0) := by
  obtain ⟨u, w, b⟩ := e
  by_cases h₁ : u = i <;> by_cases h₂ : w = i <;> by_cases h₃ : u = j <;> by_cases h₄ : w = j <;>
    by_cases h₅ : i = j <;> cases b <;> simp_all [lapPlus, lapMinus]

/-- An entry of the signed Laplacian is the number of the edges that add `1` minus the number
of the edges that add `-1`. -/
theorem lapEntry_eq_sub (es : List (ℕ × ℕ × Bool)) (i j : ℕ) :
    lapEntry es i j =
      ((es.filter (lapPlus i j)).length : ℤ) - ((es.filter (lapMinus i j)).length : ℤ) := by
  induction es with
  | nil => simp [lapEntry]
  | cons e es ih =>
    have h : lapEntry (e :: es) i j = (if e.2.2 then 1 else -1) *
        (((if e.1 = i then 1 else 0) - (if e.2.1 = i then 1 else 0)) *
          ((if e.1 = j then 1 else 0) - (if e.2.1 = j then 1 else 0))) + lapEntry es i j := by
      simp [lapEntry]
    rw [h, ih, lapTerm_eq, List.filter_cons, List.filter_cons]
    cases lapPlus i j e <;> cases lapMinus i j e <;> simp <;> ring

/-- Whether an edge adds `1` to an entry is computed in polynomial time. -/
theorem polyTime_lapPlus {α : Type} [PCode α] {i j : α → ℕ} {e : α → ℕ × ℕ × Bool}
    (hi : PolyTime i) (hj : PolyTime j) (he : PolyTime e) :
    PolyTime fun a => lapPlus (i a) (j a) (e a) := by
  have hu : PolyTime fun a => (e a).1 := he.fst
  have hw : PolyTime fun a => (e a).2.1 := he.snd.fst
  have hb : PolyTime fun a => (e a).2.2 := he.snd.snd
  exact PolyTime.bif (hi.natEq hj)
    (PolyTime.bool₃ (fun b x y => b && (x != y)) hb (hu.natEq hi) (hw.natEq hi))
    (PolyTime.bool₃ (fun b z z' => !b && (z || z')) hb
      ((hu.natEq hi).band (hw.natEq hj)) ((hu.natEq hj).band (hw.natEq hi)))

/-- Whether an edge adds `-1` to an entry is computed in polynomial time. -/
theorem polyTime_lapMinus {α : Type} [PCode α] {i j : α → ℕ} {e : α → ℕ × ℕ × Bool}
    (hi : PolyTime i) (hj : PolyTime j) (he : PolyTime e) :
    PolyTime fun a => lapMinus (i a) (j a) (e a) :=
  polyTime_lapPlus hi hj (he.fst.prodMk (he.snd.fst.prodMk he.snd.snd.bnot))

/-- The numbers of the edges of the two kinds at an entry are computed in polynomial time from
the list of the edges and the two indices. -/
theorem polyTime_length_filter_lapPlus {γ : Type} [PCode γ] {es : γ → List (ℕ × ℕ × Bool)}
    (hes : PolyTime es) :
    PolyTime fun q : (γ × ℕ) × ℕ => ((es q.1.1).filter (lapPlus q.1.2 q.2)).length :=
  (PolyTime.filter (p := fun (q : (γ × ℕ) × ℕ) e => lapPlus q.1.2 q.2 e)
    (polyTime_lapPlus (PolyTime.fst'.fst.snd) (PolyTime.fst'.snd) PolyTime.snd')
    (hes.comp PolyTime.fst'.fst)).natLength

/-- The same for the edges that add `-1`. -/
theorem polyTime_length_filter_lapMinus {γ : Type} [PCode γ] {es : γ → List (ℕ × ℕ × Bool)}
    (hes : PolyTime es) :
    PolyTime fun q : (γ × ℕ) × ℕ => ((es q.1.1).filter (lapMinus q.1.2 q.2)).length :=
  (PolyTime.filter (p := fun (q : (γ × ℕ) × ℕ) e => lapMinus q.1.2 q.2 e)
    (polyTime_lapMinus (PolyTime.fst'.fst.snd) (PolyTime.fst'.snd) PolyTime.snd')
    (hes.comp PolyTime.fst'.fst)).natLength

/-- The images of the numbers below `N`, as the list of the values of a function on `Fin N`. -/
theorem map_range_eq_ofFn {A : Type*} (g : ℕ → A) (N : ℕ) :
    (List.range N).map g = List.ofFn fun i : Fin N => g i := by
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

/-- A square table of values, as a list of rows, is the list of the rows of a function on
`Fin N × Fin N`. -/
theorem map_range_map_range_eq_ofFn {A : Type*} (f : ℕ → ℕ → A) (N : ℕ) :
    ((List.range N).map fun i => (List.range N).map fun j => f i j) =
      List.ofFn fun i : Fin N => List.ofFn fun j : Fin N => f i j := by
  rw [map_range_eq_ofFn]
  exact congrArg List.ofFn (funext fun i => map_range_eq_ofFn _ N)

/-! ### The tables -/

/-- The signed Laplacian mod `3` as a table of rows (for `gaussThree`): the entry `(i, j)` is
the residue of the number of the edges that add `1` plus twice the number of those that add
`-1`. -/
def lapThree (es : List (ℕ × ℕ × Bool)) (N : ℕ) : List (List (Fin 3)) :=
  (List.range N).map fun i => (List.range N).map fun j =>
    Fin.ofNat 3 ((es.filter (lapPlus i j)).length + 2 * (es.filter (lapMinus i j)).length)

/-- The value of `lapThree`. -/
theorem lapThree_eq (es : List (ℕ × ℕ × Bool)) (N : ℕ) :
    ∃ T : Fin N → Fin N → Fin 3, lapThree es N = List.ofFn (fun i => List.ofFn (T i)) ∧
      ∀ i j, (((T i j : Fin 3) : ℕ) : ZMod 3) = ((lapEntry es i j : ℤ) : ZMod 3) := by
  refine ⟨fun i j => Fin.ofNat 3 ((es.filter (lapPlus i j)).length +
    2 * (es.filter (lapMinus i j)).length), map_range_map_range_eq_ofFn _ N, fun i j => ?_⟩
  have h2 : (2 : ZMod 3) = -1 := by decide
  rw [Fin.val_ofNat, ZMod.natCast_mod, lapEntry_eq_sub]
  push_cast
  rw [h2]
  ring

/-- The signed Laplacian mod `4` as a table of rows (for `gaussFour`): the entry `(i, j)` is
the residue of the number of the edges that add `1` plus three times the number of those that
add `-1`. -/
def lapFour (es : List (ℕ × ℕ × Bool)) (N : ℕ) : List (List (Fin 4)) :=
  (List.range N).map fun i => (List.range N).map fun j =>
    Fin.ofNat 4 ((es.filter (lapPlus i j)).length + 3 * (es.filter (lapMinus i j)).length)

/-- The value of `lapFour`. -/
theorem lapFour_eq (es : List (ℕ × ℕ × Bool)) (N : ℕ) :
    ∃ T : Fin N → Fin N → Fin 4, lapFour es N = List.ofFn (fun i => List.ofFn (T i)) ∧
      ∀ i j, (((T i j : Fin 4) : ℕ) : ZMod 4) = ((lapEntry es i j : ℤ) : ZMod 4) := by
  refine ⟨fun i j => Fin.ofNat 4 ((es.filter (lapPlus i j)).length +
    3 * (es.filter (lapMinus i j)).length), map_range_map_range_eq_ofFn _ N, fun i j => ?_⟩
  have h3 : (3 : ZMod 4) = -1 := by decide
  rw [Fin.val_ofNat, ZMod.natCast_mod, lapEntry_eq_sub]
  push_cast
  rw [h3]
  ring

/-- The rooted signed Laplacian as a table of rows of pairs `(a, b)` standing for `a - b` (for
`intDet`): the row and the column of `r` and of every `i` with `lab i ≠ i` are those of the
identity matrix; elsewhere `a` and `b` are the numbers of the edges that add `1` and `-1`. -/
def lapRooted (es : List (ℕ × ℕ × Bool)) (lab : List ℕ) (r N : ℕ) : List (List (ℕ × ℕ)) :=
  (List.range N).map fun i => (List.range N).map fun j =>
    if i = r ∨ j = r ∨ lab.getD i 0 ≠ i then (if i = j then (1, 0) else (0, 0))
    else ((es.filter (lapPlus i j)).length, (es.filter (lapMinus i j)).length)

/-- The value of `lapRooted`. -/
theorem lapRooted_eq (es : List (ℕ × ℕ × Bool)) (lab : List ℕ) (r N : ℕ) :
    ∃ T : Fin N → Fin N → ℕ × ℕ, lapRooted es lab r N = List.ofFn (fun i => List.ofFn (T i)) ∧
      ∀ i j : Fin N, ((T i j).1 : ℤ) - (T i j).2 =
        if (i : ℕ) = r ∨ (j : ℕ) = r ∨ lab.getD i 0 ≠ i then (if i = j then 1 else 0)
        else lapEntry es i j := by
  refine ⟨fun i j => if (i : ℕ) = r ∨ (j : ℕ) = r ∨ lab.getD i 0 ≠ i then
      (if (i : ℕ) = j then (1, 0) else (0, 0))
    else ((es.filter (lapPlus i j)).length, (es.filter (lapMinus i j)).length),
    map_range_map_range_eq_ofFn _ N, fun i j => ?_⟩
  dsimp only
  by_cases h : (i : ℕ) = r ∨ (j : ℕ) = r ∨ lab.getD i 0 ≠ i
  · rw [if_pos h, if_pos h]
    by_cases hij : i = j
    · rw [if_pos hij, if_pos (congrArg Fin.val hij)]
      norm_num
    · rw [if_neg hij, if_neg (fun h' => hij (Fin.ext h'))]
      norm_num
  · rw [if_neg h, if_neg h, lapEntry_eq_sub]

/-! ### The tables are computed in polynomial time -/

/-- The table of the signed Laplacian mod `3` is computed in polynomial time from the list of
the edges and the number of the rows in unary. -/
theorem polyTime_lapThree :
    PolyTime fun p : List (ℕ × ℕ × Bool) × List Unit => lapThree p.1 p.2.length := by
  have hn : PolyTime fun p : List (ℕ × ℕ × Bool) × List Unit => List.replicate p.2.length () :=
    PolyTime.unary_of_length PolyTime.snd' fun _ => rfl
  exact PolyTime.rangeTable hn (PolyTime.finOfNat 3
    ((polyTime_length_filter_lapPlus PolyTime.fst').add
      ((polyTime_const 2).mul (polyTime_length_filter_lapMinus PolyTime.fst'))))

/-- The table of the signed Laplacian mod `4` is computed in polynomial time from the list of
the edges and the number of the rows in unary. -/
theorem polyTime_lapFour :
    PolyTime fun p : List (ℕ × ℕ × Bool) × List Unit => lapFour p.1 p.2.length := by
  have hn : PolyTime fun p : List (ℕ × ℕ × Bool) × List Unit => List.replicate p.2.length () :=
    PolyTime.unary_of_length PolyTime.snd' fun _ => rfl
  exact PolyTime.rangeTable hn (PolyTime.finOfNat 4
    ((polyTime_length_filter_lapPlus PolyTime.fst').add
      ((polyTime_const 3).mul (polyTime_length_filter_lapMinus PolyTime.fst'))))

/-- The table of the rooted signed Laplacian is computed in polynomial time from the list of
the edges, the list of the labels, the root and the number of the rows in unary. -/
theorem polyTime_lapRooted :
    PolyTime fun p : (List (ℕ × ℕ × Bool) × List ℕ × ℕ) × List Unit =>
      lapRooted p.1.1 p.1.2.1 p.1.2.2 p.2.length := by
  have hn : PolyTime fun p : (List (ℕ × ℕ × Bool) × List ℕ × ℕ) × List Unit =>
      List.replicate p.2.length () :=
    PolyTime.unary_of_length PolyTime.snd' fun _ => rfl
  refine PolyTime.rangeTable hn ?_
  have hi : PolyTime fun q : (((List (ℕ × ℕ × Bool) × List ℕ × ℕ) × List Unit) × ℕ) × ℕ =>
      q.1.2 := PolyTime.fst'.snd
  have hj : PolyTime fun q : (((List (ℕ × ℕ × Bool) × List ℕ × ℕ) × List Unit) × ℕ) × ℕ =>
      q.2 := PolyTime.snd'
  have hr : PolyTime fun q : (((List (ℕ × ℕ × Bool) × List ℕ × ℕ) × List Unit) × ℕ) × ℕ =>
      q.1.1.1.2.2 := PolyTime.fst'.fst.fst.snd.snd
  have hlab : PolyTime fun q : (((List (ℕ × ℕ × Bool) × List ℕ × ℕ) × List Unit) × ℕ) × ℕ =>
      q.1.1.1.2.1.getD q.1.2 0 :=
    PolyTime.listGetD_nat PolyTime.fst'.fst.fst.snd.fst hi (polyTime_const 0)
  have hcond : PolyTime fun q : (((List (ℕ × ℕ × Bool) × List ℕ × ℕ) × List Unit) × ℕ) × ℕ =>
      decide (q.1.2 = q.1.1.1.2.2 ∨ q.2 = q.1.1.1.2.2 ∨ q.1.1.1.2.1.getD q.1.2 0 ≠ q.1.2) :=
    (PolyTime.bool₃ (fun a b c => a || (b || !c)) (hi.natEq hr) (hj.natEq hr)
      (hlab.natEq hi)).congr fun q => by simp
  exact PolyTime.ite hcond
    (PolyTime.ite (hi.natEq hj) (polyTime_const _) (polyTime_const _))
    ((polyTime_length_filter_lapPlus (PolyTime.fst'.fst)).prodMk
      (polyTime_length_filter_lapMinus (PolyTime.fst'.fst)))

end JonesCounting
