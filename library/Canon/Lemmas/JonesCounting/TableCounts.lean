import Canon.Lemmas.JonesCounting.TaitPipelinePolyTime
import Canon.Lemmas.Diagram.CircleCount

/-!
# Counts of crossings read from the word of a diagram

The closed forms of the Jones polynomial at the roots of unity of low order carry the number of
positive crossings, the number of negative crossings and the numbers of crossings at which the
checkerboard state has either smoothing.  This file reads these numbers from the word of a
diagram, as the numbers of bits `true` and `false` of the tables of
`Canon/Lemmas/JonesCounting/DartTables.lean` and `Canon/Lemmas/JonesCounting/TaitTables.lean`,
in polynomial time.

* `JonesCounting.trueCount`, `JonesCounting.falseCount`, `JonesCounting.trueCount_eq_card`,
  `JonesCounting.falseCount_eq_card`: the bits of a list that lists a function on `Fin n`.
* `JonesCounting.positiveCount`, `JonesCounting.negativeCount`,
  `JonesCounting.IsRecordOf.positiveCount_eq`, `JonesCounting.IsRecordOf.negativeCount_eq`: the
  crossings of either sign.
* `JonesCounting.stateTrueCount`, `JonesCounting.stateFalseCount`,
  `JonesCounting.IsRecordOf.stateTrueCount_eq`, `JonesCounting.IsRecordOf.stateFalseCount_eq`:
  the crossings of either smoothing of the checkerboard state.
-/

namespace JonesCounting

open Complexity Diagram Diagram.PD

/-! ### Bits of a list -/

/-- The number of bits `true` of a list of bits. -/
def trueCount (l : List Bool) : ℕ := (l.filter fun b => b).length

/-- The number of bits `false` of a list of bits. -/
def falseCount (l : List Bool) : ℕ := (l.filter fun b => !b).length

/-- The members of the list of the values of a function on `Fin n` that pass a test are as many
as the numbers whose values pass it. -/
theorem length_filter_ofFn {n : ℕ} {α : Type*} (f : Fin n → α) (q : α → Bool) :
    ((List.ofFn f).filter q).length = (Finset.univ.filter fun c => q (f c) = true).card := by
  rw [List.ofFn_eq_map, List.filter_map, List.length_map, Finset.card_def, Finset.filter_val,
    Fin.univ_def]
  change _ = Multiset.card (Multiset.filter _ (List.finRange n : Multiset (Fin n)))
  rw [Multiset.filter_coe, Multiset.coe_card]
  congr 2
  funext c
  simp

/-- A list of bits of length `n` whose members are the values of a function on `Fin n` is the
list of the values of the function. -/
theorem eq_ofFn_of_getD {n : ℕ} {l : List Bool} (hl : l.length = n) {f : Fin n → Bool}
    (h : ∀ c : Fin n, l.getD c false = f c) : l = List.ofFn f := by
  apply List.ext_getElem
  · rw [hl, List.length_ofFn]
  · intro i h₁ h₂
    have h₃ := h ⟨i, hl ▸ h₁⟩
    rw [List.getD_eq_getElem _ _ h₁] at h₃
    rw [h₃, List.getElem_ofFn]

/-- **The bits `true` of a table**: a list of length `n` that lists a function on `Fin n` has as
many bits `true` as the function has values `true`. -/
theorem trueCount_eq_card {n : ℕ} {l : List Bool} (hl : l.length = n) {f : Fin n → Bool}
    (h : ∀ c : Fin n, l.getD c false = f c) :
    trueCount l = (Finset.univ.filter fun c => f c = true).card := by
  rw [eq_ofFn_of_getD hl h, trueCount, length_filter_ofFn]

/-- **The bits `false` of a table**: a list of length `n` that lists a function on `Fin n` has
as many bits `false` as the function has values `false`. -/
theorem falseCount_eq_card {n : ℕ} {l : List Bool} (hl : l.length = n) {f : Fin n → Bool}
    (h : ∀ c : Fin n, l.getD c false = f c) :
    falseCount l = (Finset.univ.filter fun c => f c = false).card := by
  rw [eq_ofFn_of_getD hl h, falseCount, length_filter_ofFn]
  congr 1
  ext c
  simp

/-- The number of bits `true` of a list is computed in polynomial time. -/
theorem polyTime_trueCount : PolyTime trueCount :=
  (PolyTime.filter (p := fun (_ : List Bool) (b : Bool) => b) PolyTime.snd' polyTime_id).natLength

/-- The number of bits `false` of a list is computed in polynomial time. -/
theorem polyTime_falseCount : PolyTime falseCount :=
  (PolyTime.filter (p := fun (_ : List Bool) (b : Bool) => !b) (by fun_prop)
    polyTime_id).natLength

/-! ### The crossings of either sign -/

/-- The number of positive crossings read from a word. -/
def positiveCount (p : List ℕ × List Bool) : ℕ := trueCount (signTable p)

/-- The number of negative crossings read from a word. -/
def negativeCount (p : List ℕ × List Bool) : ℕ := falseCount (signTable p)

/-- The number of crossings at which the checkerboard state read from a word has the bit
`true`. -/
def stateTrueCount (p : List ℕ × List Bool) : ℕ :=
  trueCount (checkerStateBits (edgeTable p) (overTable p))

/-- The number of crossings at which the checkerboard state read from a word has the bit
`false`. -/
def stateFalseCount (p : List ℕ × List Bool) : ℕ :=
  falseCount (checkerStateBits (edgeTable p) (overTable p))

/-- The table of the signs has one bit for each crossing. -/
theorem length_signTable (p : List ℕ × List Bool) : (signTable p).length = crossingsOf p := by
  rw [signTable, List.length_map, crossingRange, List.length_range]

/-- The checkerboard state of a code has one bit for each crossing. -/
theorem length_checkerStateBits_edgeTableOf (D : PD) (O : List Bool) :
    (checkerStateBits (edgeTableOf D) O).length = D.numCrossings := by
  rw [checkerStateBits, List.length_map, List.length_range, length_edgeTableOf,
    Nat.mul_div_cancel_left _ (by norm_num : 0 < 4)]

section Record

variable {D : PD} {o : D.Orientation} {p : List ℕ × List Bool}

/-- **The number of positive crossings read from the word of a diagram** is the number of
positive crossings of the diagram. -/
theorem IsRecordOf.positiveCount_eq (h : IsRecordOf D o p) :
    positiveCount p = (Finset.univ.filter fun c => D.sign o c = 1).card := by
  rw [positiveCount, trueCount_eq_card (f := fun c : D.Crossing => decide (D.sign o c = 1))
    ((length_signTable p).trans h.crossingsOf_eq) h.getD_signTable]
  congr 1
  ext c
  simp

/-- **The number of negative crossings read from the word of a diagram** is the number of
negative crossings of the diagram. -/
theorem IsRecordOf.negativeCount_eq (h : IsRecordOf D o p) :
    negativeCount p = (Finset.univ.filter fun c => D.sign o c = -1).card := by
  rw [negativeCount, falseCount_eq_card (f := fun c : D.Crossing => decide (D.sign o c = 1))
    ((length_signTable p).trans h.crossingsOf_eq) h.getD_signTable]
  congr 1
  ext c
  rcases D.sign_eq_one_or o c with hs | hs <;> simp [hs]

/-- **The number of bits `true` of the checkerboard state read from the word of a diagram**:
it is the number of crossings at which a state `t` has the bit `true`, as soon as the
checkerboard state of the tables of the diagram lists `t`. -/
theorem IsRecordOf.stateTrueCount_eq (h : IsRecordOf D o p) {t : D.Crossing → Bool}
    (ht : ∀ c : D.Crossing,
      (checkerStateBits (edgeTableOf D) (overTableOf D)).getD c false = t c) :
    stateTrueCount p = (Finset.univ.filter fun c => t c = true).card := by
  rw [stateTrueCount, h.edgeTable_eq_edgeTableOf, h.overTable_eq_overTableOf]
  exact trueCount_eq_card (length_checkerStateBits_edgeTableOf D _) ht

/-- **The number of bits `false` of the checkerboard state read from the word of a diagram**:
it is the number of crossings at which a state `t` has the bit `false`, as soon as the
checkerboard state of the tables of the diagram lists `t`. -/
theorem IsRecordOf.stateFalseCount_eq (h : IsRecordOf D o p) {t : D.Crossing → Bool}
    (ht : ∀ c : D.Crossing,
      (checkerStateBits (edgeTableOf D) (overTableOf D)).getD c false = t c) :
    stateFalseCount p = (Finset.univ.filter fun c => t c = false).card := by
  rw [stateFalseCount, h.edgeTable_eq_edgeTableOf, h.overTable_eq_overTableOf]
  exact falseCount_eq_card (length_checkerStateBits_edgeTableOf D _) ht

end Record

/-! ### Polynomial time -/

section PolyTime

variable {γ : Type} [PCode γ] {p : γ → List ℕ × List Bool}

/-- The number of positive crossings is read in polynomial time. -/
@[fun_prop]
theorem polyTime_positiveCount (hp : PolyTime p) : PolyTime fun x => positiveCount (p x) :=
  polyTime_trueCount.comp (polyTime_signTable hp)

/-- The number of negative crossings is read in polynomial time. -/
@[fun_prop]
theorem polyTime_negativeCount (hp : PolyTime p) : PolyTime fun x => negativeCount (p x) :=
  polyTime_falseCount.comp (polyTime_signTable hp)

/-- The checkerboard state is read in polynomial time from the numbers and the bits of a
word. -/
theorem polyTime_checkerStateBits_tables (hp : PolyTime p) :
    PolyTime fun x => checkerStateBits (edgeTable (p x)) (overTable (p x)) :=
  PolyTime.comp (f := fun q : List ℕ × List Bool => checkerStateBits q.1 q.2)
    (g := fun x => (edgeTable (p x), overTable (p x))) polyTime_checkerStateBits
    ((polyTime_edgeTable hp).prodMk (polyTime_overTable hp))

/-- The number of bits `true` of the checkerboard state is read in polynomial time. -/
@[fun_prop]
theorem polyTime_stateTrueCount (hp : PolyTime p) : PolyTime fun x => stateTrueCount (p x) :=
  PolyTime.comp (f := trueCount)
    (g := fun x => checkerStateBits (edgeTable (p x)) (overTable (p x))) polyTime_trueCount
    (polyTime_checkerStateBits_tables hp)

/-- The number of bits `false` of the checkerboard state is read in polynomial time. -/
@[fun_prop]
theorem polyTime_stateFalseCount (hp : PolyTime p) : PolyTime fun x => stateFalseCount (p x) :=
  PolyTime.comp (f := falseCount)
    (g := fun x => checkerStateBits (edgeTable (p x)) (overTable (p x))) polyTime_falseCount
    (polyTime_checkerStateBits_tables hp)

end PolyTime

end JonesCounting
