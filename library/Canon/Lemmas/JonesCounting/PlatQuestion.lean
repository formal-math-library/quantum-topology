/-
The question of a plat closure: the record word followed by three rows of bits.
-/
import Canon.Lemmas.JonesCounting.RecordCode
import Canon.Lemmas.JonesCounting.RecordCodeJones

/-!
# The question of a plat closure

The input word of an oriented link diagram in the dichotomy for the Jones polynomial is the word
`Diagram.PD.recordCode` followed by three rows of bits: for each crossing whether its end `0` is
over and whether the strand leaves there, and the directions of the components without
crossings.  For the plat closure of a braid word whose strands come back to their positions,
with the orientation `Braid.platOrientation`, the rows are written by a program on the letters
of the word, in polynomial time.  The record word is the part of the input word up to its last
comma, so the input word determines the Jones polynomial.

## Main definitions

* `JonesApproximation.platBits`: the three rows of bits of a plat closure, from the letters of
  the word written as numbers.

## Main results

* `JonesApproximation.bitRows_platClosure_eq`: they are the rows of the plat closure.
* `JonesApproximation.polyTime_platBits_of`: they are computed in polynomial time from half the
  number of strands, in unary, and the word.
* `JonesCounting.natListCode_eq_of_append_map_bit_eq`: the word of a list of numbers is
  determined by that word followed by bits.
* `JonesCounting.jones_eq_of_markedCode_eq`: two oriented diagrams whose record words followed
  by bits agree have the same Jones polynomial.
-/

namespace JonesApproximation

open Complexity PCode Braid

/-- The three rows of bits that follow the record word of the plat closure of a word on `2 * n`
strands, letters written as numbers, with the orientation in which the strands that start at
the even positions point down: for each letter the negated flag (whether the end `0` of its
crossing is over), for each letter whether the strand at its left position points down on the
line above it (whether the strand leaves the crossing at the end `0`), and `false` for each
pair of positions `2 * k`, `2 * k + 1` that no letter crosses. -/
def platBits (n : ℕ) (W : List (ℕ × Bool)) : List Bool :=
  W.map (fun x => !x.2) ++
    (List.range W.length).map (fun c =>
      PlatRecord.down W (List.replicate c ()) (W.getD c (0, false)).1) ++
    List.replicate ((List.range n).filter fun k =>
      W.all fun x => x.1 + 1 != 2 * k && x.1 != 2 * k && x.1 != 2 * k + 1).length false

/-- **The rows of bits of a plat closure.**  For a braid word on `2 * n` strands whose strands
come back to their positions, the three rows of bits of the plat closure with the orientation
`Braid.platOrientation` are those written by the program `JonesApproximation.platBits` from the
letters of the word. -/
theorem bitRows_platClosure_eq {n : ℕ} (w : List (Fin (2 * n - 1) × Bool))
    (h : platPerm (w.map fun x => x.1.val) = 1) :
    (List.ofFn fun c => (platClosure n w).isOver
        ((c, 0) : Fin (platClosure n w).numCrossings × ZMod 4)) ++
      (List.ofFn fun c => (platOrientation w h).out
        ((c, 0) : Fin (platClosure n w).numCrossings × ZMod 4)) ++
      List.ofFn (platOrientation w h).loopDir = platBits n (natWord w) := by
  have hlen : (natWord w).length = w.length := List.length_map _
  unfold platBits
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
  · -- the flags
    have h1 : ∀ c : Fin w.length, (platClosure n w).isOver (c, 0) = !(w.get c).2 := fun c => by
      change (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == (w.get c).2) = _
      cases (w.get c).2 <;> rfl
    change (List.ofFn fun c : Fin w.length => (platClosure n w).isOver (c, 0)) = _
    rw [natWord, List.map_map]
    refine List.ext_getElem (by simp) fun i hi hi' => ?_
    rw [List.getElem_ofFn, h1, List.getElem_map]
    rfl
  · -- the directions
    change (List.ofFn fun c : Fin w.length => (platOrientation w h).out (c, 0)) = _
    refine List.ext_getElem (by simp [hlen]) fun i hi hi' => ?_
    have hi'' : i < w.length := by simpa using hi
    rw [List.getElem_ofFn, List.getElem_map, List.getElem_range,
      platOrientation_out_zero w h ⟨i, hi''⟩]
    have hget : (natWord w).getD i (0, false) = ((w.get ⟨i, hi''⟩).1.val, (w.get ⟨i, hi''⟩).2) :=
      PlatRecord.getD_map_val w (List.getElem?_eq_getElem hi'')
    rw [hget]
    have hd := PlatRecord.down_map_val w (List.replicate i ()) (w.get ⟨i, hi''⟩).1.val
    rw [List.length_replicate] at hd
    exact hd.symm
  · -- the components without crossings
    change (List.ofFn fun _ : Fin (platClosure n w).loops => false) = _
    rw [List.ofFn_const]
    congr 1
    change ((List.range n).filter fun k =>
      w.all fun x => x.1.val + 1 != 2 * k && x.1.val != 2 * k && x.1.val != 2 * k + 1).length = _
    simp only [natWord, List.all_map, Function.comp_def]

/-- The rows of bits of the plat closure of a word with letters written as numbers are computed
in polynomial time, half the number of strands being given in unary. -/
theorem polyTime_platBits_of {γ : Type} [PCode γ] {q : γ → List Unit}
    {W : γ → List (ℕ × Bool)} (hq : PolyTime q) (hW : PolyTime W) :
    PolyTime fun c => platBits (q c).length (W c) := by
  -- the flags
  have hflags : PolyTime fun c => (W c).map fun x => !x.2 :=
    PolyTime.map (g := fun (_ : γ) (x : ℕ × Bool) => !x.2) (by fun_prop) hW
  -- the directions
  have hmin : PolyTime fun y : γ × ℕ => List.replicate (min y.2 (W y.1).length) () :=
    PolyTime.unaryMin (n := fun y : γ × ℕ => y.2) (b := fun y => (W y.1).length) (by fun_prop)
      (PolyTime.length (by fun_prop))
  have hpos : PolyTime fun y : γ × ℕ =>
      ((W y.1).getD (min y.2 (W y.1).length) (0, false)).1 :=
    PolyTime.fst (PolyTime.listGetD (l := fun y : γ × ℕ => W y.1) (by fun_prop) hmin
      (polyTime_const (0, false)))
  have hdown : PolyTime fun c => (List.range (W c).length).map fun i =>
      PlatRecord.down (W c) (List.replicate i ()) ((W c).getD i (0, false)).1 := by
    have h := PolyTime.map (g := fun c i =>
        PlatRecord.down (W c) (List.replicate (min i (W c).length) ())
          ((W c).getD (min i (W c).length) (0, false)).1)
      (PlatRecord.polyTime_down (W := fun y : γ × ℕ => W y.1) (by fun_prop) hmin hpos)
      (PolyTime.listRange (PolyTime.length hW))
    refine h.congr fun c => List.map_congr_left fun i hi => ?_
    rw [min_eq_left (List.mem_range.1 hi).le]
  -- the components without crossings
  have hloops : PolyTime fun c => List.replicate ((List.range (q c).length).filter fun k =>
      (W c).all fun x => x.1 + 1 != 2 * k && x.1 != 2 * k && x.1 != 2 * k + 1).length false := by
    have htest : PolyTime fun y : (γ × ℕ) × ℕ × Bool =>
        (!decide (y.2.1 + 1 = 2 * y.1.2) && !decide (y.2.1 = 2 * y.1.2)) &&
          !decide (y.2.1 = 2 * y.1.2 + 1) := by
      fun_prop
    have hall : PolyTime fun y : γ × ℕ => (W y.1).all fun x =>
        x.1 + 1 != 2 * y.2 && x.1 != 2 * y.2 && x.1 != 2 * y.2 + 1 :=
      PolyTime.all (p := fun (y : γ × ℕ) (x : ℕ × Bool) =>
          x.1 + 1 != 2 * y.2 && x.1 != 2 * y.2 && x.1 != 2 * y.2 + 1)
        (htest.congr fun y => by simp only [bne, beq_eq_decide]) (by fun_prop)
    have h := PolyTime.map (g := fun (_ : γ) (_ : ℕ) => false) (polyTime_const false)
      (PolyTime.filter (p := fun c k => (W c).all fun x =>
        x.1 + 1 != 2 * k && x.1 != 2 * k && x.1 != 2 * k + 1) hall
        (PolyTime.listRange hq.length))
    exact h.congr fun c => List.map_const'
  unfold platBits
  exact (hflags.append hdown).append hloops

end JonesApproximation

namespace JonesCounting

open Complexity Computability Diagram

/-- The word of a list of natural numbers is empty or ends with a comma. -/
theorem natListCode_eq_nil_or_append_comma (l : List ℕ) :
    natListCode l = [] ∨ ∃ p, natListCode l = p ++ [Γ'.comma] := by
  induction l using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton l a _ =>
    refine Or.inr ⟨natListCode l ++ binaryNat a, ?_⟩
    unfold natListCode
    rw [List.flatMap_append, List.flatMap_singleton, List.append_assoc]

/-- **The word of a list of numbers followed by bits determines the word of the list**: it is
the part up to the last comma. -/
theorem natListCode_eq_of_append_map_bit_eq {l l' : List ℕ} {u u' : List Bool}
    (h : natListCode l ++ u.map Γ'.bit = natListCode l' ++ u'.map Γ'.bit) :
    natListCode l = natListCode l' := by
  have hbit : ∀ v : List Bool, Γ'.comma ∉ v.map Γ'.bit := fun v hv => by
    obtain ⟨b, -, hb⟩ := List.mem_map.1 hv
    exact Γ'.noConfusion hb
  -- a word that is empty or ends with a comma, followed by a word without commas
  have key : ∀ {x x' a : List Γ'}, (x' = [] ∨ ∃ p, x' = p ++ [Γ'.comma]) → Γ'.comma ∉ a →
      x' = x ++ a → a = [] := by
    intro x x' a hx' ha hxa
    rcases List.eq_nil_or_concat a with rfl | ⟨b, c, rfl⟩
    · rfl
    · exfalso
      rcases hx' with hx' | ⟨p, hp⟩
      · rw [hx'] at hxa
        simp at hxa
      · rw [hp, List.concat_eq_append, ← List.append_assoc] at hxa
        have hc : Γ'.comma = c := by
          have h1 := (List.append_inj' hxa rfl).2
          exact List.head_eq_of_cons_eq h1
        exact ha (by rw [hc]; simp)
  rcases List.append_eq_append_iff.1 h with ⟨a, ha, hu⟩ | ⟨a, ha, hu⟩
  · have h0 := key (natListCode_eq_nil_or_append_comma l')
      (fun hc => hbit u (hu ▸ List.mem_append_left _ hc)) ha
    rw [ha, h0, List.append_nil]
  · have h0 := key (natListCode_eq_nil_or_append_comma l)
      (fun hc => hbit u' (hu ▸ List.mem_append_left _ hc)) ha
    rw [ha, h0, List.append_nil]

/-- **The input word determines the Jones polynomial.**  Two oriented diagrams whose record
words followed by rows of bits agree have the same Jones polynomial. -/
theorem jones_eq_of_markedCode_eq {D D' : Diagram.PD} {o : D.Orientation}
    {o' : D'.Orientation} {u u' : List Bool}
    (h : D.recordCode o ++ u.map Computability.Γ'.bit =
      D'.recordCode o' ++ u'.map Computability.Γ'.bit) :
    LinkPoly.jones D o = LinkPoly.jones D' o' :=
  jones_eq_of_recordCode_eq (natListCode_eq_of_append_map_bit_eq h)

end JonesCounting
