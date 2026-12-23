import Canon.Lemmas.Braid.PlatRecordCode
import Canon.Lemmas.Complexity.PolyTime.NatSub
import Canon.Lemmas.Complexity.PolyTime.RawCircuit

/-!
# The record code of a plat closure is computed in polynomial time

The numbers of the record code of the plat closure of a braid word whose strands come back to
their positions (`JonesApproximation.platRecordNumbers`,
`JonesApproximation.recordCode_platClosure_eq`) are written by a program on lists. This file
shows that the program runs in polynomial time.

* `Braid.PlatRecord.polyTime_walk`: the walk along a strand, run by `Complexity.PolyTime.iterate`.
* `Braid.PlatRecord.polyTime_crossingRecord`: the record of one crossing.
* `JonesApproximation.polyTime_platRecordNumbers_of`: the numbers of the record code are
  computed in polynomial time from half the number of strands, in unary, and the word.
* `JonesApproximation.polyTime_platRecordNumbers`: the same for a word with letters in unary.
-/

namespace Complexity

variable {α : Type} [PCode α]

/-- The disjunction of two truth values computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.bor {c d : α → Bool} (hc : PolyTime c) (hd : PolyTime d) :
    PolyTime fun a => c a || d a :=
  (PolyTime.bif hc (polyTime_const true) hd).congr fun a => by cases c a <;> rfl

end Complexity

namespace Braid.PlatRecord

open Complexity PCode

variable {γ : Type} [PCode γ]

/-! ### The walk -/

/-- One round of the walk is computed in polynomial time. -/
theorem polyTime_walkStep {W : γ → List (ℕ × Bool)} {x : γ → List Unit × ℕ × Bool}
    (hW : PolyTime W) (hx : PolyTime x) : PolyTime fun c => walkStep (W c) (x c) := by
  unfold walkStep isDart step touches mate
  fun_prop

/-- The partner of the partner of a position is the position. -/
theorem mate_mate (p : ℕ) : mate (mate p) = p := by
  rw [mate_eq, mate_eq, PlatModel.platMate_platMate]

/-- Along the walk the line stays at most the larger of its first value and the length of the
word, and the position is the first position or its partner. -/
theorem walk_bound (W : List (ℕ × Bool)) (x : List Unit × ℕ × Bool) (k : ℕ) :
    (walk W k x).1.length ≤ max x.1.length W.length ∧
      ((walk W k x).2.1 = x.2.1 ∨ (walk W k x).2.1 = mate x.2.1) := by
  induction k with
  | zero => exact ⟨le_max_left _ _, Or.inl rfl⟩
  | succ k ih =>
    have hstep : walk W (k + 1) x = walkStep W (walk W k x) :=
      Function.iterate_succ_apply' _ _ _
    rw [hstep]
    generalize walk W k x = y at ih ⊢
    obtain ⟨l, p, s⟩ := y
    obtain ⟨h₁, h₂⟩ := ih
    have hm : mate p = x.2.1 ∨ mate p = mate x.2.1 :=
      h₂.elim (fun h => Or.inr (congrArg mate h))
        fun h => Or.inl ((congrArg mate h).trans (mate_mate _))
    unfold walkStep
    cases isDart W (l, p, s)
    · cases s
      · cases l with
        | nil => exact ⟨h₁, hm⟩
        | cons a l => exact ⟨(Nat.le_succ _).trans h₁, h₂⟩
      · by_cases hl : l.length < W.length
        · have hs : step W (l, p, true) = (() :: l, p, true) := by
            change (bif decide (l.length < W.length) then (() :: l, p, true)
              else (l, mate p, false)) = _
            rw [decide_eq_true hl]
            rfl
          change (step W (l, p, true)).1.length ≤ _ ∧
            ((step W (l, p, true)).2.1 = _ ∨ (step W (l, p, true)).2.1 = _)
          rw [hs]
          exact ⟨(Nat.succ_le_of_lt hl).trans (le_max_right _ _), h₂⟩
        · have hs : step W (l, p, true) = (l, mate p, false) := by
            change (bif decide (l.length < W.length) then (() :: l, p, true)
              else (l, mate p, false)) = _
            rw [decide_eq_false hl]
            rfl
          change (step W (l, p, true)).1.length ≤ _ ∧
            ((step W (l, p, true)).2.1 = _ ∨ (step W (l, p, true)).2.1 = _)
          rw [hs]
          exact ⟨h₁, hm⟩
    · exact ⟨h₁, h₂⟩

/-- The size of a number in unary is the number. -/
theorem size_unary (l : List Unit) : size l = l.length := by
  conv_lhs => rw [eq_replicate_length_unit l]
  exact size_replicate_unit _

/-- The partner of a position has at most one binary digit more. -/
theorem size_mate_le (p : ℕ) : size (mate p) ≤ size p + 1 := by
  rw [size_nat, size_nat, Nat.size_le]
  have h₁ : mate p ≤ p + 1 := by
    unfold mate
    cases p.bits.head?.getD false
    · exact le_rfl
    · exact (Nat.sub_le _ _).trans (Nat.le_succ _)
  have h₂ : p < 2 ^ p.size := Nat.lt_size_self p
  rw [pow_succ]
  omega

/-- The half-edges of a walk are not larger than the first one and the word together. -/
theorem size_walk_le (W : List (ℕ × Bool)) (x : List Unit × ℕ × Bool) (k : ℕ) :
    size (walk W k x) ≤ size W + size x + 1 := by
  obtain ⟨h₁, h₂⟩ := walk_bound W x k
  have hW := length_le_size W
  have hp : size (walk W k x).2.1 ≤ size x.2.1 + 1 := by
    rcases h₂ with h | h
    · rw [h]
      exact Nat.le_succ _
    · rw [h]
      exact size_mate_le _
  have hb : ∀ b : Bool, size b = 1 := fun _ => rfl
  rw [size_prod, size_prod, size_prod x, size_prod x.2, size_unary, size_unary, hb, hb]
  have h₃ := max_le_add_of_nonneg (Nat.zero_le x.1.length) (Nat.zero_le W.length)
  omega

/-- The walk along a strand is computed in polynomial time, the number of rounds being given in
unary. -/
theorem polyTime_walk {W : γ → List (ℕ × Bool)} {k : γ → ℕ} {x : γ → List Unit × ℕ × Bool}
    (hW : PolyTime W) (hk : PolyTime fun c => List.replicate (k c) ()) (hx : PolyTime x) :
    PolyTime fun c => walk (W c) (k c) (x c) := by
  obtain ⟨qW, hqW⟩ := hW.size_le
  obtain ⟨qx, hqx⟩ := hx.size_le
  have hstep : PolyTime fun p : γ × (List Unit × ℕ × Bool) => walkStep (W p.1) p.2 :=
    polyTime_walkStep (by fun_prop) (by fun_prop)
  exact PolyTime.iterate (f := fun c => walkStep (W c)) hstep hx hk (qW + qx + 1) fun c i _ => by
    have h : size (walk (W c) i (x c)) ≤ size (W c) + size (x c) + 1 := size_walk_le _ _ _
    have h₁ := hqW c
    have h₂ := hqx c
    simp only [Polynomial.eval_add, Polynomial.eval_one]
    exact h.trans (by omega)

/-! ### The labels and the records -/

/-- The label of the arc that leaves a crossing at a half-edge is computed in polynomial
time. -/
theorem polyTime_label {W : γ → List (ℕ × Bool)} {x : γ → List Unit × ℕ × Bool}
    (hW : PolyTime W) (hx : PolyTime x) : PolyTime fun c => label (W c) (x c) := by
  have hlev : PolyTime fun c => level (x c) := by
    unfold level
    fun_prop
  have hleft : PolyTime fun c => decide ((level (x c)).length < (W c).length) &&
      decide (((W c).getD (level (x c)).length (0, false)).1 = (x c).2.1) := by
    fun_prop
  have hover := PolyTime.bool₃ overBit (f := fun c => (x c).2.2) (by fun_prop) hleft
    (h := fun c => ((W c).getD (level (x c)).length (0, false)).2) (by fun_prop)
  unfold label
  fun_prop

/-- The direction of a strand at a point of a line is computed in polynomial time. -/
theorem polyTime_down {W : γ → List (ℕ × Bool)} {l : γ → List Unit} {p : γ → ℕ}
    (hW : PolyTime W) (hl : PolyTime l) (hp : PolyTime p) :
    PolyTime fun c => down (W c) (l c) (p c) := by
  obtain ⟨qW, hqW⟩ := hW.size_le
  have hf : PolyTime fun y : γ × ℕ × (ℕ × Bool) => swapPos y.2.1 y.2.2.1 := by
    unfold swapPos
    fun_prop
  have hfold : PolyTime fun c =>
      ((W c).take (l c).length).reverse.foldl (fun q a => swapPos q a.1) (p c) :=
    PolyTime.foldl_of_size_le_add (f := fun (_ : γ) (q : ℕ) (a : ℕ × Bool) => swapPos q a.1)
      (l := fun c => ((W c).take (l c).length).reverse) hf hp (by fun_prop)
      (qW + 1) fun c b a ha => by
        have ha' : a ∈ W c := List.mem_of_mem_take (List.mem_reverse.1 ha)
        have h₁ := (size_le_of_mem ha').trans (hqW c)
        have h₂ : size a = size a.1 + size a.2 := size_prod a
        have h₃ : size (a.1 + 1) ≤ size a.1 + 1 := by
          rw [size_nat, size_nat, Nat.size_le, pow_succ]
          have := Nat.lt_size_self a.1
          omega
        have h₄ : size (swapPos b a.1) ≤ size b + (size a.1 + 1) := by
          unfold swapPos
          cases decide (b = a.1)
          · cases decide (b = a.1 + 1)
            · exact Nat.le_add_right _ _
            · exact (Nat.le_succ _).trans (Nat.le_add_left _ _)
          · exact h₃.trans (Nat.le_add_left _ _)
        simp only [Polynomial.eval_add, Polynomial.eval_one]
        omega
  unfold down
  fun_prop

/-- The label of the arc at an end of a crossing is computed in polynomial time, the number of
rounds of the walk being given in unary. -/
theorem polyTime_arcLabel {W : γ → List (ℕ × Bool)} {k : γ → ℕ}
    {x : γ → List Unit × ℕ × Bool} {d : γ → Bool} (hW : PolyTime W)
    (hk : PolyTime fun c => List.replicate (k c) ()) (hx : PolyTime x) (hd : PolyTime d) :
    PolyTime fun c => arcLabel (W c) (k c) (x c) (d c) := by
  have hc := PolyTime.bool₃ (fun a b _ => a == b) (f := fun c => (x c).2.2) (by fun_prop) hd hd
  have hwalk := polyTime_walk hW hk (x := fun c => ((x c).1, (x c).2.1, !(x c).2.2))
    (by fun_prop)
  exact PolyTime.bif hc (polyTime_label hW hwalk) (polyTime_label hW hx)

/-- The record of the crossing of a letter is computed in polynomial time, the level of the
letter and the number of rounds of the walks being given in unary. -/
theorem polyTime_crossingRecord {W : γ → List (ℕ × Bool)} {k : γ → ℕ} {l : γ → List Unit}
    (hW : PolyTime W) (hk : PolyTime fun c => List.replicate (k c) ()) (hl : PolyTime l) :
    PolyTime fun c => crossingRecord (W c) (k c) (l c) := by
  have hi : PolyTime fun c => ((W c).getD (l c).length (0, false)).1 := by fun_prop
  have hb : PolyTime fun c => ((W c).getD (l c).length (0, false)).2 := by fun_prop
  have hd₀ := polyTime_down hW hl hi
  have hd₁ := polyTime_down hW hl (p := fun c => ((W c).getD (l c).length (0, false)).1 + 1)
    (by fun_prop)
  have hE : PolyTime fun c => endLabels (W c) (k c) (l c) ((W c).getD (l c).length (0, false)).1
      (down (W c) (l c) ((W c).getD (l c).length (0, false)).1)
      (down (W c) (l c) (((W c).getD (l c).length (0, false)).1 + 1)) := by
    unfold endLabels
    exact (polyTime_arcLabel hW hk (by fun_prop) hd₀).cons
      ((polyTime_arcLabel hW hk (by fun_prop) hd₁).cons
        ((polyTime_arcLabel hW hk (by fun_prop) hd₀).cons
          ((polyTime_arcLabel hW hk (by fun_prop) hd₁).cons (polyTime_const []))))
  have hu : PolyTime fun c => List.replicate
      (underEnd ((W c).getD (l c).length (0, false)).2
        (down (W c) (l c) ((W c).getD (l c).length (0, false)).1)
        (down (W c) (l c) (((W c).getD (l c).length (0, false)).1 + 1))) () :=
    (PolyTime.of_finite fun t : Bool × Bool × Bool =>
      List.replicate (underEnd t.1 t.2.1 t.2.2) ()).comp (hb.prodMk (hd₀.prodMk hd₁))
  have hs := PolyTime.bool₃ (fun d₀ d₁ b => (d₀ == !d₁) != b) hd₀ hd₁ hb
  unfold crossingRecord recordOf
  exact ((PolyTime.drop hu hE).append (PolyTime.take hu hE)).append
    ((PolyTime.bif hs (polyTime_const 1) (polyTime_const 0)).cons (polyTime_const []))

end Braid.PlatRecord

namespace JonesApproximation

open Complexity PCode Braid

/-- The numbers of the record code of the plat closure of a word with letters written as
numbers are computed in polynomial time, half the number of strands being given in unary. -/
theorem polyTime_platRecordNumbers_of {γ : Type} [PCode γ] {q : γ → List Unit}
    {W : γ → List (ℕ × Bool)} (hq : PolyTime q) (hW : PolyTime W) :
    PolyTime fun c => platRecordNumbers (q c).length (W c) := by
  -- the number of rounds of the walks, in unary
  have hk : PolyTime fun c => List.replicate (4 * (q c).length * ((W c).length + 1)) () :=
    PolyTime.unaryMul
      (PolyTime.unaryMul (polyTime_const (List.replicate 4 ())) hq.length)
      (PolyTime.length (f := fun c => (0, false) :: W c) (by fun_prop))
  -- the records of the crossings
  have hmin : PolyTime fun y : γ × ℕ => List.replicate (min y.2 (W y.1).length) () :=
    PolyTime.unaryMin (n := fun y : γ × ℕ => y.2) (b := fun y => (W y.1).length) (by fun_prop)
      (PolyTime.length (by fun_prop))
  have hrec : PolyTime fun c => (List.range (W c).length).flatMap fun i =>
      PlatRecord.crossingRecord (W c) (4 * (q c).length * ((W c).length + 1))
        (List.replicate i ()) := by
    have h := PolyTime.flatMap (g := fun c i =>
        PlatRecord.crossingRecord (W c) (4 * (q c).length * ((W c).length + 1))
          (List.replicate (min i (W c).length) ()))
      (PlatRecord.polyTime_crossingRecord (W := fun y : γ × ℕ => W y.1)
        (k := fun y => 4 * (q y.1).length * ((W y.1).length + 1)) (by fun_prop)
        (hk.comp PolyTime.fst') hmin)
      (PolyTime.listRange (PolyTime.length hW))
    refine h.congr fun c => List.flatMap_congr fun i hi => ?_
    rw [min_eq_left (List.mem_range.1 hi).le]
  -- the components without crossings
  have hloops : PolyTime fun c => List.replicate ((List.range (q c).length).filter fun k =>
      (W c).all fun x => x.1 + 1 != 2 * k && x.1 != 2 * k && x.1 != 2 * k + 1).length 0 := by
    have htest : PolyTime fun y : (γ × ℕ) × ℕ × Bool =>
        (!decide (y.2.1 + 1 = 2 * y.1.2) && !decide (y.2.1 = 2 * y.1.2)) &&
          !decide (y.2.1 = 2 * y.1.2 + 1) := by
      fun_prop
    have hall : PolyTime fun y : γ × ℕ => (W y.1).all fun x =>
        x.1 + 1 != 2 * y.2 && x.1 != 2 * y.2 && x.1 != 2 * y.2 + 1 :=
      PolyTime.all (p := fun (y : γ × ℕ) (x : ℕ × Bool) =>
          x.1 + 1 != 2 * y.2 && x.1 != 2 * y.2 && x.1 != 2 * y.2 + 1)
        (htest.congr fun y => by simp only [bne, beq_eq_decide]) (by fun_prop)
    have h := PolyTime.map (g := fun (_ : γ) (_ : ℕ) => 0) (polyTime_const 0)
      (PolyTime.filter (p := fun c k => (W c).all fun x =>
        x.1 + 1 != 2 * k && x.1 != 2 * k && x.1 != 2 * k + 1) hall
        (PolyTime.listRange hq.length))
    exact h.congr fun c => List.map_const'
  unfold platRecordNumbers
  exact (PolyTime.natLength hW).cons (hrec.append hloops)

/-- **The numbers of the record code of a plat closure are computed in polynomial time** from
half the number of strands and the word, in unary. -/
theorem polyTime_platRecordNumbers :
    PolyTime fun p : List Unit × List (List Unit × Bool) =>
      platRecordNumbers p.1.length (p.2.map fun a => (a.1.length, a.2)) :=
  polyTime_platRecordNumbers_of (by fun_prop) (by fun_prop)

end JonesApproximation
