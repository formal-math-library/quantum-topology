import Canon.Lemmas.Braid.PlatOrientation
import Canon.Lemmas.Complexity.PolyTime.RawCircuit
import Canon.Lemmas.JonesApproximation.Reduction

/-!
# The orientation of a plat closure, written by a list program

An instance of the approximation problem for the Jones polynomial of an oriented plat closure
carries the directions of the strands at the crossings (`JonesApproximation.instanceCode`). For a
braid word whose strands come back to their positions, the plat closure has the orientation
`Braid.platOrientation`, in which the strands that start at the even positions point down. This
file writes the numbers of that orientation by one pass over the word, which keeps the list of the
directions of the strands on the current line and exchanges two of them at each letter.

* `JonesApproximation.orientNumbersNat`: the pass, on letters written as numbers.
* `JonesApproximation.orientationNumbers_eq`: it gives the numbers of any orientation whose
  strands leave the crossings as in `Braid.platOrientation`, and
  `JonesApproximation.orientationNumbers_platOrientation`: of that orientation itself.
* `JonesApproximation.orientNumbersU`: the pass on numbers in unary, with
  `JonesApproximation.orientNumbersU_unaryWord` and
  `JonesApproximation.polyTime_orientNumbersU`: it is computed in polynomial time.
-/

namespace JonesApproximation

open Complexity

/-! ### The pass over the word -/

/-- The list of directions with the members at the places `i` and `i + 1` exchanged. -/
def orientSwap (st : List Bool) (i : ℕ) : List Bool :=
  st.take i ++ (st.getD (i + 1) false :: st.getD i false :: st.drop (i + 2))

/-- One letter of the pass: the state is the list of the directions of the strands on the current
line, `true` for down, with the numbers written so far. The letter `i` writes whether the strand
at the position `i` points down and whether the strand at the position `i + 1` points up, and
exchanges their directions. -/
def orientStep (st : List Bool × List ℕ) (i : ℕ) : List Bool × List ℕ :=
  (orientSwap st.1 i, st.2 ++ [(st.1.getD i false).toNat, (!st.1.getD (i + 1) false).toNat])

/-- The number of the pairs of positions `2 k`, `2 k + 1`, `k < n`, that no letter of a word with
letters written as numbers crosses. -/
def loopCountNat (n : ℕ) (W : List (ℕ × Bool)) : ℕ :=
  ((List.range n).filter fun k =>
    W.all fun x => x.1 + 1 != 2 * k && x.1 != 2 * k && x.1 != 2 * k + 1).length

/-- The numbers that write the orientation of the plat closure of a word on `2 * n` strands, with
letters written as numbers, in which the strands that start at the even positions point down:
two numbers for each letter, found by one pass over the word, and a zero for each component
without crossings. -/
def orientNumbersNat (n : ℕ) (W : List (ℕ × Bool)) : List ℕ :=
  ((W.map Prod.fst).foldl orientStep ((List.range n).flatMap fun _ => [true, false], [])).2 ++
    List.replicate (loopCountNat n W) 0

/-- Exchanging two neighbours in the list of the values of a function on the numbers below `N`
gives the values of the function composed with the transposition. -/
theorem orientSwap_map_range (f : ℕ → Bool) {N i : ℕ} (hi : i + 1 < N) :
    orientSwap ((List.range N).map f) i =
      (List.range N).map fun p => f (Equiv.swap i (i + 1) p) := by
  unfold orientSwap
  have hlen : ((List.range N).map f).length = N := by simp
  have htake : (((List.range N).map f).take i).length = i := by
    rw [List.length_take, hlen]
    omega
  have hg0 : ((List.range N).map f).getD i false = f i := by
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem_map, List.getElem_range]
  have hg1 : ((List.range N).map f).getD (i + 1) false = f (i + 1) := by
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem_map, List.getElem_range]
  rw [hg0, hg1]
  refine List.ext_getElem? fun j => ?_
  rcases Nat.lt_trichotomy j i with hj | rfl | hj
  · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hj, List.getElem?_map,
      List.getElem?_map, List.getElem?_range (by omega), Option.map_some, Option.map_some,
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  · rw [List.getElem?_append_right (by omega), htake, Nat.sub_self, List.getElem?_cons_zero,
      List.getElem?_map, List.getElem?_range (by omega), Option.map_some, Equiv.swap_apply_left]
  · obtain ⟨m, rfl⟩ : ∃ m, j = i + 1 + m := ⟨j - (i + 1), by omega⟩
    have e : i + 1 + m - i = m + 1 := by omega
    rw [List.getElem?_append_right (by omega), htake, e, List.getElem?_cons_succ]
    cases m with
    | zero =>
      rw [List.getElem?_cons_zero, List.getElem?_map, List.getElem?_range (by omega),
        Option.map_some, Nat.add_zero, Equiv.swap_apply_right]
    | succ m =>
      have e' : i + 2 + m = i + 1 + (m + 1) := by omega
      rw [List.getElem?_cons_succ, List.getElem?_drop, List.getElem?_map, List.getElem?_map, e']
      by_cases hN : i + 1 + (m + 1) < N
      · rw [List.getElem?_range hN, Option.map_some, Option.map_some,
          Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      · rw [List.getElem?_eq_none (by rw [List.length_range]; omega)]
        rfl

/-- The directions on the top line: down at the even positions. -/
theorem flatMap_true_false (n : ℕ) :
    ((List.range n).flatMap fun _ => [true, false]) =
      (List.range (2 * n)).map fun p => decide (p % 2 = 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    rw [List.range_succ, List.flatMap_append, ih, e, List.range_succ, List.range_succ,
      List.map_append, List.map_append, List.append_assoc]
    have h₁ : 2 * n % 2 = 0 := by omega
    have h₂ : (2 * n + 1) % 2 ≠ 0 := by omega
    simp [h₁]

/-- The directions before a line of a word do not depend on the letters below that line. -/
theorem platDown_append_of_le (is js : List ℕ) {l : ℕ} (h : l ≤ is.length) (p : ℕ) :
    Braid.platDown (is ++ js) l p = Braid.platDown is l p := by
  unfold Braid.platDown
  rw [List.take_append_of_le_length h]

/-- **The state of the pass.** After the letters `is`, whose positions lie below `N`, the list
of directions is that of the strands on the line below the word, and the numbers written are, for
each letter, whether the strand at its left position points down and whether the strand at its
right position points up, on the line above the letter. -/
theorem foldl_orientStep (N : ℕ) (is : List ℕ) (his : ∀ i ∈ is, i + 1 < N) :
    is.foldl orientStep ((List.range N).map fun p => decide (p % 2 = 0), []) =
      ((List.range N).map (Braid.platDown is is.length),
        (List.range is.length).flatMap fun c =>
          [(Braid.platDown is c (is.getD c 0)).toNat,
            (!Braid.platDown is c (is.getD c 0 + 1)).toNat]) := by
  induction is using List.reverseRecOn with
  | nil =>
    refine Prod.ext ?_ rfl
    exact List.map_congr_left fun p _ => (Braid.platDown_zero [] p).symm
  | append_singleton is i ih =>
    have hi : i + 1 < N := his i (by simp)
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih fun j hj => his j (List.mem_append_left _ hj)]
    have hget : (is ++ [i])[is.length]? = some i := by simp
    refine Prod.ext ?_ ?_
    · change orientSwap ((List.range N).map (Braid.platDown is is.length)) i = _
      rw [orientSwap_map_range _ hi]
      refine List.map_congr_left fun p _ => ?_
      rw [List.length_append, List.length_singleton, Braid.platDown_succ hget,
        platDown_append_of_le _ _ le_rfl]
    · change ((List.range is.length).flatMap fun c =>
          [(Braid.platDown is c (is.getD c 0)).toNat,
            (!Braid.platDown is c (is.getD c 0 + 1)).toNat]) ++
          [(((List.range N).map (Braid.platDown is is.length)).getD i false).toNat,
            (!((List.range N).map (Braid.platDown is is.length)).getD (i + 1) false).toNat] = _
      rw [List.length_append, List.length_singleton, List.range_succ, List.flatMap_append,
        List.flatMap_singleton]
      congr 1
      · refine List.flatMap_congr fun c hc => ?_
        have hc' : c < is.length := List.mem_range.1 hc
        rw [platDown_append_of_le _ _ hc'.le, platDown_append_of_le _ _ hc'.le,
          List.getD_append _ _ _ _ hc']
      · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
          List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range,
          platDown_append_of_le _ _ le_rfl, platDown_append_of_le _ _ le_rfl,
          List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
        rfl

/-- A list made from the numbers below `N` as members of `Fin N` is the list made from these
numbers. -/
theorem flatMap_finRange {β : Type*} (N : ℕ) (g : ℕ → List β) :
    ((List.finRange N).flatMap fun c => g c.val) = (List.range N).flatMap g := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]

/-- The number of the components without crossings of a plat closure, from the letters of the
word written as numbers. -/
theorem loops_platClosure_eq_loopCountNat (n : ℕ) (w : List (Fin (2 * n - 1) × Bool)) :
    (Braid.platClosure n w).loops = loopCountNat n (natWord w) := by
  change ((List.range n).filter fun k =>
    w.all fun x => x.1.val + 1 != 2 * k && x.1.val != 2 * k && x.1.val != 2 * k + 1).length = _
  unfold loopCountNat natWord
  simp only [List.all_map, Function.comp_def]

/-- **The pass writes the orientation.** For a braid word on `2 * n` strands and an orientation
of its plat closure in which the strand leaves each crossing at the end `0` exactly when the
strand at the left position above the crossing points down, and at the end `1` exactly when the
strand at the right position above it points up, the components without crossings having the
direction `false`, the numbers of the orientation are those written by the pass over the
word. -/
theorem orientationNumbers_eq {n : ℕ} (w : List (Fin (2 * n - 1) × Bool))
    (o : (Braid.platClosure n w).Orientation)
    (h0 : ∀ c : Fin w.length,
      o.out (c, 0) = Braid.platDown (w.map fun x => x.1.val) c.val (w.get c).1.val)
    (h1 : ∀ c : Fin w.length,
      o.out (c, 1) = !Braid.platDown (w.map fun x => x.1.val) c.val ((w.get c).1.val + 1))
    (hl : ∀ i, o.loopDir i = false) :
    instanceCode.orientationNumbers o = orientNumbersNat n (natWord w) := by
  have hmap : (natWord w).map Prod.fst = w.map fun x => x.1.val := by
    simp [natWord, Function.comp_def]
  have his : ∀ i ∈ w.map fun x => x.1.val, i + 1 < 2 * n := by
    intro i hi
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hi
    have := x.1.isLt
    omega
  unfold instanceCode.orientationNumbers orientNumbersNat
  rw [hmap, flatMap_true_false, foldl_orientStep (2 * n) _ his,
    ← loops_platClosure_eq_loopCountNat, List.length_map]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine Eq.trans (List.flatMap_congr fun c _ => ?_)
      (flatMap_finRange w.length fun c =>
        [(Braid.platDown (w.map fun x => x.1.val) c ((w.map fun x => x.1.val).getD c 0)).toNat,
          (!Braid.platDown (w.map fun x => x.1.val) c
            ((w.map fun x => x.1.val).getD c 0 + 1)).toNat])
    have hget : (w.map fun x => x.1.val).getD c.val 0 = (w.get c).1.val := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact c.isLt), List.getElem_map]
      rfl
    rw [hget]
    exact congrArg₂ (fun a b : Bool => [a.toNat, b.toNat]) (h0 c) (h1 c)
  · refine List.eq_replicate_iff.2 ⟨by simp, fun b hb => ?_⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
    rw [hl]
    rfl

/-- The numbers of the orientation `Braid.platOrientation` of the plat closure of a word whose
strands come back to their positions are those written by the pass over the word. -/
theorem orientationNumbers_platOrientation {n : ℕ} (w : List (Fin (2 * n - 1) × Bool))
    (h : Braid.platPerm (w.map fun x => x.1.val) = 1) :
    instanceCode.orientationNumbers (Braid.platOrientation w h) =
      orientNumbersNat n (natWord w) :=
  orientationNumbers_eq w _ (Braid.platOrientation_out_zero w h)
    (Braid.platOrientation_out_one w h) (Braid.platOrientation_loopDir w h)

/-! ### The pass on numbers in unary -/

/-- One letter of the pass, the position of the letter and the numbers written being in unary. -/
def orientStepU (st : List Bool × List (List Unit)) (i : List Unit) :
    List Bool × List (List Unit) :=
  (orientSwap st.1 i.length,
    st.2 ++ [bif st.1.getD i.length false then [()] else [],
      bif st.1.getD (i.length + 1) false then [] else [()]])

/-- The number, in unary, of the pairs of positions `2 k`, `2 k + 1` that no letter of a word on
numbers in unary crosses, `k` being less than the length of `q`. -/
def loopCountU (q : List Unit) (W : List (List Unit × Bool)) : List Unit :=
  ((List.range q.length).filter fun k =>
    W.all fun x => x.1.length + 1 != 2 * k && x.1.length != 2 * k && x.1.length != 2 * k + 1).map
      fun _ => ()

/-- The numbers that write the orientation of the plat closure of a word, every number in unary:
`q` is half the number of strands. -/
def orientNumbersU (q : List Unit) (W : List (List Unit × Bool)) : List (List Unit) :=
  ((W.map Prod.fst).foldl orientStepU (q.flatMap fun _ => [true, false], [])).2 ++
    (loopCountU q W).map fun _ => []

/-- One letter of the pass on numbers in unary is one letter of the pass, in unary. -/
theorem orientStepU_replicate (st : List Bool × List ℕ) (i : ℕ) :
    orientStepU (st.1, st.2.map fun k => List.replicate k ()) (List.replicate i ()) =
      ((orientStep st i).1, (orientStep st i).2.map fun k => List.replicate k ()) := by
  have h₁ : ∀ b : Bool, (bif b then [()] else []) = List.replicate b.toNat () := by decide
  have h₂ : ∀ b : Bool, (bif b then [] else [()]) = List.replicate (!b).toNat () := by decide
  simp only [orientStepU, orientStep, List.length_replicate, List.map_append, List.map_cons,
    List.map_nil, h₁, h₂]

/-- The pass on numbers in unary is the pass, in unary. -/
theorem foldl_orientStepU (is : List ℕ) (st : List Bool × List ℕ) :
    (is.map fun i => List.replicate i ()).foldl orientStepU
        (st.1, st.2.map fun k => List.replicate k ()) =
      ((is.foldl orientStep st).1,
        (is.foldl orientStep st).2.map fun k => List.replicate k ()) := by
  induction is generalizing st with
  | nil => rfl
  | cons i is ih => rw [List.map_cons, List.foldl_cons, List.foldl_cons, orientStepU_replicate, ih]

/-- The number of the pairs of positions without a letter, on numbers in unary, is that number
in unary. -/
theorem loopCountU_unaryWord (n : ℕ) (W : List (ℕ × Bool)) :
    loopCountU (List.replicate n ()) (unaryWord W) = List.replicate (loopCountNat n W) () := by
  simp only [loopCountU, loopCountNat, unaryWord, List.length_replicate, List.all_map,
    Function.comp_def, List.map_const']

/-- The numbers that write the orientation, on numbers in unary, are these numbers in unary. -/
theorem orientNumbersU_unaryWord (n : ℕ) (W : List (ℕ × Bool)) :
    orientNumbersU (List.replicate n ()) (unaryWord W) =
      (orientNumbersNat n W).map fun k => List.replicate k () := by
  have hinit : ((List.replicate n ()).flatMap fun _ => [true, false]) =
      (List.range n).flatMap fun _ => [true, false] := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ', List.flatMap_append, ih, List.range_succ,
        List.flatMap_append, List.flatMap_singleton, List.flatMap_singleton]
  have hfst : (unaryWord W).map Prod.fst = (W.map Prod.fst).map fun i => List.replicate i () := by
    simp [unaryWord, Function.comp_def]
  have hfold := foldl_orientStepU (W.map Prod.fst)
    ((List.range n).flatMap fun _ => [true, false], [])
  rw [List.map_nil] at hfold
  unfold orientNumbersU orientNumbersNat
  rw [hinit, hfst, hfold, loopCountU_unaryWord, List.map_append, List.map_replicate,
    List.map_replicate]
  rfl

/-! ### The pass is computed in polynomial time -/

section PolyTime

variable {γ : Type} [PCode γ]

/-- Exchanging two neighbours makes a list longer by at most two members. -/
theorem length_orientSwap_le (st : List Bool) (i : ℕ) :
    (orientSwap st i).length ≤ st.length + 2 := by
  simp only [orientSwap, List.length_append, List.length_take, List.length_cons,
    List.length_drop]
  omega

/-- One letter of the pass makes the state larger by at most eight. -/
theorem size_orientStepU_le (st : List Bool × List (List Unit)) (i : List Unit) :
    PCode.size (orientStepU st i) ≤ PCode.size st + 8 := by
  have h₁ := length_orientSwap_le st.1 i.length
  have h₂ : ∀ b : Bool, PCode.size (bif b then [()] else ([] : List Unit)) ≤ 1 := by decide
  have h₃ : ∀ b : Bool, PCode.size (bif b then [] else [()] : List Unit) ≤ 1 := by decide
  have h₄ := h₂ (st.1.getD i.length false)
  have h₅ := h₃ (st.1.getD (i.length + 1) false)
  rw [orientStepU, size_prod, size_prod]
  dsimp only
  rw [size_list_bool, size_list_bool, size_append, size_cons, size_cons, size_nil]
  omega

/-- The numbers that write the orientation of the plat closure of a word, in unary, are computed
in polynomial time. -/
@[fun_prop]
theorem polyTime_orientNumbersU {q : γ → List Unit} {W : γ → List (List Unit × Bool)}
    (hq : PolyTime q) (hW : PolyTime W) : PolyTime fun y => orientNumbersU (q y) (W y) := by
  have hstep : PolyTime fun p : γ × (List Bool × List (List Unit)) × List Unit =>
      orientStepU p.2.1 p.2.2 := by
    have hst : PolyTime fun p : γ × (List Bool × List (List Unit)) × List Unit => p.2.1.1 := by
      fun_prop
    have h₀ : PolyTime fun p : γ × (List Bool × List (List Unit)) × List Unit =>
        List.replicate p.2.2.length () :=
      PolyTime.length (by fun_prop)
    have h₁ : PolyTime fun p : γ × (List Bool × List (List Unit)) × List Unit =>
        List.replicate (p.2.2.length + 1) () :=
      PolyTime.length (f := fun p : γ × (List Bool × List (List Unit)) × List Unit =>
        () :: p.2.2) (by fun_prop)
    have h₂ : PolyTime fun p : γ × (List Bool × List (List Unit)) × List Unit =>
        List.replicate (p.2.2.length + 2) () :=
      PolyTime.length (f := fun p : γ × (List Bool × List (List Unit)) × List Unit =>
        () :: () :: p.2.2) (by fun_prop)
    have hg₀ := PolyTime.listGetD hst h₀ (polyTime_const false)
    have hg₁ := PolyTime.listGetD hst h₁ (polyTime_const false)
    have hswap := (PolyTime.take h₀ hst).append (hg₁.cons (hg₀.cons (PolyTime.drop h₂ hst)))
    have hb₀ := PolyTime.bif hg₀ (polyTime_const [()]) (polyTime_const ([] : List Unit))
    have hb₁ := PolyTime.bif hg₁ (polyTime_const ([] : List Unit)) (polyTime_const [()])
    have hout : PolyTime fun p : γ × (List Bool × List (List Unit)) × List Unit => p.2.1.2 := by
      fun_prop
    exact hswap.prodMk (hout.append (hb₀.cons (hb₁.cons (polyTime_const []))))
  have hfold : PolyTime fun y => ((W y).map Prod.fst).foldl orientStepU
      ((q y).flatMap fun _ => [true, false], []) :=
    PolyTime.foldl_of_size_le_add (f := fun (_ : γ) st i => orientStepU st i) hstep
      (by fun_prop) (by fun_prop) (Polynomial.C 8) fun c b a _ => by
        rw [Polynomial.eval_C]
        exact size_orientStepU_le b a
  have hloop : PolyTime fun y => loopCountU (q y) (W y) := by
    have htest : PolyTime fun p : (γ × ℕ) × List Unit × Bool =>
        (!decide (p.2.1.length + 1 = 2 * p.1.2) && !decide (p.2.1.length = 2 * p.1.2)) &&
          !decide (p.2.1.length = 2 * p.1.2 + 1) := by
      fun_prop
    have hall : PolyTime fun p : γ × ℕ => (W p.1).all fun x =>
        x.1.length + 1 != 2 * p.2 && x.1.length != 2 * p.2 && x.1.length != 2 * p.2 + 1 :=
      PolyTime.all (p := fun (p : γ × ℕ) (x : List Unit × Bool) =>
          x.1.length + 1 != 2 * p.2 && x.1.length != 2 * p.2 && x.1.length != 2 * p.2 + 1)
        (htest.congr fun p => by simp only [bne, beq_eq_decide]) (by fun_prop)
    have hrange : PolyTime fun y => List.range (q y).length := PolyTime.listRange hq.length
    unfold loopCountU
    exact PolyTime.map (g := fun (_ : γ) (_ : ℕ) => ()) (polyTime_const ())
      (PolyTime.filter (p := fun y k => (W y).all fun x =>
        x.1.length + 1 != 2 * k && x.1.length != 2 * k && x.1.length != 2 * k + 1) hall hrange)
  unfold orientNumbersU
  fun_prop

/-- The numbers that write the orientation of the plat closure of a word are computed in unary in
polynomial time from half the number of strands and the word, in unary. -/
theorem polyTime_orientNumbersNat :
    PolyTime fun p : List Unit × List (List Unit × Bool) =>
      (orientNumbersNat p.1.length (p.2.map fun a => (a.1.length, a.2))).map
        fun k => List.replicate k () := by
  have h : PolyTime fun p : List Unit × List (List Unit × Bool) => orientNumbersU p.1 p.2 := by
    fun_prop
  refine h.congr fun p => ?_
  have h₁ : p.1 = List.replicate p.1.length () := eq_replicate_length_unit p.1
  have h₂ : p.2 = unaryWord (p.2.map fun a => (a.1.length, a.2)) := by
    simp only [unaryWord, List.map_map, Function.comp_def, ← eq_replicate_length_unit]
    exact (List.map_id' _).symm
  conv_lhs => rw [h₁, h₂]
  exact orientNumbersU_unaryWord _ _

end PolyTime

end JonesApproximation
