/-
The Jones state sum of a link diagram from tables, evaluated on natural numbers.
-/
import Canon.Lemmas.LinkPoly.JonesTable

/-!
# The Jones state sum from tables, on natural numbers

`Canon/Lemmas/LinkPoly/JonesTable.lean` reads the Jones state sum of a code off a table of its
arcs.  This file evaluates the same sum on natural numbers only: a dart is its number `4 c + i`,
a state is the number whose binary digits are its values, and the table of the arcs and the
crossing signs are the digits of two numbers.  The kernel then needs a few arithmetic operations
for each step along a state circle, and diagrams with eight crossings take seconds.

## Main definitions and results

* `Diagram.tab`, `Diagram.look`, `Diagram.look_tab`: a finite sequence of digits as one number.
* `Diagram.leastCount`, `Diagram.PD.cyclesOf_eq_leastCount`: the cycles of a map of the darts,
  counted on their numbers.
* `Diagram.PD.profileNat`, `Diagram.PD.profileOf_edgeOfTable`: the pairs (number of
  `B`-smoothings, number of circles) of all states, computed on numbers.
* `LinkPoly.jonesAt_eq_of_natTables`, `LinkPoly.pow_mul_jones_of_natTables`: the statements of
  `LinkPoly.jonesAt_eq_of_tables` and `LinkPoly.pow_mul_jones_of_tables` with hypotheses that
  are decided on numbers.
-/

namespace Diagram

/-! ### A finite sequence of digits as one number -/

/-- The number with the digits `f j, f (j + 1), …, f (j + k - 1)` in base `b`, the first digit
being the lowest. -/
def tabAux (f : ℕ → ℕ) (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, j => f j + b * tabAux f b k (j + 1)

/-- The number with the digits `f 0, …, f (N - 1)` in base `b`, the first digit being the
lowest. -/
def tab (f : ℕ → ℕ) (b N : ℕ) : ℕ := tabAux f b N 0

/-- The digit `j` of the number `T` in base `b`, written with the functions that the kernel
evaluates on binary numbers. -/
def look (T b j : ℕ) : ℕ := Nat.mod (Nat.div T (Nat.pow b j)) b

/-- The digit `j` of the number `T` in base `b` is `T / b ^ j % b`. -/
theorem look_eq (T b j : ℕ) : look T b j = T / b ^ j % b := rfl

/-- The digit `i < k` of `tabAux f b k j` is `f (j + i)`, when these values of `f` are digits. -/
theorem look_tabAux (f : ℕ → ℕ) (b : ℕ) (k j i : ℕ) (hf : ∀ i < k, f (j + i) < b) (hi : i < k) :
    look (tabAux f b k j) b i = f (j + i) := by
  induction k generalizing j i with
  | zero => omega
  | succ k ih =>
    have h0 : f j < b := by simpa using hf 0 (Nat.succ_pos k)
    have hb : 0 < b := by omega
    rcases i with _ | i
    · simp only [look_eq, tabAux, pow_zero, Nat.div_one, Nat.add_zero]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    · have hstep : (f j + b * tabAux f b k (j + 1)) / b ^ (i + 1) =
          tabAux f b k (j + 1) / b ^ i := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb,
          Nat.div_eq_of_lt h0, Nat.zero_add]
      have := ih (j + 1) i (fun i' hi' => by
        have := hf (i' + 1) (by omega)
        rwa [show j + 1 + i' = j + (i' + 1) by omega]) (by omega)
      simp only [look_eq, tabAux] at this ⊢
      rw [hstep, this, show j + 1 + i = j + (i + 1) by omega]

/-- The digits of `tab f b N` are the values of `f`, when these are digits. -/
theorem look_tab (f : ℕ → ℕ) (b N : ℕ) (hf : ∀ i < N, f i < b) {i : ℕ} (hi : i < N) :
    look (tab f b N) b i = f i := by
  have := look_tabAux f b N 0 i (fun i' hi' => by simpa using hf i' hi') hi
  rwa [Nat.zero_add] at this

/-- The binary digit `c` of a number, as a number. -/
theorem shiftRight_mod_two (x c : ℕ) : x >>> c % 2 = if x.testBit c = true then 1 else 0 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]
  split_ifs <;> omega

/-! ### Counting cycles on numbers -/

/-- Whether `a ≤ τ^[i] b` for all `i < k`, found by a walk from `b` along `τ` that stops at a
point below `a` and on its return to `a`. -/
def walkLeast (τ : ℕ → ℕ) (a : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, b => Nat.ble a b && (Nat.beq (τ b) a || walkLeast τ a k (τ b))

/-- The walk of `k` steps from `b` says `true` when `a ≤ τ^[i] b` for all `i < k`. -/
theorem walkLeast_of_forall (τ : ℕ → ℕ) (a k b : ℕ) (h : ∀ i < k, a ≤ τ^[i] b) :
    walkLeast τ a k b = true := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [walkLeast, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]
    exact ⟨h 0 (Nat.succ_pos k), Or.inr (ih (τ b) fun i hi => h (i + 1) (by omega))⟩

/-- If `a` is at most each of the first `j` points of its orbit and the walk of `k` steps from
`τ^[j] a` says `true`, then `a` is at most each of the first `j + k` points of its orbit. -/
theorem forall_le_of_walkLeast (τ : ℕ → ℕ) (a k j : ℕ) (hj : ∀ i < j, a ≤ τ^[i] a)
    (h : walkLeast τ a k (τ^[j] a) = true) : ∀ i < j + k, a ≤ τ^[i] a := by
  induction k generalizing j with
  | zero => simpa using hj
  | succ k ih =>
    rw [walkLeast, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq,
      ← Function.iterate_succ_apply' τ j a] at h
    obtain ⟨h0, h1⟩ := h
    have hj' : ∀ i < j + 1, a ≤ τ^[i] a := fun i hi => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact hj i hi
      · exact h0
    rcases h1 with h1 | h1
    · have hp : Function.IsPeriodicPt τ (j + 1) a := h1
      intro i _
      rw [← hp.iterate_mod_apply i]
      exact hj' _ (Nat.mod_lt _ (Nat.succ_pos j))
    · intro i hi
      exact ih (j + 1) hj' h1 i (by omega)

/-- The walk from `a` finds whether `a` is the least of the first `k` points of its orbit. -/
theorem walkLeast_eq_orbitLeast (τ : ℕ → ℕ) (a k : ℕ) :
    walkLeast τ a k a = orbitLeast τ id a k a := by
  rw [Bool.eq_iff_iff, orbitLeast_eq_true_iff]
  exact ⟨fun h => by simpa using forall_le_of_walkLeast τ a k 0 (by simp) h,
    walkLeast_of_forall τ a k a⟩

/-- The number of `a < m` with `a ≤ τ^[i] a` for all `i < N`: the points below `m` that are the
least of their cycle, for a permutation `τ` of the numbers below `N`. -/
def leastCount (τ : ℕ → ℕ) (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | a + 1 => Nat.add (leastCount τ N a) (cond (walkLeast τ a N a) 1 0)

/-- `leastCount τ N m` is the number of the `a < m` that `orbitLeast` finds to be the least of the
first `N` points of their orbit. -/
theorem leastCount_eq_card (τ : ℕ → ℕ) (N m : ℕ) :
    leastCount τ N m =
      ((Finset.range m).filter fun a => orbitLeast τ id a N a = true).card := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [leastCount, ih, Finset.range_add_one, Finset.filter_insert, walkLeast_eq_orbitLeast]
    cases h : orbitLeast τ id m N m
    · rfl
    · rw [if_pos rfl, Finset.card_insert_of_notMem (by simp)]
      rfl

/-- `orbitLeast` for a map `σ` and a numbering `r` is `orbitLeast` on the numbers, for a map `τ`
of the numbers that `r` intertwines with `σ`. -/
theorem orbitLeast_eq_of_intertwines {α : Type*} (σ : α → α) (r : α → ℕ) (τ : ℕ → ℕ)
    (h : ∀ d, r (σ d) = τ (r d)) (a : α) (k : ℕ) (b : α) :
    orbitLeast σ r a k b = orbitLeast τ id (r a) k (r b) := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => rw [orbitLeast, orbitLeast, ih, h]; rfl

namespace PD

/-- The number of a dart of a code is below four times the number of its crossings. -/
theorem dartNumber_lt (D : PD) (d : D.Dart) : dartNumber d < 4 * D.numCrossings := by
  have h1 : ZMod.val d.2 < 4 := ZMod.val_lt d.2
  have h2 := d.1.isLt
  simp only [dartNumber]
  omega

/-- Every number below four times the number of crossings of a code is the number of a dart. -/
theorem exists_dartNumber_eq (D : PD) {j : ℕ} (hj : j < 4 * D.numCrossings) :
    ∃ d : D.Dart, dartNumber d = j := by
  refine ⟨(⟨j / 4, by omega⟩, ((j % 4 : ℕ) : ZMod 4)), ?_⟩
  simp only [dartNumber, ZMod.val_natCast]
  omega

/-- The number of cycles of a map `σ` of the darts, counted on the numbers of the darts for a
map `τ` of the numbers that the numbering intertwines with `σ`. -/
theorem cyclesOf_eq_leastCount (D : PD) (σ : D.Dart → D.Dart) (τ : ℕ → ℕ)
    (h : ∀ d, dartNumber (σ d) = τ (dartNumber d)) :
    D.cyclesOf σ = leastCount τ (4 * D.numCrossings) (4 * D.numCrossings) := by
  rw [leastCount_eq_card, cyclesOf]
  refine Finset.card_bij (fun d _ => dartNumber d) ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_filter] at hd ⊢
    refine ⟨Finset.mem_range.2 (D.dartNumber_lt d), ?_⟩
    rw [← orbitLeast_eq_of_intertwines σ dartNumber τ h]
    exact hd.2
  · intro d _ d' _ hdd
    exact dartNumber_injective hdd
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨d, rfl⟩ := D.exists_dartNumber_eq hj.1
    refine ⟨d, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [orbitLeast_eq_of_intertwines σ dartNumber τ h]
    exact hj.2

/-! ### The arcs and the smoothings on numbers -/

/-- The number of the dart that the table `t` gives for the dart with the number `j`, for a code
with `n` crossings: `PD.edgeOfTable` on the numbers of the darts. -/
def edgeNat (n : ℕ) (t : List (ℕ × ℕ)) (j : ℕ) : ℕ :=
  match t[j]? with
  | some (c, i) => if c < n then 4 * c + i % 4 else j
  | none => j

/-- The number of the dart that the table `t` gives for a dart `d` is `edgeNat` at the number of
`d`. -/
theorem dartNumber_edgeOfTable (D : PD) (t : List (ℕ × ℕ)) (d : D.Dart) :
    dartNumber (D.edgeOfTable t d) = edgeNat D.numCrossings t (dartNumber d) := by
  unfold edgeOfTable edgeNat
  rcases h : t[dartNumber d]? with _ | ⟨c, i⟩
  · rfl
  · by_cases hc : c < D.numCrossings
    · simp only [hc, dif_pos, if_true, dartNumber, ZMod.val_natCast]
    · simp only [hc, dif_neg, if_false, not_false_eq_true]

/-- `edgeNat` sends the numbers below `4 * n` to numbers below `4 * n`. -/
theorem edgeNat_lt {n : ℕ} (t : List (ℕ × ℕ)) {j : ℕ} (hj : j < 4 * n) :
    edgeNat n t j < 4 * n := by
  unfold edgeNat
  rcases t[j]? with _ | ⟨c, i⟩
  · exact hj
  · by_cases hc : c < n
    · simp only [hc, if_true]
      omega
    · simpa only [hc, if_false] using hj

/-- The table of the arcs given by the list `t`, as a number: its digit `j` in base
`4 * D.numCrossings` is the number of the dart that the list gives for the dart with the number
`j`. -/
def arcNat (D : PD) (t : List (ℕ × ℕ)) : ℕ :=
  tab (edgeNat D.numCrossings t) (4 * D.numCrossings) (4 * D.numCrossings)

/-- The digit of `D.arcNat t` at the number of a dart `d` is the number of the dart that the table
`t` gives for `d`. -/
theorem look_arcNat (D : PD) (t : List (ℕ × ℕ)) (d : D.Dart) :
    look (D.arcNat t) (4 * D.numCrossings) (dartNumber d) =
      dartNumber (D.edgeOfTable t d) := by
  rw [dartNumber_edgeOfTable, arcNat,
    look_tab _ _ _ (fun i hi => edgeNat_lt t hi) (D.dartNumber_lt d)]

/-- The number whose binary digit `c` is `1` exactly when the strand through the darts `0` and
`2` of the crossing `c` is the overcrossing. -/
def overNat (D : PD) : ℕ :=
  tab (fun c => if h : c < D.numCrossings then (if D.oddOver ⟨c, h⟩ = true then 0 else 1) else 0)
    2 D.numCrossings

/-- The binary digit `c` of `D.overNat` is the negation of `D.oddOver c`. -/
theorem testBit_overNat (D : PD) (c : D.Crossing) : D.overNat.testBit c = !D.oddOver c := by
  have h := look_tab
    (fun c => if h : c < D.numCrossings then (if D.oddOver ⟨c, h⟩ = true then 0 else 1) else 0)
    2 D.numCrossings (fun i _ => by split_ifs <;> omega) c.isLt
  rw [Nat.testBit_eq_decide_div_mod_eq, ← look_eq, overNat, h]
  simp only [c.isLt, dif_pos, Fin.eta]
  cases D.oddOver c <;> rfl

/-- The state whose value at the crossing `c` is the binary digit `c` of the number `k`. -/
def stateOfNat (D : PD) (k : ℕ) : D.State := fun c => k.testBit c

/-- The smoothing of the state with the number `k` on the numbers of the darts, for the number
`W` of the overcrossing strands: the number `4 c + i` of a dart goes to `4 c + (i ^^^ 3)` when
the binary digits `c` of `W` and of `k` differ, and to `4 c + (i ^^^ 1)` when they agree.  It is
written with the functions that the kernel evaluates on binary numbers. -/
def smoothNat (W k j : ℕ) : ℕ :=
  Nat.xor j (Nat.add 1 (Nat.mul 2 (Nat.mod (Nat.shiftRight (Nat.xor W k) (Nat.div j 4)) 2)))

/-- `smoothNat` written with the usual notation for the operations on natural numbers. -/
theorem smoothNat_eq (W k j : ℕ) :
    smoothNat W k j = j ^^^ (1 + 2 * ((W ^^^ k) >>> (j / 4) % 2)) := rfl

/-- For `v, m < 4` the exclusive disjunction of `4 * c + v` and `m` is `4 * c + (v ^^^ m)`. -/
theorem four_mul_add_xor (c : ℕ) {v m : ℕ} (hv : v < 4) (hm : m < 4) :
    (4 * c + v) ^^^ m = 4 * c + (v ^^^ m) := by
  have h1 : ((4 * c + v) ^^^ m) / 2 ^ 2 = c := by
    rw [Nat.xor_div_two_pow, show (4 * c + v) / 2 ^ 2 = c by omega, show m / 2 ^ 2 = 0 by omega,
      Nat.xor_zero]
  have h2 : ((4 * c + v) ^^^ m) % 2 ^ 2 = v ^^^ m := by
    rw [Nat.xor_mod_two_pow, show (4 * c + v) % 2 ^ 2 = v by omega, show m % 2 ^ 2 = m by omega]
  have h3 := Nat.div_add_mod ((4 * c + v) ^^^ m) (2 ^ 2)
  rw [h1, h2] at h3
  exact h3.symm

/-- The number of the dart that the smoothing of the state with the number `k` gives for a dart `d`
is `smoothNat` at the number of `d`. -/
theorem dartNumber_smooth (D : PD) (k : ℕ) (d : D.Dart) :
    dartNumber (D.smooth (D.stateOfNat k) d) = smoothNat D.overNat k (dartNumber d) := by
  obtain ⟨c, i⟩ := d
  have hi : ZMod.val i < 4 := ZMod.val_lt i
  have key : ∀ (i : ZMod 4) (w b : Bool),
      ZMod.val (if (decide (i = 1 ∨ i = 3) == w) = b then i + 1 else i - 1) =
        ZMod.val i ^^^ (1 + 2 * if (!w ^^ b) = true then 1 else 0) := by decide
  have h1 : (4 * c.val + ZMod.val i) / 4 = c.val := by omega
  have h2 : (D.overNat ^^^ k) >>> c.val % 2 =
      if (!D.oddOver c ^^ D.stateOfNat k c) = true then 1 else 0 := by
    rw [shiftRight_mod_two, Nat.testBit_xor, testBit_overNat]
    rfl
  have h3 : D.smooth (D.stateOfNat k) (c, i) =
      (c, if (decide (i = 1 ∨ i = 3) == D.oddOver c) = D.stateOfNat k c then i + 1 else i - 1) := by
    simp only [smooth, D.isOver_eq]
    split_ifs <;> rfl
  rw [h3, smoothNat_eq]
  simp only [dartNumber]
  rw [h1, h2, key, four_mul_add_xor _ hi (by split_ifs <;> omega)]

/-- The number of binary digits `1` among the lowest `n` digits of `k`. -/
def bitCount (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | c + 1 => Nat.add (bitCount k c) (Nat.mod (Nat.shiftRight k c) 2)

/-- `bitCount k n` is the number of the places `c < n` at which the binary digit of `k` is `1`. -/
theorem bitCount_eq_sum (k n : ℕ) :
    bitCount k n = ∑ c ∈ Finset.range n, if k.testBit c = true then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, ← shiftRight_mod_two]
    rfl

/-- The number of `B`-smoothings of the state with the number `k`. -/
theorem card_stateOfNat (D : PD) (k : ℕ) :
    (Finset.univ.filter fun c => D.stateOfNat k c = true).card = bitCount k D.numCrossings := by
  rw [bitCount_eq_sum, Finset.card_filter,
    ← Fin.sum_univ_eq_sum_range (fun c => if k.testBit c = true then 1 else 0)]
  rfl

/-- The number of circles of the state with the number `k`, computed on numbers: `T` is the
table of the arcs as a number with `N` digits in base `N`, for the `N` darts, `W` is the number
of the overcrossing strands and `l` the number of components without crossings. -/
def circlesNat (T W N l k : ℕ) : ℕ :=
  Nat.add (Nat.div (leastCount (fun j => smoothNat W k (look T N j)) N N) 2) l

/-- The number of circles of the state with the number `k`, for the arcs of the table `t`, is
`circlesNat` on the table of the arcs and the overcrossing strands as numbers. -/
theorem circlesOf_stateOfNat (D : PD) (t : List (ℕ × ℕ)) (k : ℕ) :
    D.circlesOf (D.edgeOfTable t) (D.stateOfNat k) =
      circlesNat (D.arcNat t) D.overNat (4 * D.numCrossings) D.loops k := by
  unfold circlesOf circlesNat
  rw [D.cyclesOf_eq_leastCount _ (fun j => smoothNat D.overNat k
    (look (D.arcNat t) (4 * D.numCrossings) j))]
  · rfl
  · intro d
    rw [dartNumber_smooth, look_arcNat]

/-! ### The states as numbers -/

/-- Two numbers below `2 ^ D.numCrossings` that give the same state are equal. -/
theorem stateOfNat_injOn (D : PD) {k k' : ℕ} (hk : k < 2 ^ D.numCrossings)
    (hk' : k' < 2 ^ D.numCrossings) (h : D.stateOfNat k = D.stateOfNat k') : k = k' := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < D.numCrossings
  · exact congrFun h ⟨i, hi⟩
  · have h2 : 2 ^ D.numCrossings ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hk h2),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hk' h2)]

/-- The states of a code with `n` crossings are numbered by the numbers below `2 ^ n`. -/
theorem stateOfNat_bijective (D : PD) :
    Function.Bijective fun k : Fin (2 ^ D.numCrossings) => D.stateOfNat k.val := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun k k' h => Fin.ext (D.stateOfNat_injOn k.isLt k'.isLt h), ?_⟩
  rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- The pairs (number of `B`-smoothings, number of circles) of the states with the numbers below
`M`, computed on numbers from the list `t` of the arcs. -/
def profileNat (D : PD) (t : List (ℕ × ℕ)) (M : ℕ) : List (ℕ × ℕ) :=
  (List.range M).map fun k =>
    (bitCount k D.numCrossings,
      circlesNat (D.arcNat t) D.overNat (4 * D.numCrossings) D.loops k)

/-- The pairs (number of `B`-smoothings, number of circles) of all states of a code, from a list
of the arcs, are those computed on numbers. -/
theorem profileOf_edgeOfTable (D : PD) (t : List (ℕ × ℕ)) :
    D.profileOf (D.edgeOfTable t) = ↑(D.profileNat t (2 ^ D.numCrossings)) := by
  have h1 : (Finset.univ : Finset D.State).val =
      (Finset.univ : Finset (Fin (2 ^ D.numCrossings))).val.map
        (Equiv.ofBijective _ D.stateOfNat_bijective) :=
    (Multiset.map_univ_val_equiv _).symm
  rw [profileOf, h1, Multiset.map_map, Fin.univ_val_map, profileNat,
    ← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply, Equiv.ofBijective_apply, card_stateOfNat, circlesOf_stateOfNat]

end PD

end Diagram

namespace LinkPoly

open Diagram LaurentPolynomial

/-- The state sum `jonesOf` as a sum over the list of the pairs (number of `B`-smoothings, number
of circles) of the states. -/
theorem jonesOf_eq_sum_profile {R : Type*} [CommRing R] (x : Rˣ) (D : PD) (e : D.Dart → D.Dart)
    (out : D.Dart → Bool) {L : List (ℕ × ℕ)} (hL : D.profileOf e = L) :
    jonesOf x D e out =
      (-1) ^ D.numCrossings *
          (x : R) ^ (Finset.univ.filter fun c : D.Crossing =>
            ((out (c, 0) == out (c, 1)) != D.oddOver c) = true).card *
          ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c : D.Crossing =>
            ((out (c, 0) == out (c, 1)) != D.oddOver c) = false).card) *
        (L.map fun q => (x : R) ^ q.1 * (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (q.2 - 1)).sum := by
  unfold jonesOf
  congr 1
  rw [← Multiset.sum_coe, ← Multiset.map_coe, ← hL, PD.profileOf, Multiset.map_map]
  rfl

/-- The Jones state sum at a unit `x` of a code with one component, for every orientation, from
tables, with the sum over the states computed on numbers: the list `E` of the arcs, the list `O`
of the directions of the darts for one orientation, and the value `v` of the state sum.  All
hypotheses can be decided by computation, the last one on natural numbers only. -/
theorem jonesAt_eq_of_natTables {R : Type*} [CommRing R] (x : Rˣ) (D : PD) (E : List (ℕ × ℕ))
    (O : List Bool) (v : R)
    (h : (∀ d, D.edge d = D.edgeOfTable E d) ∧
      (∀ d : D.Dart, PD.outOfTable O (D.edgeOfTable E d) = !PD.outOfTable O d) ∧
      (∀ d : D.Dart, PD.outOfTable O (D.opp d) = !PD.outOfTable O d) ∧
      D.componentsOf (D.edgeOfTable E) = 1 ∧
      (-1) ^ D.numCrossings *
          (x : R) ^ (Finset.univ.filter fun c : D.Crossing =>
            ((PD.outOfTable O (c, 0) == PD.outOfTable O (c, 1)) != D.oddOver c) = true).card *
          ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c : D.Crossing =>
            ((PD.outOfTable O (c, 0) == PD.outOfTable O (c, 1)) != D.oddOver c) = false).card) *
        ((D.profileNat E (2 ^ D.numCrossings)).map fun q =>
          (x : R) ^ q.1 * (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (q.2 - 1)).sum = v)
    (o : D.Orientation) : jonesAt x D o = v := by
  rw [jonesAt_eq_jonesOf x D h.1 h.2.1 h.2.2.1 h.2.2.2.1 o,
    jonesOf_eq_sum_profile x D _ _ (D.profileOf_edgeOfTable E)]
  exact h.2.2.2.2

/-- **The Jones polynomial of a code with one component, with its denominators cleared, from
tables**, with the states computed on numbers: the statement of
`LinkPoly.pow_mul_jones_of_tables`, where the list `L` of the pairs (number of `B`-smoothings,
number of circles) of the states is compared with the list computed on natural numbers. -/
theorem pow_mul_jones_of_natTables (D : PD) (E : List (ℕ × ℕ)) (O : List Bool) {n p m C : ℕ}
    {L : List (ℕ × ℕ)}
    (h : (∀ d, D.edge d = D.edgeOfTable E d) ∧
      (∀ d : D.Dart, PD.outOfTable O (D.edgeOfTable E d) = !PD.outOfTable O d) ∧
      (∀ d : D.Dart, PD.outOfTable O (D.opp d) = !PD.outOfTable O d) ∧
      D.componentsOf (D.edgeOfTable E) = 1 ∧ D.numCrossings = n ∧
      (Finset.univ.filter fun c : D.Crossing =>
        ((PD.outOfTable O (c, 0) == PD.outOfTable O (c, 1)) != D.oddOver c) = true).card = p ∧
      (Finset.univ.filter fun c : D.Crossing =>
        ((PD.outOfTable O (c, 0) == PD.outOfTable O (c, 1)) != D.oddOver c) = false).card = m ∧
      (↑(D.profileNat E (2 ^ D.numCrossings)) : Multiset (ℕ × ℕ)) = ↑L)
    (hC : ∀ q ∈ L, q.2 - 1 ≤ C) (o : D.Orientation) :
    (T 1 : ℤ[T;T⁻¹]) ^ (2 * m + C) * jones D o = (-1) ^ n * T 1 ^ p *
      (L.map fun q =>
        (T 1 : ℤ[T;T⁻¹]) ^ (q.1 + (C - (q.2 - 1))) * (-T 1 ^ 2 - 1) ^ (q.2 - 1)).sum :=
  pow_mul_jones_of_tables D E O
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      (D.profileOf_edgeOfTable E).trans h.2.2.2.2.2.2.2⟩ hC o

end LinkPoly
