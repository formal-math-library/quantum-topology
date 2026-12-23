import Canon.Lemmas.Jacobi.ConwayState.Local
import Canon.Lemmas.Perm.CycleCheck

/-!
# Finite checks for the state sum of closed diagrams

The slots of `m` trivalent vertices are numbered `3 u + i`. A permutation of the slots is then a
table of numbers, a state of the vertices is a number below `2 ^ m` read in binary, and the
alternating sum over the states of the indicators of "one cycle" is evaluated by the kernel, on
tables packed into single numbers. This gives, for every permutation `R` of the slots with
prescribed values, the vanishing of the sum over the states `t` of the signs of those `t` for which
`flipRot t * R` is one cycle:

* `Jacobi.ConwayCheck.sum_flip_loop`: one vertex with a loop;
* `Jacobi.ConwayCheck.sum_flip_bubble`: two vertices joined by two edges, one of them joined to a
  third vertex;
* `Jacobi.ConwayCheck.sum_flip_tripod`: a vertex joined to three further vertices.

The three evaluations run over all tables of the free slots and take the kernel some seconds when
this file is compiled.
-/

namespace Jacobi

namespace ConwayCheck

open Equiv CycleCheck

/-- The number of the slot `i` of the vertex `u`. -/
def code {m : ℕ} (p : Fin m × Fin 3) : ℕ := 3 * p.1 + p.2

/-- Distinct slots have distinct numbers. -/
theorem code_injective {m : ℕ} : Function.Injective (code (m := m)) := by
  rintro ⟨u, i⟩ ⟨u', i'⟩ h
  simp only [code] at h
  have hi := i.2
  have hi' := i'.2
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp only <;> omega

/-- The rotation of the slots, on numbers: the slots of the vertices `u` with `t u = false` are
rotated by one step. -/
def rotCode (t : ℕ → Bool) (y : ℕ) : ℕ :=
  if t (y / 3) then y else 3 * (y / 3) + (y % 3 + 1) % 3

/-- A state of `m` vertices as a function on numbers. -/
def stateFun {m : ℕ} (t : Fin m → Bool) (u : ℕ) : Bool :=
  if h : u < m then t ⟨u, h⟩ else false

/-- The state read from the binary digits of a number below `2 ^ m` is the function of its
binary digits. -/
theorem stateFun_testBit {m c : ℕ} (hc : c < 2 ^ m) :
    (stateFun fun u : Fin m => c.testBit (u : ℕ)) = fun u => c.testBit u := by
  funext u
  unfold stateFun
  split_ifs with h
  · rfl
  · exact (Nat.testBit_eq_false_of_lt (hc.trans_le (Nat.pow_le_pow_right (by omega)
      (not_lt.mp h)))).symm

/-- The rotation of the slots at the vertices of a state corresponds, on numbers, to
`rotCode`. -/
theorem code_flipRot {m : ℕ} (t : Fin m → Bool) (x : Fin m × Fin 3) :
    code (flipRot t x) = rotCode (stateFun t) (code x) := by
  obtain ⟨u, i⟩ := x
  have hi := i.2
  have h1 : (3 * (u : ℕ) + (i : ℕ)) / 3 = u := by omega
  have h2 : (3 * (u : ℕ) + (i : ℕ)) % 3 = i := by omega
  rw [flipRot_apply]
  simp only [code, rotCode, h1, h2, stateFun, u.2, dite_true]
  by_cases ht : t u
  · simp [ht]
  · simp only [ht, Bool.false_eq_true, ↓reduceIte, Nat.add_left_cancel_iff]
    rw [Fin.val_add]
    rfl

/-- The sign of the state of `m` vertices with number `c`. -/
def signCode (m c : ℕ) : ℤ :=
  ∏ u ∈ Finset.range m, if c.testBit u then 1 else -1

/-- The sign of the state read from the binary digits of `c` is `signCode m c`. -/
theorem flipSign_testBit (m c : ℕ) :
    flipSign (fun u : Fin m => c.testBit (u : ℕ)) = signCode m c :=
  Fin.prod_univ_eq_prod_range (fun u => if c.testBit u then (1 : ℤ) else -1) m

/-! ### Tables packed into numbers -/

/-- A table of numbers below `32` packed into one number: `8` times the entry with index `y` stands
at the binary place `8 y`. -/
def pack (l : List ℕ) : ℕ :=
  l.foldr (fun a n => Nat.add (Nat.mul 8 a) (Nat.mul 256 n)) 0

/-- The byte of `n` at the binary place `x`. -/
def byte (n x : ℕ) : ℕ := Nat.land (Nat.shiftRight n x) 255

/-- The bytes of a packed table are `8` times its entries. -/
theorem byte_pack {l : List ℕ} (hl : ∀ a ∈ l, a < 32) (y : ℕ) :
    byte (pack l) (8 * y) = 8 * l.getD y 0 := by
  have hb : ∀ n x, byte n x = n / 2 ^ x % 2 ^ 8 := fun n x =>
    (Nat.and_two_pow_sub_one_eq_mod (n >>> x) 8).trans (by rw [Nat.shiftRight_eq_div_pow])
  have hp : ∀ a l, pack (a :: l) = 8 * a + 2 ^ 8 * pack l := fun _ _ => rfl
  induction l generalizing y with
  | nil => simp [hb, pack]
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    rw [hb, hp]
    cases y with
    | zero => simp only [Nat.mul_zero, List.getD_cons_zero]; omega
    | succ y =>
      have h : (8 * a + 2 ^ 8 * pack l) / 2 ^ 8 = pack l := by omega
      rw [show 8 * (y + 1) = 8 + 8 * y by ring, pow_add, ← Nat.div_div_eq_div_mul, h, ← hb,
        ih fun b hb => hl b (List.mem_cons_of_mem a hb), List.getD_cons_succ]

/-- The test that none of the first `k` points of a walk is `0`: the walk starts at `x`, and every
step reads the packed table `t` and then the packed table `r`. -/
def walk (r t k : ℕ) : ℕ → Bool :=
  Nat.rec (fun _ => true) (fun _ w x => cond (Nat.beq x 0) false (w (byte r (byte t x)))) k

/-- Walking through the packed tables of two functions is iterating their composition. -/
theorem walk_eq_avoid {r t : ℕ} {f g : ℕ → ℕ} (ht : ∀ y, byte t (8 * y) = 8 * g y)
    (hr : ∀ y, byte r (8 * g y) = 8 * f (g y)) (k x : ℕ) :
    walk r t k (8 * x) = avoid (fun y => f (g y)) 0 k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    change cond (Nat.beq (8 * x) 0) false (walk r t k (byte r (byte t (8 * x)))) = _
    rw [ht, hr, ih, avoid]
    cases x <;> rfl

/-- The rotation of the slots of `m` vertices in the state with number `c`, as a packed table. -/
def rotTable (m c : ℕ) : ℕ :=
  pack ((List.range (m * 3)).map (rotCode fun u => c.testBit u))

/-- The number of states in the list `l` whose rotation, followed after the packed table `t` of a
permutation of the slots of `m` vertices, is one cycle. -/
def numCycles (m t : ℕ) (l : List ℕ) : ℕ :=
  List.rec 0 (fun c _ n => cond (walk (rotTable m c) t (m * 3 - 1)
    (byte (rotTable m c) (byte t 0))) (Nat.succ n) n) l

/-- The count on packed tables is the count of the states that pass the test `oneCycle`. -/
theorem numCycles_pack {m : ℕ} (hm : m ≤ 10) {tab : List ℕ} (htab : ∀ a ∈ tab, a < m * 3)
    (hm0 : 0 < m) (l : List ℕ) :
    numCycles m (pack tab) l = l.countP fun c =>
      oneCycle (m * 3) fun y => rotCode (fun u => c.testBit u) (tab.getD y 0) := by
  have hlt : ∀ y, tab.getD y 0 < m * 3 := fun y => by
    rw [List.getD_eq_getElem?_getD]
    rcases h : tab[y]? with _ | a
    · simpa using hm0
    · exact htab a (List.mem_of_getElem? h)
  have ht : ∀ y, byte (pack tab) (8 * y) = 8 * tab.getD y 0 :=
    byte_pack fun a ha => (htab a ha).trans_le (by omega)
  have hr : ∀ c y, byte (rotTable m c) (8 * tab.getD y 0) =
      8 * rotCode (fun u => c.testBit u) (tab.getD y 0) := fun c y => by
    rw [rotTable, byte_pack]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (hlt y)]
      rfl
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      rw [List.mem_range] at hb
      unfold rotCode
      split_ifs <;> omega
  induction l with
  | nil => rfl
  | cons c l ih =>
    change cond (walk (rotTable m c) (pack tab) (m * 3 - 1)
      (byte (rotTable m c) (byte (pack tab) (8 * 0)))) (numCycles m (pack tab) l + 1)
        (numCycles m (pack tab) l) = _
    rw [ht, hr, walk_eq_avoid ht (hr c), ih, List.countP_cons, oneCycle]
    cases avoid _ 0 (m * 3 - 1) _ <;> simp

/-- The states of `m` vertices with sign `s`. -/
def statesOfSign (m : ℕ) (s : ℤ) : List ℕ :=
  (List.range (2 ^ m)).filter fun c => signCode m c = s

/-- The signs of the states with a property add up to the number of these states with sign `1` less
the number of those with sign `-1`. -/
theorem sum_signCode (m : ℕ) (p : ℕ → Bool) :
    ∑ c ∈ Finset.range (2 ^ m), (if p c = true then signCode m c else 0) =
      ((statesOfSign m 1).countP p : ℤ) - (statesOfSign m (-1)).countP p := by
  have hs : ∀ c, signCode m c = 1 ∨ signCode m c = -1 := fun c => by
    unfold signCode
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ]
      rcases ih with h | h <;> rw [h] <;> split_ifs <;> simp
  unfold statesOfSign
  induction 2 ^ m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ]
    simp only [List.filter_append, List.countP_append, List.filter_cons, List.filter_nil]
    rcases hs n with h | h <;> rcases hp : p n <;> simp [h, hp] <;> ring

/-- The test that the alternating sum over the states of `m` vertices, of the indicators that
the rotation of the state followed after the permutation with table `tab` is one cycle,
vanishes. -/
def balance (m : ℕ) (tab : List ℕ) : Bool :=
  tab.all (fun a => Nat.blt a (m * 3)) &&
    Nat.beq (numCycles m (pack tab) (statesOfSign m 1))
      (numCycles m (pack tab) (statesOfSign m (-1)))

/-- If a permutation `R` of the slots of `m` vertices, `1 ≤ m ≤ 10`, has the table `tab` and the
test `balance` succeeds, the signs of the states `t` for which `flipRot t * R` is one cycle add up
to zero. -/
theorem sum_flip_eq_zero_of_balance {m : ℕ} [NeZero m] (hm : m ≤ 10) (R : Perm (Fin m × Fin 3))
    (tab : List ℕ) (htab : ∀ x, code (R x) = tab.getD (code x) 0)
    (hbal : balance m tab = true) :
    ∑ t : Fin m → Bool, (if ∀ x y, (flipRot t * R).SameCycle x y then flipSign t else 0) = 0 := by
  have hiff : ∀ t : Fin m → Bool, (∀ x y, (flipRot t * R).SameCycle x y) ↔
      oneCycle (m * 3) (fun y => rotCode (stateFun t) (tab.getD y 0)) = true := by
    intro t
    have h := forall_sameCycle_iff_oneCycle (flipRot t * R) code code_injective
      (fun y => rotCode (stateFun t) (tab.getD y 0))
      (fun x => by rw [Perm.mul_apply, code_flipRot, htab]) ((0 : Fin m), (0 : Fin 3))
      (by simp [code])
    rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  rw [balance, Bool.and_eq_true, List.all_eq_true] at hbal
  have hlt : ∀ a ∈ tab, a < m * 3 := fun a ha => Nat.le_of_ble_eq_true (hbal.1 a ha)
  have hcount := Nat.eq_of_beq_eq_true hbal.2
  rw [numCycles_pack hm hlt (NeZero.pos m), numCycles_pack hm hlt (NeZero.pos m)] at hcount
  rw [sum_bool_fun_eq_sum_range]
  refine Eq.trans (Finset.sum_congr rfl fun c hc => ?_)
    ((sum_signCode m _).trans (sub_eq_zero.2 (congrArg Nat.cast hcount)))
  rw [Finset.mem_range] at hc
  rw [← stateFun_testBit hc, ← flipSign_testBit]
  exact if_congr (hiff _) rfl rfl

/-! ### A vertex joined to three further vertices -/

/-- The table of a permutation of the slots of four vertices, the first joined by its slots
`0`, `1`, `2` to the slots `0` of the others, from its six values that are not prescribed. -/
def tripodTab (p : List ℕ) : List ℕ :=
  [4, 7, 10, 1, p.getD 0 0, p.getD 1 0, 2, p.getD 2 0, p.getD 3 0, 0, p.getD 4 0, p.getD 5 0]

set_option maxRecDepth 100000 in
/-- The check for a vertex joined to three further vertices: for every table with the prescribed
values, the signs of the states for which the rotation followed after the table is one cycle add
up to zero. -/
theorem tripod_check :
    (List.permutations' [3, 5, 6, 8, 9, 11]).all (fun p => balance 4 (tripodTab p)) = true := by
  decide +kernel

/-- **The tripod.** Let `R` be a permutation of the slots of four vertices with the values of a
boundary walk when the slots `0`, `1`, `2` of the first vertex are joined to the slots `0` of the
other three and all four are in the state `true`. Then the signs of the states `t` of the four
vertices for which `flipRot t * R` is one cycle add up to zero. -/
theorem sum_flip_tripod (R : Perm (Fin 4 × Fin 3))
    (h0 : R (0, 0) = (1, 1)) (h1 : R (0, 1) = (2, 1)) (h2 : R (0, 2) = (3, 1))
    (h3 : R (1, 0) = (0, 1)) (h4 : R (2, 0) = (0, 2)) (h5 : R (3, 0) = (0, 0)) :
    ∑ t : Fin 4 → Bool, (if ∀ x y, (flipRot t * R).SameCycle x y then flipSign t else 0) = 0 := by
  have hperm : [code (R (1, 1)), code (R (1, 2)), code (R (2, 1)), code (R (2, 2)),
      code (R (3, 1)), code (R (3, 2))] ∈ List.permutations' [3, 5, 6, 8, 9, 11] := by
    rw [List.mem_permutations']
    exact map_perm_of_pinned code code_injective R
      [((0, 0), (1, 1)), ((0, 1), (2, 1)), ((0, 2), (3, 1)), ((1, 0), (0, 1)),
        ((2, 0), (0, 2)), ((3, 0), (0, 0))]
      (by simp [h0, h1, h2, h3, h4, h5]) [(1, 1), (1, 2), (2, 1), (2, 2), (3, 1), (3, 2)]
      [3, 5, 6, 8, 9, 11] (by decide) (by decide +kernel) (by decide +kernel) (by decide)
  refine sum_flip_eq_zero_of_balance (by decide) R _ ?_ (List.all_eq_true.mp tripod_check _ hperm)
  rintro ⟨u, i⟩
  fin_cases u <;> fin_cases i <;> simp [tripodTab, code, h0, h1, h2, h3, h4, h5]

/-! ### One vertex with a loop -/

/-- The check for one vertex whose slots `0` and `1` are joined by an edge: for the table with
the prescribed values, the signs of the states for which the rotation followed after the table
is one cycle add up to zero. -/
theorem loop_check₁ :
    (List.permutations' [0]).all (fun p => balance 1 [2, 1, p.getD 0 0]) = true := by
  decide +kernel

/-- The check for one vertex whose slots `0` and `2` are joined by an edge: for the table with
the prescribed values, the signs of the states for which the rotation followed after the table
is one cycle add up to zero. -/
theorem loop_check₂ :
    (List.permutations' [2]).all (fun p => balance 1 [0, p.getD 0 0, 1]) = true := by
  decide +kernel

/-- **The loop.** Let `R` be a permutation of the three slots of a vertex with the values of a
boundary walk when the slots `0` and `a ≠ 0` are joined by an edge and the vertex is in the state
`true`. Then `flipRot t * R` is one cycle for no state `t` of the vertex. -/
theorem sum_flip_loop (a : Fin 3) (ha : a ≠ 0) (R : Perm (Fin 1 × Fin 3))
    (h0 : R (0, 0) = (0, a + 1)) (h1 : R (0, a) = (0, 1)) :
    ∑ t : Fin 1 → Bool, (if ∀ x y, (flipRot t * R).SameCycle x y then flipSign t else 0) = 0 := by
  fin_cases a
  · exact absurd rfl ha
  · have h0' : R (0, 0) = (0, 2) := h0
    have h1' : R (0, 1) = (0, 1) := h1
    have hperm : [code (R (0, 2))] ∈ List.permutations' [0] := by
      rw [List.mem_permutations']
      exact map_perm_of_pinned code code_injective R [((0, 0), (0, 2)), ((0, 1), (0, 1))]
        (by simp [h0', h1']) [(0, 2)] [0] (by decide) (by decide) (by decide) (by decide)
    refine sum_flip_eq_zero_of_balance (by decide) R _ ?_ (List.all_eq_true.mp loop_check₁ _ hperm)
    rintro ⟨u, i⟩
    fin_cases u; fin_cases i <;> simp [code, h0', h1']
  · have h0' : R (0, 0) = (0, 0) := h0
    have h1' : R (0, 2) = (0, 1) := h1
    have hperm : [code (R (0, 1))] ∈ List.permutations' [2] := by
      rw [List.mem_permutations']
      exact map_perm_of_pinned code code_injective R [((0, 0), (0, 0)), ((0, 2), (0, 1))]
        (by simp [h0', h1']) [(0, 1)] [2] (by decide) (by decide) (by decide) (by decide)
    refine sum_flip_eq_zero_of_balance (by decide) R _ ?_ (List.all_eq_true.mp loop_check₂ _ hperm)
    rintro ⟨u, i⟩
    fin_cases u; fin_cases i <;> simp [code, h0', h1']

/-! ### Two vertices joined by two edges, one of them joined to a third vertex -/

/-- The check for two vertices joined by two edges that end at the slots `0` and `1` of the
second vertex, the first vertex being joined to a third: for every table with the prescribed
values, the signs of the states for which the rotation followed after the table is one cycle add
up to zero. -/
theorem bubble_check₁ :
    (List.permutations' [3, 6, 8]).all
      (fun p => balance 3 [7, 4, 5, 2, 0, p.getD 0 0, 1, p.getD 1 0, p.getD 2 0]) = true := by
  decide +kernel

/-- The check for two vertices joined by two edges that end at the slots `0` and `2` of the
second vertex, the first vertex being joined to a third: for every table with the prescribed
values, the signs of the states for which the rotation followed after the table is one cycle add
up to zero. -/
theorem bubble_check₂ :
    (List.permutations' [5, 6, 8]).all
      (fun p => balance 3 [7, 4, 3, 2, p.getD 0 0, 0, 1, p.getD 1 0, p.getD 2 0]) = true := by
  decide +kernel

/-- **The bubble.** Let `R` be a permutation of the slots of three vertices with the values of a
boundary walk when the slot `0` of the first vertex is joined to the slot `0` of the third, its
slots `1` and `2` are joined to the slots `0` and `b ≠ 0` of the second, and all three are in the
state `true`. Then the signs of the states `t` of the three vertices for which `flipRot t * R`
is one cycle add up to zero. -/
theorem sum_flip_bubble (b : Fin 3) (hb : b ≠ 0) (R : Perm (Fin 3 × Fin 3))
    (h0 : R (0, 0) = (2, 1)) (h1 : R (2, 0) = (0, 1)) (h2 : R (0, 1) = (1, 1))
    (h3 : R (1, 0) = (0, 2)) (h4 : R (0, 2) = (1, b + 1)) (h5 : R (1, b) = (0, 0)) :
    ∑ t : Fin 3 → Bool, (if ∀ x y, (flipRot t * R).SameCycle x y then flipSign t else 0) = 0 := by
  fin_cases b
  · exact absurd rfl hb
  · have h4' : R (0, 2) = (1, 2) := h4
    have h5' : R (1, 1) = (0, 0) := h5
    have hperm : [code (R (1, 2)), code (R (2, 1)), code (R (2, 2))] ∈
        List.permutations' [3, 6, 8] := by
      rw [List.mem_permutations']
      exact map_perm_of_pinned code code_injective R
        [((0, 0), (2, 1)), ((2, 0), (0, 1)), ((0, 1), (1, 1)), ((1, 0), (0, 2)),
          ((0, 2), (1, 2)), ((1, 1), (0, 0))]
        (by simp [h0, h1, h2, h3, h4', h5']) [(1, 2), (2, 1), (2, 2)] [3, 6, 8] (by decide)
        (by decide +kernel) (by decide +kernel) (by decide)
    refine sum_flip_eq_zero_of_balance (by decide) R _ ?_
      (List.all_eq_true.mp bubble_check₁ _ hperm)
    rintro ⟨u, i⟩
    fin_cases u <;> fin_cases i <;> simp [code, h0, h1, h2, h3, h4', h5']
  · have h4' : R (0, 2) = (1, 0) := h4
    have h5' : R (1, 2) = (0, 0) := h5
    have hperm : [code (R (1, 1)), code (R (2, 1)), code (R (2, 2))] ∈
        List.permutations' [5, 6, 8] := by
      rw [List.mem_permutations']
      exact map_perm_of_pinned code code_injective R
        [((0, 0), (2, 1)), ((2, 0), (0, 1)), ((0, 1), (1, 1)), ((1, 0), (0, 2)),
          ((0, 2), (1, 0)), ((1, 2), (0, 0))]
        (by simp [h0, h1, h2, h3, h4', h5']) [(1, 1), (2, 1), (2, 2)] [5, 6, 8] (by decide)
        (by decide +kernel) (by decide +kernel) (by decide)
    refine sum_flip_eq_zero_of_balance (by decide) R _ ?_
      (List.all_eq_true.mp bubble_check₂ _ hperm)
    rintro ⟨u, i⟩
    fin_cases u <;> fin_cases i <;> simp [code, h0, h1, h2, h3, h4', h5']

end ConwayCheck

end Jacobi
