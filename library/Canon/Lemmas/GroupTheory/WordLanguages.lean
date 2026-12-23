import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Iterate
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Languages of words, and words in the generators of three groups

Material on languages of words in the generators of a group: which languages are regular, and
which elements the words represent in the integers, in the infinite dihedral group and in the
free group on two generators.

## Languages

* `Language.isRegular_top`: the language of all words is regular.
* `Language.allEq a`: the words all of whose letters are `a`; `Language.isRegular_allEq`: it is
  regular.
* `Language.squareLength`, `Language.not_isRegular_squareLength`: over an alphabet with one
  letter, the words of square length do not form a regular language.
* `Language.chainDFA`, `Language.isRegular_setOf_isChain`: a local language over a finite
  alphabet, given by a condition on the letters and a condition on the pairs of neighbouring
  letters, is regular; it is accepted by the automaton that remembers the last letter read.
* `Language.headDFA`, `Language.isRegular_setOf_head?`: the words that are empty or begin with
  a letter of a given kind form a regular language.
* `List.isChain_iterate_apply`, `List.eq_iterate_of_isChain_cons`: the chains for the graph of
  a function are the lists of iterates.

## The integers

The integers, written multiplicatively, with the generators `1` and `-1`: a word in the two
generators represents an integer whose absolute value is at most the length of the word, and
every integer is represented by a word of length its absolute value that repeats one letter.

* `IntWords.gen`: the family of the two generators of the integers.
* `IntWords.prod_replicate_zero`, `IntWords.prod_replicate_one`: the value of a word that
  repeats one letter.
* `IntWords.abs_toAdd_prod_le`: the absolute value of the integer of a word is at most its
  length.
* `IntWords.exists_prod_eq`: every integer `z` has a word of length `|z|`.

## The infinite dihedral group

The infinite dihedral group `DihedralGroup 0` with the reflections `sr 0` and `sr 1`: its
Cayley graph is a line, on which the elements sit at the integer positions
`DihedralWords.pos`.

* `DihedralWords.pos`, `DihedralWords.pos_injective`: the position of an element.
* `DihedralWords.pos_sr_zero_mul`, `DihedralWords.pos_sr_one_mul`: multiplying on the left by
  a reflection reflects the line.
* `DihedralWords.exists_word_le_iff`: the word distance is the distance of the positions.
* `DihedralWords.pos_prod_iterate_two`, `DihedralWords.pos_prod_iterate_six`: the positions of
  the alternating words, and of words that make a step only with every other letter.
* `DihedralWords.isRegular_six`, `DihedralWords.exists_mem_six_prod_eq`,
  `DihedralWords.abs_pos_take_sub_le_six`, `DihedralWords.exists_lt_abs_pos_take_sub_six`: with
  six letters for the two reflections and the identity, the language of the words that go up at
  full speed and down at half speed is regular, represents every element and has the fellow
  traveller property on the right, but not on the left.

## The free group on two generators

The free group on `a` and `b` with the four letters `a`, `a⁻¹`, `b`, `b⁻¹`: every element has
exactly one reduced word, and multiplying by a letter, on either side, adds the letter to the
reduced word or cancels a letter of it.

* `FreeGroup.IsReduced.eq_of_mk_eq`, `FreeGroup.IsReduced.eq_cons_or_eq_cons_of_mk_cons_eq`,
  `FreeGroup.IsReduced.eq_append_or_eq_append_of_mk_append_eq`: reduced words of a free group
  are unique, and a letter multiplied on the left or on the right is added or cancelled.
* `FreeWords.gen`, `FreeWords.inv`, `FreeWords.reduced`: the four letters, the inverse letter,
  the language of the reduced words.
* `FreeWords.isRegular_reduced`, `FreeWords.exists_mem_reduced_prod_eq`: the reduced words
  form a regular language that represents every element.
* `FreeWords.exists_prod_take_mul_eq`, `FreeWords.exists_mul_prod_take_mul_eq`: the reduced
  words are fellow travellers on the right and on the left, with the constant `1`.
* `FreeWords.exists_forall_inv_mul_prod_take_mul_ne`: the prefixes of the reduced word of
  `a ^ k`, multiplied on the left by `b⁻¹`, do not stay within `k` letters of the prefixes of
  the reduced word of `b * a ^ k`.
-/

namespace Language

variable {α : Type}

/-- The language of all words is regular: an automaton with one state accepts it. -/
theorem isRegular_top : (⊤ : Language α).IsRegular :=
  ⟨Unit, inferInstance, ⟨fun _ _ => (), (), Set.univ⟩, by
    ext x
    exact ⟨fun _ => trivial, fun _ => Set.mem_univ _⟩⟩

/-- The words all of whose letters are `a`. -/
def allEq (a : α) : Language α :=
  {w | ∀ x ∈ w, x = a}

theorem mem_allEq {a : α} {w : List α} : w ∈ allEq a ↔ ∀ x ∈ w, x = a :=
  Iff.rfl

theorem replicate_mem_allEq (a : α) (k : ℕ) : List.replicate k a ∈ allEq a :=
  fun _ hx => List.eq_of_mem_replicate hx

theorem eq_replicate_of_mem_allEq {a : α} {w : List α} (hw : w ∈ allEq a) :
    w = List.replicate w.length a :=
  List.eq_replicate_of_mem hw

/-- The words that repeat one letter form a regular language: an automaton with two states
remembers whether another letter has been read. -/
theorem isRegular_allEq [DecidableEq α] (a : α) : (allEq a).IsRegular := by
  refine ⟨Bool, inferInstance, ⟨fun s x => s && decide (x = a), true, {true}⟩, ?_⟩
  have key : ∀ (w : List α) (s : Bool),
      (DFA.mk (fun s x => s && decide (x = a)) true ({true} : Set Bool)).evalFrom s w = true ↔
        s = true ∧ ∀ x ∈ w, x = a := by
    intro w
    induction w with
    | nil => intro s; simp
    | cons y w ih =>
      intro s
      rw [DFA.evalFrom_cons, ih]
      simp [and_assoc]
  ext w
  rw [DFA.mem_accepts, Set.mem_singleton_iff, DFA.eval, key]
  simp [mem_allEq]

/-- The words over an alphabet with one letter whose length is a square. -/
def squareLength : Language (Fin 1) :=
  {w | ∃ j : ℕ, w.length = j * j}

/-- Over an alphabet with one letter, the words whose length is a square do not form a regular
language: pumping a long word of square length gives a length strictly between two consecutive
squares. -/
theorem not_isRegular_squareLength : ¬squareLength.IsRegular := by
  rintro ⟨σ, _, M, hM⟩
  have hmem : ∀ w : List (Fin 1), w ∈ M.accepts ↔ ∃ j : ℕ, w.length = j * j := by
    intro w
    rw [hM]
    exact Iff.rfl
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = Fintype.card σ + 1 := ⟨_, rfl⟩
  have hx : List.replicate (N * N) (0 : Fin 1) ∈ M.accepts :=
    (hmem _).2 ⟨N, List.length_replicate⟩
  have hlen : Fintype.card σ ≤ (List.replicate (N * N) (0 : Fin 1)).length := by
    rw [List.length_replicate]
    nlinarith
  obtain ⟨a, b, c, habc, hab, hb, hsub⟩ := M.pumping_lemma hx hlen
  have hstar : b ++ b ∈ KStar.kstar ({b} : Language (Fin 1)) :=
    Language.mem_kstar.2 ⟨[b, b], by simp, fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hy
      rw [hy]
      exact Set.mem_singleton b⟩
  have hmul : a ++ (b ++ b) ∈ ({a} : Language (Fin 1)) * KStar.kstar ({b} : Language (Fin 1)) :=
    Language.mem_mul.2 ⟨a, rfl, b ++ b, hstar, rfl⟩
  have hy : a ++ (b ++ b) ++ c ∈ M.accepts :=
    hsub (Language.mem_mul.2 ⟨a ++ (b ++ b), hmul, c, rfl, rfl⟩)
  obtain ⟨j, hj⟩ := (hmem _).1 hy
  have hq : 0 < b.length := List.length_pos_iff.2 hb
  have htot : a.length + b.length + c.length = N * N := by
    have := congrArg List.length habc
    simp only [List.length_replicate, List.length_append] at this
    omega
  have hj' : j * j = N * N + b.length := by
    rw [← hj]
    simp only [List.length_append]
    omega
  have h1 : N < j := by
    by_contra hle
    have : j * j ≤ N * N := Nat.mul_le_mul (Nat.le_of_not_lt hle) (Nat.le_of_not_lt hle)
    omega
  have h2 : (N + 1) * (N + 1) ≤ j * j := Nat.mul_le_mul h1 h1
  have h3 : b.length ≤ N := by omega
  nlinarith

/-! ### Local languages are regular -/

section Chain

variable {α : Type*}

open Classical in
/-- The automaton that accepts the words whose letters satisfy `F` and whose pairs of
neighbouring letters are related by `R`. The state `none` is a rejecting sink, `some none` is
the initial state, and `some (some b)` is reached after reading a word with last letter `b`
that has not been rejected. -/
noncomputable def chainDFA (R : α → α → Prop) (F : α → Prop) : DFA α (Option (Option α)) where
  step s a :=
    match s with
    | none => none
    | some none => if F a then some (some a) else none
    | some (some b) => if R b a ∧ F a then some (some a) else none
  start := some none
  accept := {s | s ≠ none}

/-- The sink is never left. -/
theorem chainDFA_evalFrom_none (R : α → α → Prop) (F : α → Prop) (w : List α) :
    (chainDFA R F).evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [DFA.evalFrom_cons]
    exact ih

/-- From the state of the letter `b`, a word is not rejected exactly when `b` followed by the
word is a chain for `R` and the letters of the word satisfy `F`. -/
theorem chainDFA_evalFrom_some_some (R : α → α → Prop) (F : α → Prop) (b : α) (w : List α) :
    (chainDFA R F).evalFrom (some (some b)) w ≠ none ↔
      (b :: w).IsChain R ∧ ∀ a ∈ w, F a := by
  induction w generalizing b with
  | nil => simp
  | cons a w ih =>
    rw [DFA.evalFrom_cons]
    by_cases hba : R b a ∧ F a
    · have hstep : (chainDFA R F).step (some (some b)) a = some (some a) := if_pos hba
      rw [hstep, ih a, List.isChain_cons_cons, List.forall_mem_cons]
      tauto
    · have hstep : (chainDFA R F).step (some (some b)) a = none := if_neg hba
      rw [hstep, chainDFA_evalFrom_none, List.isChain_cons_cons, List.forall_mem_cons]
      tauto

/-- A word is accepted by `chainDFA R F` exactly when it is a chain for `R` and its letters
satisfy `F`. -/
theorem mem_accepts_chainDFA (R : α → α → Prop) (F : α → Prop) (w : List α) :
    w ∈ (chainDFA R F).accepts ↔ w.IsChain R ∧ ∀ a ∈ w, F a := by
  change (chainDFA R F).evalFrom (some none) w ≠ none ↔ _
  cases w with
  | nil => simp
  | cons a w =>
    rw [DFA.evalFrom_cons]
    by_cases ha : F a
    · have hstep : (chainDFA R F).step (some none) a = some (some a) := if_pos ha
      rw [hstep, chainDFA_evalFrom_some_some, List.forall_mem_cons]
      tauto
    · have hstep : (chainDFA R F).step (some none) a = none := if_neg ha
      rw [hstep, chainDFA_evalFrom_none, List.forall_mem_cons]
      tauto

/-- **Local languages over a finite alphabet are regular.** -/
theorem isRegular_setOf_isChain [Fintype α] (R : α → α → Prop) (F : α → Prop) :
    Language.IsRegular ({w : List α | w.IsChain R ∧ ∀ a ∈ w, F a} : Set (List α)) :=
  Language.isRegular_iff.2 ⟨Option (Option α), inferInstance, chainDFA R F,
    Set.ext (mem_accepts_chainDFA R F)⟩

open Classical in
/-- The automaton that accepts the words that are empty or begin with a letter satisfying
`P`. The state `none` is the initial state; the first letter `a` leads to `some true` when
`P a` holds and to `some false` otherwise, and these two states are never left. -/
noncomputable def headDFA (P : α → Prop) : DFA α (Option Bool) where
  step s a :=
    match s with
    | none => some (decide (P a))
    | some b => some b
  start := none
  accept := {s | s ≠ some false}

/-- After the first letter the state does not change. -/
theorem headDFA_evalFrom_some (P : α → Prop) (b : Bool) (w : List α) :
    (headDFA P).evalFrom (some b) w = some b := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [DFA.evalFrom_cons]
    exact ih

/-- A word is accepted by `headDFA P` exactly when its first letter, if there is one,
satisfies `P`. -/
theorem mem_accepts_headDFA (P : α → Prop) (w : List α) :
    w ∈ (headDFA P).accepts ↔ ∀ a ∈ w.head?, P a := by
  classical
  change (headDFA P).evalFrom none w ≠ some false ↔ _
  cases w with
  | nil => simp
  | cons a w =>
    rw [DFA.evalFrom_cons]
    have hstep : (headDFA P).step none a = some (decide (P a)) := rfl
    rw [hstep, headDFA_evalFrom_some]
    simp

/-- The words that are empty or begin with a letter satisfying `P` form a regular language. -/
theorem isRegular_setOf_head? (P : α → Prop) :
    Language.IsRegular ({w : List α | ∀ a ∈ w.head?, P a} : Set (List α)) :=
  Language.isRegular_iff.2 ⟨Option Bool, inferInstance, headDFA P,
    Set.ext (mem_accepts_headDFA P)⟩

end Chain

end Language

namespace List

variable {α : Type*}

/-- The iterates of a function form a chain for its graph. -/
theorem isChain_iterate_apply (s : α → α) (c : α) (n : ℕ) :
    (List.iterate s c n).IsChain (fun x y => y = s x) := by
  induction n generalizing c with
  | zero => exact List.isChain_nil
  | succ n ih =>
    cases n with
    | zero => exact List.isChain_singleton c
    | succ n => exact List.isChain_cons_cons.2 ⟨rfl, ih (s c)⟩

/-- A chain for the graph of a function is the list of the iterates of its first element. -/
theorem eq_iterate_of_isChain_cons (s : α → α) (c : α) (w : List α)
    (h : (c :: w).IsChain (fun x y => y = s x)) : c :: w = List.iterate s c (w.length + 1) := by
  induction w generalizing c with
  | nil => rfl
  | cons d w ih =>
    obtain ⟨hd, hw⟩ := List.isChain_cons_cons.1 h
    subst hd
    exact congrArg (c :: ·) (ih (s c) hw)

end List

namespace IntWords

open Multiplicative

/-- The generators `1` and `-1` of the integers, written multiplicatively. -/
def gen : Fin 2 → Multiplicative ℤ :=
  ![ofAdd 1, ofAdd (-1)]

theorem gen_zero : gen 0 = ofAdd 1 := rfl

theorem gen_one : gen 1 = ofAdd (-1) := rfl

theorem toAdd_prod_cons (a : Fin 2) (w : List (Fin 2)) :
    toAdd ((a :: w).map gen).prod = toAdd (gen a) + toAdd (w.map gen).prod := by
  rw [List.map_cons, List.prod_cons, toAdd_mul]

/-- The word that repeats the first generator `k` times represents `k`. -/
theorem prod_replicate_zero (k : ℕ) :
    ((List.replicate k (0 : Fin 2)).map gen).prod = ofAdd (k : ℤ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.map_cons, List.prod_cons, ih, gen_zero, ← ofAdd_add]
    congr 1
    push_cast
    ring

/-- The word that repeats the second generator `k` times represents `-k`. -/
theorem prod_replicate_one (k : ℕ) :
    ((List.replicate k (1 : Fin 2)).map gen).prod = ofAdd (-(k : ℤ)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.map_cons, List.prod_cons, ih, gen_one, ← ofAdd_add]
    congr 1
    push_cast
    ring

/-- The integer of a word has absolute value at most the length of the word. -/
theorem abs_toAdd_prod_le (w : List (Fin 2)) : |toAdd (w.map gen).prod| ≤ w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [toAdd_prod_cons, List.length_cons]
    have ha : |toAdd (gen a)| ≤ 1 := by
      revert a
      decide
    have := abs_add_le (toAdd (gen a)) (toAdd (w.map gen).prod)
    push_cast
    linarith

/-- Every integer `z` is represented by a word of length `|z|`. -/
theorem exists_prod_eq (z : ℤ) :
    ∃ r : List (Fin 2), r.length = z.natAbs ∧ (r.map gen).prod = ofAdd z := by
  rcases Int.natAbs_eq z with h | h
  · refine ⟨List.replicate z.natAbs 0, List.length_replicate, ?_⟩
    rw [prod_replicate_zero, ← h]
  · refine ⟨List.replicate z.natAbs 1, List.length_replicate, ?_⟩
    rw [prod_replicate_one, ← h]

end IntWords

namespace DihedralWords

open DihedralGroup

/-- An integer modulo `0` as an integer. -/
def toInt (i : ZMod 0) : ℤ := i

theorem toInt_add (i j : ZMod 0) : toInt (i + j) = toInt i + toInt j := rfl

theorem toInt_sub (i j : ZMod 0) : toInt (j - i) = toInt j - toInt i := rfl

theorem toInt_zero : toInt 0 = 0 := rfl

theorem toInt_one : toInt 1 = 1 := rfl

theorem toInt_injective : Function.Injective toInt := fun _ _ h => h

/-- The position of an element of the infinite dihedral group on the line. -/
def pos : DihedralGroup 0 → ℤ
  | r i => 2 * toInt i
  | sr i => 1 - 2 * toInt i

theorem pos_one : pos 1 = 0 := rfl

theorem pos_injective : Function.Injective pos := by
  intro x y h
  cases x with
  | r i =>
    cases y with
    | r j =>
      simp only [pos] at h
      exact congrArg r (toInt_injective (by omega))
    | sr j =>
      simp only [pos] at h
      omega
  | sr i =>
    cases y with
    | r j =>
      simp only [pos] at h
      omega
    | sr j =>
      simp only [pos] at h
      exact congrArg sr (toInt_injective (by omega))

theorem pos_sr_zero_mul (x : DihedralGroup 0) : pos (sr 0 * x) = 1 - pos x := by
  cases x with
  | r i =>
    rw [sr_mul_r]
    simp only [pos, toInt_add, toInt_zero]
    ring
  | sr i =>
    rw [sr_mul_sr]
    simp only [pos, toInt_sub, toInt_zero]
    ring

theorem pos_sr_one_mul (x : DihedralGroup 0) : pos (sr 1 * x) = -1 - pos x := by
  cases x with
  | r i =>
    rw [sr_mul_r]
    simp only [pos, toInt_add, toInt_one]
    ring
  | sr i =>
    rw [sr_mul_sr]
    simp only [pos, toInt_sub, toInt_one]
    ring

theorem pos_mul_sr_zero (x : DihedralGroup 0) :
    pos (x * sr 0) = pos x + 1 ∨ pos (x * sr 0) = pos x - 1 := by
  cases x with
  | r i =>
    rw [r_mul_sr]
    simp only [pos, toInt_sub, toInt_zero]
    omega
  | sr i =>
    rw [sr_mul_sr]
    simp only [pos, toInt_sub, toInt_zero]
    omega

theorem pos_mul_sr_one (x : DihedralGroup 0) :
    pos (x * sr 1) = pos x + 1 ∨ pos (x * sr 1) = pos x - 1 := by
  cases x with
  | r i =>
    rw [r_mul_sr]
    simp only [pos, toInt_sub, toInt_one]
    omega
  | sr i =>
    rw [sr_mul_sr]
    simp only [pos, toInt_sub, toInt_one]
    omega

/-- From every element, one of the two reflections leads one step up. -/
theorem exists_pos_mul_eq_add_one (x : DihedralGroup 0) :
    pos (x * sr 0) = pos x + 1 ∨ pos (x * sr 1) = pos x + 1 := by
  cases x with
  | r i =>
    left
    rw [r_mul_sr]
    simp only [pos, toInt_sub, toInt_zero]
    omega
  | sr i =>
    right
    rw [sr_mul_sr]
    simp only [pos, toInt_sub, toInt_one]
    omega

/-- From every element, one of the two reflections leads one step down. -/
theorem exists_pos_mul_eq_sub_one (x : DihedralGroup 0) :
    pos (x * sr 0) = pos x - 1 ∨ pos (x * sr 1) = pos x - 1 := by
  cases x with
  | r i =>
    right
    rw [r_mul_sr]
    simp only [pos, toInt_sub, toInt_one]
    omega
  | sr i =>
    left
    rw [sr_mul_sr]
    simp only [pos, toInt_sub, toInt_zero]
    omega

section Family

variable {m : ℕ} {π : Fin m → DihedralGroup 0}

/-- Multiplying on the right by the identity or by one of the two reflections moves the
position by at most one. -/
theorem abs_pos_mul_sub_le_one (hπ : ∀ c, π c = 1 ∨ π c = sr 0 ∨ π c = sr 1)
    (x : DihedralGroup 0) (c : Fin m) : |pos (x * π c) - pos x| ≤ 1 := by
  rw [abs_le]
  rcases hπ c with h | h | h
  · rw [h, mul_one]
    omega
  · rw [h]
    rcases pos_mul_sr_zero x with h' | h' <;> omega
  · rw [h]
    rcases pos_mul_sr_one x with h' | h' <;> omega

/-- A word of length `n` moves the position by at most `n`. -/
theorem abs_pos_mul_prod_sub_le (hπ : ∀ c, π c = 1 ∨ π c = sr 0 ∨ π c = sr 1)
    (x : DihedralGroup 0) (w : List (Fin m)) :
    |pos (x * (w.map π).prod) - pos x| ≤ w.length := by
  induction w generalizing x with
  | nil => simp
  | cons c w ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc, List.length_cons]
    have h1 := ih (x * π c)
    have h2 := abs_pos_mul_sub_le_one hπ x c
    rw [abs_le] at h1 h2 ⊢
    push_cast
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- When both reflections belong to the family, some word of length `d` moves the position up
by `d`. -/
theorem exists_pos_mul_prod_eq_add (ha : ∃ c, π c = sr 0) (hb : ∃ c, π c = sr 1) (d : ℕ)
    (x : DihedralGroup 0) :
    ∃ w : List (Fin m), w.length = d ∧ pos (x * (w.map π).prod) = pos x + d := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  induction d generalizing x with
  | zero => exact ⟨[], rfl, by simp⟩
  | succ d ih =>
    obtain ⟨c, hc⟩ : ∃ c, pos (x * π c) = pos x + 1 := by
      rcases exists_pos_mul_eq_add_one x with h | h
      · exact ⟨a, by rw [ha, h]⟩
      · exact ⟨b, by rw [hb, h]⟩
    obtain ⟨w, hw, hpos⟩ := ih (x * π c)
    refine ⟨c :: w, by rw [List.length_cons, hw], ?_⟩
    rw [List.map_cons, List.prod_cons, ← mul_assoc, hpos, hc]
    push_cast
    ring

/-- When both reflections belong to the family, some word of length `d` moves the position
down by `d`. -/
theorem exists_pos_mul_prod_eq_sub (ha : ∃ c, π c = sr 0) (hb : ∃ c, π c = sr 1) (d : ℕ)
    (x : DihedralGroup 0) :
    ∃ w : List (Fin m), w.length = d ∧ pos (x * (w.map π).prod) = pos x - d := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  induction d generalizing x with
  | zero => exact ⟨[], rfl, by simp⟩
  | succ d ih =>
    obtain ⟨c, hc⟩ : ∃ c, pos (x * π c) = pos x - 1 := by
      rcases exists_pos_mul_eq_sub_one x with h | h
      · exact ⟨a, by rw [ha, h]⟩
      · exact ⟨b, by rw [hb, h]⟩
    obtain ⟨w, hw, hpos⟩ := ih (x * π c)
    refine ⟨c :: w, by rw [List.length_cons, hw], ?_⟩
    rw [List.map_cons, List.prod_cons, ← mul_assoc, hpos, hc]
    push_cast
    ring

/-- For a family that consists of the identity and the two reflections and contains both
reflections, the word distance is the distance of the positions: `y` is the product of `x` and
at most `k` members of the family exactly when the positions of `x` and `y` differ by at most
`k`. -/
theorem exists_word_le_iff (hπ : ∀ c, π c = 1 ∨ π c = sr 0 ∨ π c = sr 1)
    (ha : ∃ c, π c = sr 0) (hb : ∃ c, π c = sr 1) (k : ℕ) (x y : DihedralGroup 0) :
    (∃ w : List (Fin m), w.length ≤ k ∧ x * (w.map π).prod = y) ↔ |pos y - pos x| ≤ k := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (abs_pos_mul_prod_sub_le hπ x w).trans (by exact_mod_cast hw)
  · intro h
    rw [abs_le] at h
    rcases le_total (pos x) (pos y) with hxy | hxy
    · obtain ⟨w, hw, hpos⟩ := exists_pos_mul_prod_eq_add ha hb (pos y - pos x).toNat x
      refine ⟨w, by omega, pos_injective ?_⟩
      rw [hpos]
      omega
    · obtain ⟨w, hw, hpos⟩ := exists_pos_mul_prod_eq_sub ha hb (pos x - pos y).toNat x
      refine ⟨w, by omega, pos_injective ?_⟩
      rw [hpos]
      omega

end Family

/-- The positions of the alternating words in the two reflections: the word of length `n`
that starts with the first reflection is at `n`, the one that starts with the second is at
`-n`. -/
theorem pos_prod_iterate_two (n : ℕ) :
    pos (((List.iterate (fun c : Fin 2 => c + 1) 0 n).map ![sr 0, sr 1]).prod) = n ∧
      pos (((List.iterate (fun c : Fin 2 => c + 1) 1 n).map ![sr 0, sr 1]).prod) = -n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    constructor
    · change pos (sr 0 * ((List.iterate (fun c : Fin 2 => c + 1) 1 n).map ![sr 0, sr 1]).prod) = _
      rw [pos_sr_zero_mul, ih.2]
      push_cast
      ring
    · change pos (sr 1 * ((List.iterate (fun c : Fin 2 => c + 1) 0 n).map ![sr 0, sr 1]).prod) = _
      rw [pos_sr_one_mul, ih.1]
      push_cast
      ring

/-- The positions of the words in six letters that follow the cycles `0 → 1 → 0` and
`3 → 5 → 2 → 4 → 3`, where the letters `0` and `2` stand for the first reflection, `1` and `3`
for the second, and `4` and `5` for the identity: on the first cycle every letter is a step, on
the second only every other letter. -/
theorem pos_prod_iterate_six (n : ℕ) :
    pos (((List.iterate ![(1 : Fin 6), 0, 4, 5, 3, 2] 0 n).map
        ![sr 0, sr 1, sr 0, sr 1, 1, 1]).prod) = n ∧
      pos (((List.iterate ![(1 : Fin 6), 0, 4, 5, 3, 2] 1 n).map
        ![sr 0, sr 1, sr 0, sr 1, 1, 1]).prod) = -n ∧
      pos (((List.iterate ![(1 : Fin 6), 0, 4, 5, 3, 2] 2 n).map
        ![sr 0, sr 1, sr 0, sr 1, 1, 1]).prod) = ((n + 1) / 2 : ℕ) ∧
      pos (((List.iterate ![(1 : Fin 6), 0, 4, 5, 3, 2] 3 n).map
        ![sr 0, sr 1, sr 0, sr 1, 1, 1]).prod) = -((n + 1) / 2 : ℕ) ∧
      pos (((List.iterate ![(1 : Fin 6), 0, 4, 5, 3, 2] 4 n).map
        ![sr 0, sr 1, sr 0, sr 1, 1, 1]).prod) = -(n / 2 : ℕ) ∧
      pos (((List.iterate ![(1 : Fin 6), 0, 4, 5, 3, 2] 5 n).map
        ![sr 0, sr 1, sr 0, sr 1, 1, 1]).prod) = (n / 2 : ℕ) := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change pos (sr 0 * ((List.iterate ![(1 : Fin 6), 0, 4, 5, 3, 2] 1 n).map
        ![sr 0, sr 1, sr 0, sr 1, 1, 1]).prod) = _
      rw [pos_sr_zero_mul, h1]
      push_cast
      ring
    · change pos (sr 1 * ((List.iterate ![(1 : Fin 6), 0, 4, 5, 3, 2] 0 n).map
        ![sr 0, sr 1, sr 0, sr 1, 1, 1]).prod) = _
      rw [pos_sr_one_mul, h0]
      push_cast
      ring
    · change pos (sr 0 * ((List.iterate ![(1 : Fin 6), 0, 4, 5, 3, 2] 4 n).map
        ![sr 0, sr 1, sr 0, sr 1, 1, 1]).prod) = _
      rw [pos_sr_zero_mul, h4]
      omega
    · change pos (sr 1 * ((List.iterate ![(1 : Fin 6), 0, 4, 5, 3, 2] 5 n).map
        ![sr 0, sr 1, sr 0, sr 1, 1, 1]).prod) = _
      rw [pos_sr_one_mul, h5]
      omega
    · change pos (1 * ((List.iterate ![(1 : Fin 6), 0, 4, 5, 3, 2] 3 n).map
        ![sr 0, sr 1, sr 0, sr 1, 1, 1]).prod) = _
      rw [one_mul, h3]
    · change pos (1 * ((List.iterate ![(1 : Fin 6), 0, 4, 5, 3, 2] 2 n).map
        ![sr 0, sr 1, sr 0, sr 1, 1, 1]).prod) = _
      rw [one_mul, h2]

/-! ### A language on six letters that travels at two speeds -/

section Six

variable {π : Fin 6 → DihedralGroup 0} {L : Language (Fin 6)}

/-- The six letters are the identity and the two reflections. -/
theorem six_eq_one_or (hπ : π = ![sr 0, sr 1, sr 0, sr 1, 1, 1]) (c : Fin 6) :
    π c = 1 ∨ π c = sr 0 ∨ π c = sr 1 := by
  subst hπ
  fin_cases c
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- The language of the words that follow one of the two cycles from its first letter `0` or
`3` is regular. -/
theorem isRegular_six
    (hL : L = {w : List (Fin 6) | w.IsChain (fun x y => y = ![(1 : Fin 6), 0, 4, 5, 3, 2] x) ∧
      ∀ x ∈ w.head?, x = 0 ∨ x = 3}) : L.IsRegular := by
  have h := (Language.isRegular_setOf_isChain
    (fun x y : Fin 6 => y = ![(1 : Fin 6), 0, 4, 5, 3, 2] x) (fun _ => True)).inf
    (Language.isRegular_setOf_head? (fun x : Fin 6 => x = 0 ∨ x = 3))
  have heq : L = ({w : List (Fin 6) | w.IsChain (fun x y => y = ![(1 : Fin 6), 0, 4, 5, 3, 2] x) ∧
      ∀ a ∈ w, True} : Language (Fin 6)) ⊓
      ({w : List (Fin 6) | ∀ a ∈ w.head?, a = 0 ∨ a = 3} : Language (Fin 6)) := by
    rw [hL]
    ext w
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun _ _ => trivial⟩, h2⟩
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, h2⟩
  rw [heq]
  exact h

/-- The positions of the prefixes of a word of the language: a word on the first cycle is at
`min t n` after `t` of its `n` letters, a word on the second cycle at `-⌈min t n / 2⌉`. -/
theorem pos_take_of_mem_six (hπ : π = ![sr 0, sr 1, sr 0, sr 1, 1, 1])
    (hL : L = {w : List (Fin 6) | w.IsChain (fun x y => y = ![(1 : Fin 6), 0, 4, 5, 3, 2] x) ∧
      ∀ x ∈ w.head?, x = 0 ∨ x = 3}) {w : List (Fin 6)} (hw : w ∈ L) :
    (∀ t : ℕ, pos (((w.take t).map π).prod) = (min t w.length : ℕ)) ∨
      ∀ t : ℕ, pos (((w.take t).map π).prod) = -(((min t w.length + 1) / 2 : ℕ) : ℤ) := by
  subst hπ hL
  obtain ⟨hchain, hhead⟩ := hw
  cases w with
  | nil =>
    left
    intro t
    simp [pos_one]
  | cons c w =>
    have hc := hhead c rfl
    rw [List.eq_iterate_of_isChain_cons _ c w hchain, List.length_iterate]
    rcases hc with rfl | rfl
    · left
      intro t
      rw [List.take_iterate]
      exact (pos_prod_iterate_six _).1
    · right
      intro t
      rw [List.take_iterate]
      exact (pos_prod_iterate_six _).2.2.2.1

/-- Every element is represented by a word of the language. -/
theorem exists_mem_six_prod_eq (hπ : π = ![sr 0, sr 1, sr 0, sr 1, 1, 1])
    (hL : L = {w : List (Fin 6) | w.IsChain (fun x y => y = ![(1 : Fin 6), 0, 4, 5, 3, 2] x) ∧
      ∀ x ∈ w.head?, x = 0 ∨ x = 3}) (x : DihedralGroup 0) :
    ∃ w ∈ L, (w.map π).prod = x := by
  subst hπ hL
  have hmem : ∀ (c : Fin 6) (n : ℕ), c = 0 ∨ c = 3 →
      List.iterate ![(1 : Fin 6), 0, 4, 5, 3, 2] c n ∈
        {w : List (Fin 6) | w.IsChain (fun x y => y = ![(1 : Fin 6), 0, 4, 5, 3, 2] x) ∧
          ∀ x ∈ w.head?, x = 0 ∨ x = 3} := by
    intro c n hc
    refine ⟨List.isChain_iterate_apply _ c n, ?_⟩
    cases n with
    | zero => simp
    | succ n =>
      intro y hy
      have : y = c := by
        simpa [List.iterate] using hy.symm
      rw [this]
      exact hc
  rcases le_total 0 (pos x) with h | h
  · refine ⟨_, hmem 0 (pos x).toNat (Or.inl rfl), pos_injective ?_⟩
    rw [(pos_prod_iterate_six _).1]
    omega
  · refine ⟨_, hmem 3 (2 * (-pos x).toNat) (Or.inr rfl), pos_injective ?_⟩
    rw [(pos_prod_iterate_six _).2.2.2.1]
    omega

/-- The language has the fellow traveller property on the right: when the elements of two
words differ by a letter on the right, their prefixes of equal length stay within two steps. -/
theorem abs_pos_take_sub_le_six (hπ : π = ![sr 0, sr 1, sr 0, sr 1, 1, 1])
    (hL : L = {w : List (Fin 6) | w.IsChain (fun x y => y = ![(1 : Fin 6), 0, 4, 5, 3, 2] x) ∧
      ∀ x ∈ w.head?, x = 0 ∨ x = 3}) {w v : List (Fin 6)} (hw : w ∈ L) (hv : v ∈ L)
    {g : DihedralGroup 0} (hg : g ∈ insert (1 : DihedralGroup 0) (Set.range π))
    (h : (w.map π).prod * g = (v.map π).prod) (t : ℕ) :
    |pos (((v.take t).map π).prod) - pos (((w.take t).map π).prod)| ≤ 2 := by
  have hends : |pos ((v.map π).prod) - pos ((w.map π).prod)| ≤ 1 := by
    rw [← h]
    rcases hg with rfl | ⟨c, rfl⟩
    · simp
    · exact abs_pos_mul_sub_le_one (six_eq_one_or hπ) _ c
  rw [abs_le] at hends ⊢
  rcases pos_take_of_mem_six hπ hL hw with hw' | hw' <;>
    rcases pos_take_of_mem_six hπ hL hv with hv' | hv' <;>
    · have h1 := hw' w.length
      have h2 := hv' v.length
      rw [List.take_length] at h1 h2
      rw [h1, h2] at hends
      rw [hw' t, hv' t]
      omega

/-- The language does not have the fellow traveller property on the left: for every `k` there
are two words whose elements differ by the second reflection on the left, and a length at
which the prefix of one and the reflected prefix of the other are more than `k` steps apart. -/
theorem exists_lt_abs_pos_take_sub_six (hπ : π = ![sr 0, sr 1, sr 0, sr 1, 1, 1])
    (hL : L = {w : List (Fin 6) | w.IsChain (fun x y => y = ![(1 : Fin 6), 0, 4, 5, 3, 2] x) ∧
      ∀ x ∈ w.head?, x = 0 ∨ x = 3}) (k : ℕ) :
    ∃ w ∈ L, ∃ v ∈ L, ∃ t : ℕ, π 1 * (w.map π).prod = (v.map π).prod ∧
      (k : ℤ) < |pos (((v.take t).map π).prod) - pos (π 1 * ((w.take t).map π).prod)| := by
  obtain ⟨w, hw, hwx⟩ := exists_mem_six_prod_eq hπ hL (r (show ZMod 0 from (k + 1 : ℤ)))
  obtain ⟨v, hv, hvx⟩ := exists_mem_six_prod_eq hπ hL (π 1 * r (show ZMod 0 from (k + 1 : ℤ)))
  refine ⟨w, hw, v, hv, w.length, by rw [hwx, hvx], ?_⟩
  have hπ1 : π 1 = sr 1 := by rw [hπ]; rfl
  have hposw : pos ((w.map π).prod) = 2 * (k + 1) := by rw [hwx]; rfl
  have hposv : pos ((v.map π).prod) = -1 - 2 * (k + 1) := by
    rw [hvx, hπ1, pos_sr_one_mul]
    rfl
  rw [List.take_length, hπ1, pos_sr_one_mul, hposw]
  rcases pos_take_of_mem_six hπ hL hw with hw' | hw'
  · have h1 := hw' w.length
    rw [List.take_length, hposw] at h1
    rcases pos_take_of_mem_six hπ hL hv with hv' | hv'
    · have h2 := hv' v.length
      rw [List.take_length, hposv] at h2
      omega
    · have h2 := hv' v.length
      rw [List.take_length, hposv] at h2
      rw [hv' w.length, lt_abs]
      omega
  · have h1 := hw' w.length
    rw [List.take_length, hposw] at h1
    omega

end Six

end DihedralWords

namespace FreeGroup

variable {α : Type*} [DecidableEq α]

/-- Two reduced words that represent the same element of the free group are equal. -/
theorem IsReduced.eq_of_mk_eq {L₁ L₂ : List (α × Bool)} (h₁ : IsReduced L₁) (h₂ : IsReduced L₂)
    (h : mk L₁ = mk L₂) : L₁ = L₂ := by
  rw [← h₁.reduce_eq, ← h₂.reduce_eq]
  exact reduce.sound h

/-- The formal inverse of a reduced word is reduced. -/
theorem IsReduced.invRev {L : List (α × Bool)} (h : IsReduced L) : IsReduced (invRev L) := by
  rw [isReduced_iff_reduce_eq, reduce_invRev, h.reduce_eq]

/-- Multiplying a reduced word on the left by a letter either puts the letter in front of it
or cancels its first letter. -/
theorem IsReduced.eq_cons_or_eq_cons_of_mk_cons_eq {L₁ L₂ : List (α × Bool)} (h₁ : IsReduced L₁)
    (h₂ : IsReduced L₂) {c : α × Bool} (h : mk (c :: L₁) = mk L₂) :
    L₂ = c :: L₁ ∨ L₁ = (c.1, !c.2) :: L₂ := by
  cases L₁ with
  | nil => exact Or.inl (IsReduced.eq_of_mk_eq h₂ IsReduced.singleton h.symm)
  | cons d L =>
    by_cases hcd : c.1 = d.1 → c.2 = d.2
    · exact Or.inl (IsReduced.eq_of_mk_eq h₂ (isReduced_cons_cons.2 ⟨hcd, h₁⟩) h.symm)
    · obtain ⟨h1, h2⟩ := Classical.not_imp.1 hcd
      have hd : d = (c.1, !c.2) := by
        rcases c with ⟨x, b⟩
        rcases d with ⟨y, b'⟩
        simp only at h1 h2
        subst h1
        cases b <;> cases b' <;> simp_all
      subst hd
      have hL : IsReduced L := h₁.infix ⟨[(c.1, !c.2)], [], by simp⟩
      have hstep : mk (c :: (c.1, !c.2) :: L) = mk L :=
        Quot.sound (Red.Step.cons_not (L := L) (x := c.1) (b := c.2))
      exact Or.inr (congrArg _ (IsReduced.eq_of_mk_eq hL h₂ (hstep.symm.trans h)))

/-- Multiplying a reduced word on the right by a letter either puts the letter behind it or
cancels its last letter. -/
theorem IsReduced.eq_append_or_eq_append_of_mk_append_eq {L₁ L₂ : List (α × Bool)}
    (h₁ : IsReduced L₁) (h₂ : IsReduced L₂) {c : α × Bool} (h : mk (L₁ ++ [c]) = mk L₂) :
    L₂ = L₁ ++ [c] ∨ L₁ = L₂ ++ [(c.1, !c.2)] := by
  have h' : mk ((c.1, !c.2) :: FreeGroup.invRev L₁) = mk (FreeGroup.invRev L₂) := by
    rw [← inv_mk, ← h, inv_mk, invRev_append]
    rfl
  rcases IsReduced.eq_cons_or_eq_cons_of_mk_cons_eq h₁.invRev h₂.invRev h' with h | h
  · left
    have := congrArg FreeGroup.invRev h
    rw [invRev_invRev, invRev_cons, invRev_invRev] at this
    simpa [FreeGroup.invRev] using this
  · right
    have := congrArg FreeGroup.invRev h
    rw [invRev_invRev, invRev_cons, invRev_invRev] at this
    simpa [FreeGroup.invRev] using this

end FreeGroup

namespace FreeWords

open FreeGroup

/-- The four letters `a`, `a⁻¹`, `b`, `b⁻¹` of the free group on two generators `a = of 0` and
`b = of 1`. -/
def gen : Fin 4 → FreeGroup (Fin 2) :=
  ![of 0, (of 0)⁻¹, of 1, (of 1)⁻¹]

/-- The letters as letters of the words of which the free group is a quotient. -/
def letter : Fin 4 → Fin 2 × Bool :=
  ![(0, true), (0, false), (1, true), (1, false)]

/-- The inverse letter. -/
def inv : Fin 4 → Fin 4 :=
  ![1, 0, 3, 2]

/-- The reduced words: no letter is followed by its inverse. -/
def reduced : Language (Fin 4) :=
  {w | w.IsChain (fun c d => d ≠ inv c)}

/-- A word in the four letters is reduced exactly when it is a reduced word of the free
group. -/
theorem mem_reduced {w : List (Fin 4)} : w ∈ reduced ↔ IsReduced (w.map letter) := by
  rw [FreeGroup.IsReduced, List.isChain_map]
  exact ⟨fun h => h.imp (by decide), fun h => h.imp (by decide)⟩

theorem mk_letter (c : Fin 4) : mk [letter c] = gen c := by
  fin_cases c <;> rfl

theorem letter_inv (c : Fin 4) : letter (inv c) = ((letter c).1, !(letter c).2) := by
  fin_cases c <;> rfl

theorem gen_inv (c : Fin 4) : gen (inv c) = (gen c)⁻¹ := by
  fin_cases c <;> simp [gen, inv]

theorem letter_injective : Function.Injective letter := by
  decide

theorem letter_surjective : Function.Surjective letter := by
  decide

/-- The element of a word is the class of the word. -/
theorem prod_map_gen (w : List (Fin 4)) : (w.map gen).prod = mk (w.map letter) := by
  induction w with
  | nil => rfl
  | cons c w ih => rw [List.map_cons, List.prod_cons, ih, ← mk_letter, mul_mk]; rfl

/-- The reduced words form a regular language. -/
theorem isRegular_reduced : reduced.IsRegular := by
  have h : reduced = ({w : List (Fin 4) | w.IsChain (fun c d => d ≠ inv c) ∧ ∀ a ∈ w, True} :
      Set (List (Fin 4))) := by
    ext w
    exact ⟨fun h => ⟨h, fun _ _ => trivial⟩, fun h => h.1⟩
  rw [h]
  exact Language.isRegular_setOf_isChain _ _

/-- Every element of the free group is represented by a reduced word. -/
theorem exists_mem_reduced_prod_eq (x : FreeGroup (Fin 2)) :
    ∃ w ∈ reduced, (w.map gen).prod = x := by
  obtain ⟨w, hw⟩ := List.map_surjective_iff.2 letter_surjective x.toWord
  refine ⟨w, ?_, ?_⟩
  · rw [mem_reduced, hw]
    exact isReduced_toWord
  · rw [prod_map_gen, hw, mk_toWord]

/-- An element of the free group is represented by one reduced word only. -/
theorem eq_of_prod_eq {w v : List (Fin 4)} (hw : w ∈ reduced) (hv : v ∈ reduced)
    (h : (w.map gen).prod = (v.map gen).prod) : w = v := by
  rw [prod_map_gen, prod_map_gen] at h
  exact List.map_injective_iff.2 letter_injective
    (IsReduced.eq_of_mk_eq (mem_reduced.1 hw) (mem_reduced.1 hv) h)

/-- Multiplying by a letter on the left puts it in front of the reduced word or cancels the
first letter. -/
theorem eq_cons_or_eq_cons {w v : List (Fin 4)} (hw : w ∈ reduced) (hv : v ∈ reduced)
    {c : Fin 4} (h : gen c * (w.map gen).prod = (v.map gen).prod) :
    v = c :: w ∨ w = inv c :: v := by
  rw [prod_map_gen, prod_map_gen, ← mk_letter, mul_mk] at h
  rcases IsReduced.eq_cons_or_eq_cons_of_mk_cons_eq (mem_reduced.1 hw) (mem_reduced.1 hv) h
    with h | h
  · exact Or.inl (List.map_injective_iff.2 letter_injective (by simpa using h))
  · exact Or.inr (List.map_injective_iff.2 letter_injective (by simpa [letter_inv] using h))

/-- Multiplying by a letter on the right puts it behind the reduced word or cancels the last
letter. -/
theorem eq_append_or_eq_append {w v : List (Fin 4)} (hw : w ∈ reduced) (hv : v ∈ reduced)
    {c : Fin 4} (h : (w.map gen).prod * gen c = (v.map gen).prod) :
    v = w ++ [c] ∨ w = v ++ [inv c] := by
  rw [prod_map_gen, prod_map_gen, ← mk_letter, mul_mk] at h
  rcases IsReduced.eq_append_or_eq_append_of_mk_append_eq (mem_reduced.1 hw) (mem_reduced.1 hv) h
    with h | h
  · exact Or.inl (List.map_injective_iff.2 letter_injective (by simpa using h))
  · exact Or.inr (List.map_injective_iff.2 letter_injective (by simpa [letter_inv] using h))

/-- The element of a prefix and the element of the prefix with one more letter differ by at
most one letter. -/
theorem exists_prod_take_mul_eq_succ (u : List (Fin 4)) (s : ℕ) :
    ∃ r : List (Fin 4), r.length ≤ 1 ∧
      ((u.take s).map gen).prod * (r.map gen).prod = ((u.take (s + 1)).map gen).prod := by
  refine ⟨(u.drop s).take 1, by simp, ?_⟩
  rw [← List.prod_append, ← List.map_append, List.take_add]

/-- The element of a prefix with one more letter and the element of the prefix differ by at
most one letter. -/
theorem exists_prod_take_succ_mul_eq (u : List (Fin 4)) (s : ℕ) :
    ∃ r : List (Fin 4), r.length ≤ 1 ∧
      ((u.take (s + 1)).map gen).prod * (r.map gen).prod = ((u.take s).map gen).prod := by
  refine ⟨((u.drop s).take 1).map inv, by simp, ?_⟩
  rw [List.take_add, List.map_append, List.prod_append, mul_assoc]
  rcases h : (u.drop s).take 1 with _ | ⟨c, _ | ⟨d, l⟩⟩
  · simp
  · simp [gen_inv]
  · have := congrArg List.length h
    simp at this
    omega

/-- **The reduced words of the free group are fellow travellers on the right.** If the
elements of two reduced words differ by a letter on the right, or are equal, then the elements
of their prefixes of the same length differ by at most one letter on the right. -/
theorem exists_prod_take_mul_eq {w v : List (Fin 4)} (hw : w ∈ reduced) (hv : v ∈ reduced)
    {g : FreeGroup (Fin 2)} (hg : g ∈ insert (1 : FreeGroup (Fin 2)) (Set.range gen))
    (h : (w.map gen).prod * g = (v.map gen).prod) (t : ℕ) :
    ∃ r : List (Fin 4), r.length ≤ 1 ∧
      ((w.take t).map gen).prod * (r.map gen).prod = ((v.take t).map gen).prod := by
  rcases hg with rfl | ⟨c, rfl⟩
  · rw [mul_one] at h
    rw [eq_of_prod_eq hw hv h]
    exact ⟨[], Nat.zero_le _, mul_one _⟩
  · have key : w.take t = v.take t ∨ (w.take t = w ∧ v.take t = v) := by
      rcases eq_append_or_eq_append hw hv h with rfl | rfl
      · rcases le_or_gt t w.length with ht | ht
        · exact Or.inl (List.take_append_of_le_length ht).symm
        · exact Or.inr ⟨List.take_of_length_le ht.le, List.take_of_length_le (by simp; omega)⟩
      · rcases le_or_gt t v.length with ht | ht
        · exact Or.inl (List.take_append_of_le_length ht)
        · exact Or.inr ⟨List.take_of_length_le (by simp; omega), List.take_of_length_le ht.le⟩
    rcases key with hk | ⟨hk₁, hk₂⟩
    · rw [hk]
      exact ⟨[], Nat.zero_le _, mul_one _⟩
    · rw [hk₁, hk₂]
      exact ⟨[c], le_rfl, by simpa using h⟩

/-- **The reduced words of the free group are fellow travellers on the left.** If the element
of a reduced word `v` is the product of a letter `g`, or of `1`, and the element of a reduced
word `w`, then the product of `g` and the element of a prefix of `w` differs from the element
of the prefix of `v` of the same length by at most one letter on the right. -/
theorem exists_mul_prod_take_mul_eq {w v : List (Fin 4)} (hw : w ∈ reduced) (hv : v ∈ reduced)
    {g : FreeGroup (Fin 2)} (hg : g ∈ insert (1 : FreeGroup (Fin 2)) (Set.range gen))
    (h : g * (w.map gen).prod = (v.map gen).prod) (t : ℕ) :
    ∃ r : List (Fin 4), r.length ≤ 1 ∧
      g * ((w.take t).map gen).prod * (r.map gen).prod = ((v.take t).map gen).prod := by
  rcases hg with rfl | ⟨c, rfl⟩
  · rw [one_mul] at h
    rw [eq_of_prod_eq hw hv h, one_mul]
    exact ⟨[], Nat.zero_le _, mul_one _⟩
  · cases t with
    | zero => exact ⟨[inv c], le_rfl, by simp [gen_inv]⟩
    | succ s =>
      rcases eq_cons_or_eq_cons hw hv h with rfl | rfl
      · obtain ⟨r, hr, hr'⟩ := exists_prod_take_succ_mul_eq w s
        refine ⟨r, hr, ?_⟩
        rw [List.take_succ_cons, List.map_cons, List.prod_cons, mul_assoc, hr']
      · obtain ⟨r, hr, hr'⟩ := exists_prod_take_mul_eq_succ v s
        refine ⟨r, hr, ?_⟩
        rw [List.take_succ_cons, List.map_cons, List.prod_cons, gen_inv, mul_inv_cancel_left, hr']

/-- The element of a word has a reduced word that is at most as long. -/
theorem norm_prod_le (r : List (Fin 4)) : (r.map gen).prod.norm ≤ r.length := by
  rw [prod_map_gen]
  exact norm_mk_le.trans_eq (List.length_map _)

/-- The powers of the first letter. -/
theorem gen_zero_pow (n : ℕ) :
    (gen 0 ^ n : FreeGroup (Fin 2)) = mk (List.replicate n ((0 : Fin 2), true)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', ih, List.replicate_succ]; rfl

/-- The conjugate of `b ^ 2` by `a ^ n` has a reduced word of length `2 * n + 2`. -/
theorem norm_conj (n : ℕ) :
    ((gen 0 ^ n)⁻¹ * (gen 2 * gen 2) * gen 0 ^ n : FreeGroup (Fin 2)).norm = 2 * n + 2 := by
  have hred : IsReduced (List.replicate n ((0 : Fin 2), false) ++
      ([((1 : Fin 2), true), ((1 : Fin 2), true)] ++ List.replicate n ((0 : Fin 2), true))) := by
    refine List.isChain_append.2 ⟨List.isChain_replicate_of_rel n fun _ => rfl,
      List.isChain_append.2 ⟨by simp, List.isChain_replicate_of_rel n fun _ => rfl, ?_⟩, ?_⟩
    · intro x hx y hy
      rcases n with _ | n
      · simp at hy
      · simp [List.replicate_succ] at hx hy
        subst hx hy
        simp
    · intro x hx y hy
      simp at hy
      subst hy
      rcases n with _ | n
      · simp at hx
      · simp [List.getLast?_replicate] at hx
        subst hx
        simp
  have hmk : ((gen 0 ^ n)⁻¹ * (gen 2 * gen 2) * gen 0 ^ n : FreeGroup (Fin 2)) =
      mk (List.replicate n ((0 : Fin 2), false) ++
        ([((1 : Fin 2), true), ((1 : Fin 2), true)] ++ List.replicate n ((0 : Fin 2), true))) := by
    rw [gen_zero_pow, inv_mk, ← mul_mk, ← mul_mk, mul_assoc]
    congr 1
    simp [invRev]
  rw [hmk, norm, toWord_mk, hred.reduce_eq]
  simp
  omega

/-- **In the free group the translate by the inverse letter does not travel along.** For every
`k` there are reduced words `w` and `v` and a letter `g` such that `g` times the element of `w`
is the element of `v`, but the product of `g⁻¹` and the element of a prefix of `w` does not
differ from the element of the prefix of `v` of the same length by at most `k` letters. -/
theorem exists_forall_inv_mul_prod_take_mul_ne (k : ℕ) :
    ∃ w ∈ reduced, ∃ v ∈ reduced, ∃ g ∈ insert (1 : FreeGroup (Fin 2)) (Set.range gen),
      g * (w.map gen).prod = (v.map gen).prod ∧ ∃ t : ℕ, ∀ r : List (Fin 4), r.length ≤ k →
        g⁻¹ * ((w.take t).map gen).prod * (r.map gen).prod ≠ ((v.take t).map gen).prod := by
  have hw : List.replicate k (0 : Fin 4) ∈ reduced := by
    rw [mem_reduced, List.map_replicate]
    exact List.isChain_replicate_of_rel k fun _ => rfl
  have hv : (2 : Fin 4) :: List.replicate k (0 : Fin 4) ∈ reduced := by
    rw [mem_reduced, List.map_cons, List.map_replicate]
    cases k with
    | zero => exact IsReduced.singleton
    | succ k =>
      rw [List.replicate_succ]
      exact isReduced_cons_cons.2 ⟨fun h => absurd h (by decide),
        List.isChain_replicate_of_rel (k + 1) fun _ => rfl⟩
  refine ⟨_, hw, _, hv, gen 2, Or.inr ⟨2, rfl⟩, by simp, k + 1, fun r hr h => ?_⟩
  rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)] at h
  have hr' : (r.map gen).prod = (gen 0 ^ k)⁻¹ * (gen 2 * gen 2) * gen 0 ^ k := by
    simp only [List.map_cons, List.prod_cons, List.map_replicate, List.prod_replicate] at h
    rw [eq_inv_mul_of_mul_eq h]
    group
  have := norm_prod_le r
  rw [hr', norm_conj] at this
  omega

end FreeWords
