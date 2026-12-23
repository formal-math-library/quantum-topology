/-
Lemmas only: operations that the kernel reduces quickly, for evaluating the checks of stars.
-/
import Canon.Lemmas.FurtherTheory.GrigsbyNi.Star.CheckDefs

/-!
# Quick evaluation on stars

The kernel reduces recursors and the accelerated operations on natural numbers quickly, and
instances of decidability slowly.  Each operation here is written with the former and proved equal
to the one that it stands for, so that a check evaluated with these gives the check written usually.
-/

namespace FurtherTheory.GrigsbyNi.Star.Quick

/-- A binary digit. -/
noncomputable def bit' (m i : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1

/-- Negation. -/
noncomputable def not' (b : Bool) : Bool := Bool.rec true false b

/-- Conjunction. -/
noncomputable def and' (a b : Bool) : Bool := Bool.rec false b a

/-- Disjunction. -/
noncomputable def or' (a b : Bool) : Bool := Bool.rec b true a

/-- Choice by a truth value. -/
noncomputable def pick {α : Type} (c : Bool) (t e : α) : α := Bool.rec e t c

/-- Some entry satisfies the test. -/
noncomputable def any' {α : Type} (l : List α) (p : α → Bool) : Bool :=
  List.rec false (fun a _ ih => or' (p a) ih) l

/-- All entries satisfy the test. -/
noncomputable def all' {α : Type} (l : List α) (p : α → Bool) : Bool :=
  List.rec true (fun a _ ih => and' (p a) ih) l

/-- The entries that satisfy the test. -/
noncomputable def keep {α : Type} (l : List α) (p : α → Bool) : List α :=
  List.rec [] (fun a _ ih => pick (p a) (a :: ih) ih) l

/-- Negation of a truth table. -/
noncomputable def flipAll (a : ℕ) : ℕ := Nat.xor (allBits 12) a

/-- Conjunction of truth tables over a list. -/
noncomputable def meet {α : Type} (l : List α) (f : α → ℕ) : ℕ :=
  List.rec (allBits 12) (fun a _ ih => Nat.land (f a) ih) l

/-- Disjunction of truth tables over a list. -/
noncomputable def join {α : Type} (l : List α) (f : α → ℕ) : ℕ :=
  List.rec 0 (fun a _ ih => Nat.lor (f a) ih) l

/-- The lists of all entries, one after the other. -/
noncomputable def gather {α β : Type} (l : List α) (f : α → List β) : List β :=
  List.rec [] (fun a _ ih => List.rec ih (fun b _ ih' => b :: ih') (f a)) l

/-- The numbers of the octants. -/
def octants : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7]

/-- The numbers of the squares. -/
def squares : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

/-- The truth table of a digit. -/
noncomputable def col (i : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun n ih => pick (Nat.beq i n)
      (Nat.shiftLeft (Nat.sub (Nat.pow 2 (Nat.pow 2 n)) 1) (Nat.pow 2 n))
      (Nat.lor ih (Nat.shiftLeft ih (Nat.pow 2 n)))) 12

/-- The sense of turning of a square at an edge. -/
noncomputable def turn (e : ℕ × Bool × ℕ) : ℕ := pick e.2.1 (flipAll (col e.1)) (col e.1)

/-- The squares present at an edge. -/
noncomputable def present (pres : ℕ) (r : Round) : List (ℕ × Bool × ℕ) :=
  keep [r.1, r.2.1, r.2.2.1, r.2.2.2] fun e => bit' pres e.1

/-- One sweep of closing a set of octants under the absent squares. -/
noncomputable def sweep' (pres R : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun R => R)
    (fun s _ ih R => ih (pick (and' (not' (bit' pres s.1)) (or' (bit' R s.2.1) (bit' R s.2.2)))
      (Nat.lor (Nat.lor R (Nat.shiftLeft 1 s.2.1)) (Nat.shiftLeft 1 s.2.2)) R)) sides R

/-- The sector of an octant. -/
noncomputable def sector' (pres o : ℕ) : ℕ :=
  sweep' pres (sweep' pres (sweep' pres (sweep' pres (Nat.shiftLeft 1 o))))

/-- The least octants of the sectors. -/
noncomputable def leasts (pres : ℕ) : List ℕ :=
  keep octants fun o => Nat.beq (Nat.mod (sector' pres o) (Nat.pow 2 o)) 0

/-- An edge with three squares does not turn one way only. -/
noncomputable def valid (pres : ℕ) (r : Round) : ℕ :=
  match present pres r with
  | [a, b, c] => flipAll (Nat.land (flipAll (Nat.xor (turn a) (turn b)))
      (flipAll (Nat.xor (turn b) (turn c))))
  | _ => allBits 12

/-- An edge of the curve. -/
noncomputable def curve (pres : ℕ) (r : Round) : ℕ :=
  match present pres r with
  | [a, b] => flipAll (Nat.xor (turn a) (turn b))
  | _ => 0

/-- The octants of a set are shown one sign. -/
noncomputable def shown (pres : ℕ) (pos : Bool) (R : ℕ) : ℕ :=
  join sides fun s => pick (bit' pres s.1)
    (Nat.lor (pick (bit' R s.2.1) (pick pos (col s.1) (flipAll (col s.1))) 0)
      (pick (bit' R s.2.2) (pick pos (flipAll (col s.1)) (col s.1)) 0)) 0

/-- The octants of a set are shown one sign only. -/
noncomputable def one (pres R : ℕ) : ℕ := Nat.xor (shown pres true R) (shown pres false R)

/-- No edge has one or four squares present. -/
noncomputable def valence (pres : ℕ) : Bool :=
  all' rounds fun r =>
    and' (not' (Nat.beq (present pres r).length 1)) (not' (Nat.beq (present pres r).length 4))

theorem bit'_eq (m i : ℕ) : bit' m i = m.testBit i := by
  have : Nat.land (Nat.shiftRight m i) 1 = (m >>> i) % 2 := Nat.and_one_is_mod _
  rw [bit', this, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ i) with h | h <;> rw [h] <;> rfl

theorem not'_eq (b : Bool) : not' b = !b := by cases b <;> rfl

theorem and'_eq (a b : Bool) : and' a b = (a && b) := by cases a <;> rfl

theorem or'_eq (a b : Bool) : or' a b = (a || b) := by cases a <;> rfl

theorem pick_eq {α : Type} (c : Bool) (t e : α) : pick c t e = if c then t else e := by
  cases c <;> rfl

theorem any'_eq {α : Type} (l : List α) (p : α → Bool) : any' l p = l.any p := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (congrArg (or' (p a)) ih).trans (or'_eq _ _)

theorem all'_eq {α : Type} (l : List α) (p : α → Bool) : all' l p = l.all p := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (congrArg (and' (p a)) ih).trans (and'_eq _ _)

theorem keep_eq {α : Type} (l : List α) (p : α → Bool) : keep l p = l.filter p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change pick (p a) (a :: keep l p) (keep l p) = _
    rw [ih, List.filter_cons, pick_eq]

theorem beq_eq (a b : ℕ) : Nat.beq a b = (a == b) := by
  cases h : Nat.beq a b
  · have : a ≠ b := fun e => by subst e; simp at h
    simp [this]
  · simp [Nat.eq_of_beq_eq_true h]

theorem xor_eq (a b : ℕ) : Nat.xor a b = tableOps.differ a b := rfl

theorem full_eq : allBits 12 = tableOps.full := rfl

theorem flipAll_eq (a : ℕ) : flipAll a = tableOps.neg a := by
  rw [flipAll, Ops.neg, xor_eq, full_eq]

theorem land_eq (a b : ℕ) : Nat.land a b = tableOps.both a b := rfl

theorem zero_eq_bot : (0 : ℕ) = tableOps.bot := (Nat.xor_self _).symm

theorem lor_eq (a b : ℕ) : Nat.lor a b = tableOps.either a b := by
  apply Nat.eq_of_testBit_eq
  intro j
  change (a ||| b).testBit j = ((a ^^^ b) ^^^ (a &&& b)).testBit j
  simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit j <;> cases b.testBit j <;> rfl

theorem natLor_zero (a : ℕ) : Nat.lor a 0 = a := Nat.or_zero a

theorem zero_natLor (a : ℕ) : Nat.lor 0 a = a := Nat.zero_or a

theorem meet_eq {α : Type} (l : List α) (f : α → ℕ) : meet l f = tableOps.every (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (Nat.land (f a)) ih

theorem join_eq {α : Type} (l : List α) (f : α → ℕ) : join l f = tableOps.some' (l.map f) := by
  induction l with
  | nil => exact zero_eq_bot
  | cons a l ih =>
    change Nat.lor (f a) (join l f) = tableOps.either (f a) (tableOps.some' (l.map f))
    rw [ih, lor_eq]

theorem some'_append (l l' : List ℕ) :
    tableOps.some' (l ++ l') = Nat.lor (tableOps.some' l) (tableOps.some' l') := by
  induction l with
  | nil =>
    change _ = Nat.lor (tableOps.bot) _
    rw [← zero_eq_bot]
    exact (Nat.zero_or _).symm
  | cons a l ih =>
    change tableOps.either a (tableOps.some' (l ++ l')) = Nat.lor (tableOps.either a _) _
    rw [ih, ← lor_eq, ← lor_eq]
    exact (Nat.lor_assoc _ _ _).symm

theorem join_flatMap {α : Type} (l : List α) (g : α → List ℕ) :
    tableOps.some' (l.flatMap g) = join l fun a => tableOps.some' (g a) := by
  induction l with
  | nil => exact zero_eq_bot.symm
  | cons a l ih =>
    rw [List.flatMap_cons, some'_append, ih]
    rfl

theorem gather_eq {α β : Type} (l : List α) (f : α → List β) : gather l f = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ← ih]
    simp only [gather]
    induction f a with
    | nil => rfl
    | cons b k ih' => exact congrArg (b :: ·) ih'

theorem octants_eq : octants = List.range 8 := by decide

theorem squares_eq : squares = List.range 12 := by decide

theorem col_eq (i : ℕ) : col i = column 12 i := by
  unfold col
  generalize (12 : ℕ) = n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [column, ← ih, pick_eq, beq_eq]
    rfl

theorem turn_eq : turn = tableOps.turnValue (column 12) := by
  funext e
  simp only [turn, Ops.turnValue, pick_eq, col_eq, flipAll_eq]

theorem present_eq (pres : ℕ) (r : Round) : present pres r = Ops.presentList pres r := by
  obtain ⟨a, b, c, d⟩ := r
  simp only [present, keep_eq, bit'_eq, Ops.presentList]

theorem sweep'_eq (pres R : ℕ) : sweep' pres R = sweep pres R := by
  unfold sweep' sweep
  generalize sides = l
  induction l generalizing R with
  | nil => rfl
  | cons s l ih =>
    rw [List.foldl_cons]
    refine (ih _).trans ?_
    congr 1
    simp only [pick_eq, and'_eq, not'_eq, or'_eq, bit'_eq]
    rfl

theorem sector'_eq (pres o : ℕ) : sector' pres o = sector pres o := by
  simp only [sector', sector, sweep'_eq]
  rfl

theorem leasts_eq (pres : ℕ) : leasts pres = leastOctants pres := by
  simp only [leasts, leastOctants, keep_eq, octants_eq, beq_eq, sector'_eq]
  rfl

theorem valid_eq (pres : ℕ) (r : Round) : valid pres r = tableOps.validValue pres (column 12) r := by
  simp only [valid, Ops.validValue, present_eq, turn_eq, flipAll_eq, Ops.same, land_eq, xor_eq,
    full_eq]
  split <;> split <;> simp_all

theorem curve_eq (pres : ℕ) (r : Round) : curve pres r = tableOps.curveValue pres (column 12) r := by
  simp only [curve, Ops.curveValue, present_eq, turn_eq, zero_eq_bot, flipAll_eq, Ops.same, xor_eq]
  split <;> split <;> simp_all

theorem shown_eq (pres : ℕ) (pos : Bool) (R : ℕ) :
    shown pres pos R = tableOps.shownValue pres (column 12) pos R := by
  simp only [shown, Ops.shownValue, join_flatMap, pick_eq, bit'_eq, col_eq, flipAll_eq]
  congr 1
  funext s
  cases pres.testBit s.1 <;> cases R.testBit s.2.1 <;> cases R.testBit s.2.2 <;>
    simp only [Bool.false_eq_true, if_false, if_true, List.nil_append, List.cons_append,
      Ops.some', ← lor_eq, ← zero_eq_bot, natLor_zero, zero_natLor]

theorem one_eq (pres R : ℕ) : one pres R = tableOps.oneValue pres (column 12) R := by
  simp only [one, Ops.oneValue, shown_eq]
  rfl

theorem valence_eq (pres : ℕ) : valence pres = hasValence pres := by
  simp only [valence, hasValence, all'_eq, present_eq, and'_eq, not'_eq, beq_eq]
  congr 1
  funext r
  by_cases h₁ : (Ops.presentList pres r).length = 1 <;>
    by_cases h₄ : (Ops.presentList pres r).length = 4 <;> simp [h₁, h₄]

end FurtherTheory.GrigsbyNi.Star.Quick
