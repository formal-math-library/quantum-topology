/-
Lemmas only: a copy of the development in Detection/Balance/StarSound
over the quick check of stars.
-/
import Canon.Lemmas.FurtherTheory.GrigsbyNi.Star.QuickCheck
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness of the check of stars

The states of a star are read as bit masks.  A set of octants closed under the absent squares is a
disjoint union of sectors, so its weight is zero modulo four with the sectors'.

## Main results

* `FurtherTheory.GrigsbyNi.Star.weight_mod_four`
-/

namespace FurtherTheory.GrigsbyNi.Star


/-- The numbers below `n` at which `f` holds, as a bit mask. -/
def maskBelow : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n + 1, f => if f n then maskBelow n f ||| (1 <<< n) else maskBelow n f

/-- The bits of a mask. -/
theorem testBit_maskBelow (n : ℕ) (f : ℕ → Bool) (i : ℕ) :
    (maskBelow n f).testBit i = (decide (i < n) && f i) := by
  induction n with
  | zero => simp [maskBelow]
  | succ n ih =>
    by_cases hi : i = n
    · subst hi
      cases h : f i <;> simp [maskBelow, ih, h, Nat.testBit_or, Nat.one_shiftLeft]
    · have e : decide (i < n + 1) = decide (i < n) := decide_eq_decide.mpr (by omega)
      cases hf : f n <;>
        simp [maskBelow, hf, ih, e, Nat.testBit_or, Nat.one_shiftLeft, Ne.symm hi]

/-- The pass over all masks reaches every mask. -/
theorem presPasses_maskBelow (f : ℕ → Bool) : presPasses (maskBelow 12 f) = true := by
  suffices key : ∀ k n, k + n = 12 → allPass k n (maskBelow n f) = true →
      presPasses (maskBelow 12 f) = true from key 12 0 rfl table_eq_true
  intro k
  induction k with
  | zero =>
    intro n hn h
    obtain rfl : n = 12 := by omega
    exact h
  | succ k ih =>
    intro n hn h
    refine ih (n + 1) (by omega) ?_
    simp only [allPass, Bool.and_eq_true] at h
    cases hf : f n <;> simp only [maskBelow, hf, Bool.false_eq_true, if_false, if_true]
    exacts [h.1, h.2]

/-- The low bits are all true. -/
theorem testBit_allBits (n j : ℕ) : (allBits n).testBit j = decide (j < 2 ^ n) :=
  Nat.testBit_two_pow_sub_one _ _

/-- The truth table of a digit. -/
theorem testBit_column {n i : ℕ} (hi : i < n) {j : ℕ} (hj : j < 2 ^ n) :
    (column n i).testBit j = j.testBit i := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    by_cases h : i = n
    · subst h
      simp only [column, beq_self_eq_true, if_true, Nat.testBit_shiftLeft, testBit_allBits]
      by_cases hge : 2 ^ i ≤ j
      · have : j.testBit i = true := by
          rw [show j = 2 ^ i + (j - 2 ^ i) by omega, Nat.testBit_two_pow_add_eq,
            Nat.testBit_lt_two_pow (by omega)]
          rfl
        simp [this, hge]
        omega
      · simp [hge, Nat.testBit_lt_two_pow (Nat.lt_of_not_le hge)]
    · have hin : i < n := by omega
      simp only [column, beq_iff_eq, h, if_false, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hge : 2 ^ n ≤ j
      · have hhigh : (column n i).testBit j = false := Nat.testBit_lt_two_pow
          (lt_of_lt_of_le (column_lt n i) (Nat.pow_le_pow_right two_pos hge))
        have hb : (j - 2 ^ n).testBit i = j.testBit i := by
          conv_rhs => rw [show j = 2 ^ n + (j - 2 ^ n) by omega]
          exact (Nat.testBit_two_pow_add_gt hin _).symm
        simp [hhigh, ih hin (show j - 2 ^ n < 2 ^ n by omega), hb, hge]
      · simp [ih hin (Nat.lt_of_not_le hge), hge]
where
  column_lt : ∀ n i, column n i < 2 ^ 2 ^ n := by
    intro n
    induction n with
    | zero => intro i; simp [column]
    | succ n ih =>
      intro i
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      have hsh : ∀ x, x < 2 ^ 2 ^ n → x <<< 2 ^ n < 2 ^ 2 ^ (n + 1) := fun x hx => by
        rw [hpow, pow_add, Nat.shiftLeft_eq]
        exact Nat.mul_lt_mul_of_pos_right hx (by positivity)
      simp only [column]
      split_ifs
      · exact hsh _ (by simp [allBits])
      · exact Nat.or_lt_two_pow ((ih i).trans_le (Nat.pow_le_pow_right two_pos
          (Nat.pow_le_pow_right two_pos n.le_succ))) (hsh _ (ih i))

/-- The operations on truth values. -/
def boolOps : Ops Bool := ⟨(· && ·), (· != ·), true⟩

/-- A truth table read at one state. -/
structure IsReading {α : Type} (A : Ops α) (h : α → Bool) : Prop where
  /-- Conjunctions are read as conjunctions. -/
  both : ∀ a b, h (A.both a b) = boolOps.both (h a) (h b)
  /-- Exclusive disjunctions are read as such. -/
  differ : ∀ a b, h (A.differ a b) = boolOps.differ (h a) (h b)
  /-- Truth is read as truth. -/
  full : h A.full = boolOps.full

namespace IsReading

variable {α : Type} {A : Ops α} {h : α → Bool} (hh : IsReading A h)
include hh

/-- The value of a formula read at one state is its value there. -/
theorem starValue (pres : ℕ) (u : ℕ → α) :
    h (A.starValue pres u) = boolOps.starValue pres (h ∘ u) := by
  have bot : h A.bot = boolOps.bot := by simp only [Ops.bot, hh.differ, hh.full]
  have neg : ∀ a, h (A.neg a) = boolOps.neg (h a) := fun a => by
    simp only [Ops.neg, hh.differ, hh.full]
  have either : ∀ a b, h (A.either a b) = boolOps.either (h a) (h b) := fun a b => by
    simp only [Ops.either, hh.differ, hh.both]
  have same : ∀ a b, h (A.same a b) = boolOps.same (h a) (h b) := fun a b => by
    simp only [Ops.same, neg, hh.differ]
  have every : ∀ l, h (A.every l) = boolOps.every (l.map h) := fun l => by
    induction l with
    | nil => exact hh.full
    | cons a l ih => simp only [Ops.every, List.map_cons, hh.both, ih]
  have some' : ∀ l, h (A.some' l) = boolOps.some' (l.map h) := fun l => by
    induction l with
    | nil => exact bot
    | cons a l ih => simp only [Ops.some', List.map_cons, either, ih]
  have tally : ∀ l, h (A.tally l).1 = (boolOps.tally (l.map h)).1 ∧
      h (A.tally l).2 = (boolOps.tally (l.map h)).2 := fun l => by
    induction l with
    | nil => exact ⟨bot, bot⟩
    | cons a l ih => simp only [Ops.tally, List.map_cons, hh.differ, hh.both, ih, and_self]
  have upTo : ∀ l, h (A.upToTwo l).1 = (boolOps.upToTwo (l.map h)).1 ∧
      h (A.upToTwo l).2.1 = (boolOps.upToTwo (l.map h)).2.1 ∧
      h (A.upToTwo l).2.2 = (boolOps.upToTwo (l.map h)).2.2 := fun l => by
    induction l with
    | nil => exact ⟨hh.full, bot, bot⟩
    | cons a l ih => simp only [Ops.upToTwo, List.map_cons, either, neg, hh.both, ih, and_self]
  have turn : ∀ e, h (A.turnValue u e) = boolOps.turnValue (h ∘ u) e := fun e => by
    simp only [Ops.turnValue]
    split_ifs <;> simp only [neg, Function.comp_apply]
  have valid : ∀ r, h (A.validValue pres u r) = boolOps.validValue pres (h ∘ u) r := fun r => by
    simp only [Ops.validValue]
    split <;> simp only [neg, hh.both, same, turn, hh.full]
  have curve : ∀ r, h (A.curveValue pres u r) = boolOps.curveValue pres (h ∘ u) r := fun r => by
    simp only [Ops.curveValue]
    split <;> simp only [same, turn, bot]
  have corners : ∀ R r, (A.cornerValues pres u R r).map h = boolOps.cornerValues pres (h ∘ u) R r := by
    intro R ⟨a, b, c, d⟩
    simp only [Ops.cornerValues, List.map_cons, List.map_nil, Ops.cornerValue, apply_ite h, same,
      turn, bot]
  have one : ∀ R, h (A.oneValue pres u R) = boolOps.oneValue pres (h ∘ u) R := fun R => by
    simp only [Ops.oneValue, Ops.shownValue, hh.differ, some', List.map_flatMap, apply_ite (List.map h),
      List.map_append, List.map_cons, List.map_nil, apply_ite h, neg, Function.comp_apply]
  have four : ∀ R k, h (A.fourValue pres u R k) = boolOps.fourValue pres (h ∘ u) R k := fun R k => by
    simp only [Ops.fourValue, hh.both, neg, same, tally, List.map_flatMap, corners, apply_ite h,
      hh.full, bot]
  have free : ∀ s, h (A.freeValue pres u s) = boolOps.freeValue pres (h ∘ u) s := fun s => by
    simp only [Ops.freeValue, apply_ite h, hh.both, every, one, bot, List.map_map,
      Function.comp_def, neg]
  simp only [Ops.starValue, either, neg, hh.both, upTo, every, some', List.map_map,
    Function.comp_def, valid, curve, four, free, one]

end IsReading

/-- Reading a truth table at a state below `2 ^ 12`. -/
theorem isReading_tableOps {j : ℕ} (hj : j < 2 ^ 12) : IsReading tableOps fun a => a.testBit j :=
  ⟨fun a b => Nat.testBit_and a b j, fun a b => by
    rw [show tableOps.differ a b = a ^^^ b from rfl, Nat.testBit_xor]
    cases a.testBit j <;> cases b.testBit j <;> rfl,
    by simp only [tableOps, testBit_allBits, hj, decide_true]; rfl⟩

/-- A set of octants is closed under the absent squares. -/
def IsClosedUnder (pres R : ℕ) : Prop :=
  ∀ s ∈ sides, pres.testBit s.1 = false → R.testBit s.2.1 = R.testBit s.2.2

/-- One step of a sweep. -/
def sweepStep (pres R : ℕ) (s : ℕ × ℕ × ℕ) : ℕ :=
  if !pres.testBit s.1 && (R.testBit s.2.1 || R.testBit s.2.2) then
    R ||| (1 <<< s.2.1) ||| (1 <<< s.2.2) else R

/-- A sweep only adds octants. -/
theorem testBit_foldl_sweepStep {pres : ℕ} (l : List (ℕ × ℕ × ℕ)) {R i : ℕ}
    (h : R.testBit i = true) : (l.foldl (sweepStep pres) R).testBit i = true := by
  induction l generalizing R with
  | nil => exact h
  | cons s l ih =>
    refine ih ?_
    unfold sweepStep
    split_ifs <;> simp [Nat.testBit_or, h]

/-- A sweep joins the sides of an absent square. -/
theorem foldl_sweepStep_join {pres : ℕ} (l : List (ℕ × ℕ × ℕ)) {R : ℕ} {s : ℕ × ℕ × ℕ}
    (hs : s ∈ l) (hp : pres.testBit s.1 = false) (h : R.testBit s.2.1 = true ∨ R.testBit s.2.2 = true) :
    (l.foldl (sweepStep pres) R).testBit s.2.1 = true ∧
      (l.foldl (sweepStep pres) R).testBit s.2.2 = true := by
  induction l generalizing R with
  | nil => simp at hs
  | cons t l ih =>
    rcases List.mem_cons.1 hs with rfl | hs
    · have hstep : (sweepStep pres R s).testBit s.2.1 = true ∧
          (sweepStep pres R s).testBit s.2.2 = true := by
        unfold sweepStep
        rw [if_pos (by simpa [hp] using h)]
        simp [Nat.testBit_or, Nat.one_shiftLeft]
      exact ⟨testBit_foldl_sweepStep l hstep.1, testBit_foldl_sweepStep l hstep.2⟩
    · exact ih hs (h.imp (testBit_foldl_sweepStep [t]) (testBit_foldl_sweepStep [t]))

/-- A fixed point of the sweep is closed. -/
theorem isClosedUnder_of_sweep_eq {pres R : ℕ} (h : sweep pres R = R) :
    IsClosedUnder pres R := by
  intro s hs hp
  have key : ∀ hor : R.testBit s.2.1 = true ∨ R.testBit s.2.2 = true,
      R.testBit s.2.1 = R.testBit s.2.2 := fun hor => by
    obtain ⟨h₁, h₂⟩ := foldl_sweepStep_join (pres := pres) sides hs hp hor
    rw [show sides.foldl (sweepStep pres) R = R from h] at h₁ h₂
    rw [h₁, h₂]
  cases h₁ : R.testBit s.2.1 <;> cases h₂ : R.testBit s.2.2 <;> first | rfl | simp [h₁, h₂] at key

/-- A sweep stays in a closed set. -/
theorem testBit_sweep_of_subset {pres R C : ℕ} (hC : IsClosedUnder pres C)
    (h : ∀ i, R.testBit i = true → C.testBit i = true) :
    ∀ i, (sweep pres R).testBit i = true → C.testBit i = true := by
  suffices ∀ l : List (ℕ × ℕ × ℕ), (∀ s ∈ l, s ∈ sides) → ∀ R : ℕ,
      (∀ i, R.testBit i = true → C.testBit i = true) →
        ∀ i, (l.foldl (sweepStep pres) R).testBit i = true → C.testBit i = true from
    this sides (fun _ h => h) R h
  intro l
  induction l with
  | nil => exact fun _ R h => h
  | cons s l ih =>
    intro hl R h
    refine ih (fun t ht => hl t (List.mem_cons_of_mem _ ht)) _ fun i hi => ?_
    unfold sweepStep at hi
    split_ifs at hi with hc
    swap
    · exact h i hi
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hc
    have hboth : C.testBit s.2.1 = true ∧ C.testBit s.2.2 = true := by
      have e := hC s (hl s (List.mem_cons_self ..)) hc.1
      rcases hc.2 with hR | hR
      · exact ⟨h _ hR, e ▸ h _ hR⟩
      · exact ⟨e.symm ▸ h _ hR, h _ hR⟩
    simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at hi
    rcases hi with (hi | hi) | hi
    · exact h i hi
    · exact hi ▸ hboth.1
    · exact hi ▸ hboth.2

/-- The sector of an octant is in every closed set with it. -/
theorem testBit_sector_of_subset {pres C o : ℕ} (hC : IsClosedUnder pres C)
    (ho : C.testBit o = true) : ∀ i, (sector pres o).testBit i = true → C.testBit i = true :=
  testBit_sweep_of_subset hC <| testBit_sweep_of_subset hC <| testBit_sweep_of_subset hC <|
    testBit_sweep_of_subset hC fun i hi => by
      simp only [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at hi
      exact hi ▸ ho

/-- An octant is in its sector. -/
theorem testBit_sector_self (pres o : ℕ) : (sector pres o).testBit o = true := by
  unfold sector sweep
  exact testBit_foldl_sweepStep _ <| testBit_foldl_sweepStep _ <| testBit_foldl_sweepStep _ <|
    testBit_foldl_sweepStep _ (by simp [Nat.one_shiftLeft])

/-- One or zero in a union of disjoint sets. -/
theorem countIn_union {b : Bool} {C R R' : ℕ} (hu : ∀ i, C.testBit i = (R.testBit i || R'.testBit i))
    (hd : ∀ i, R.testBit i = true → R'.testBit i = false) (o : ℕ) :
    countIn b C o = countIn b R o + countIn b R' o := by
  unfold countIn
  cases b <;> cases h : R.testBit o <;> simp [hu o, h, hd o]

/-- A sum over a list of pointwise sums. -/
theorem sum_map_add {α : Type*} (l : List α) (f g : α → ℕ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Sides add over disjoint sets. -/
theorem sidesIn_union {C R R' : ℕ} (hu : ∀ i, C.testBit i = (R.testBit i || R'.testBit i))
    (hd : ∀ i, R.testBit i = true → R'.testBit i = false) (s : ℕ × ℕ × ℕ) :
    sidesIn C s = sidesIn R s + sidesIn R' s := by
  simp only [sidesIn, countIn_union hu hd]
  ring

/-- Digits beyond the states have empty truth tables. -/
theorem column_eq_zero {n i : ℕ} (h : n ≤ i) : column n i = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [column, show i ≠ n by omega, ih (by omega)]

/-- The number of mixed corners of a set and its fixed part: its weight. -/
def weight (pres : ℕ) (u : ℕ → Bool) (R : ℕ) : ℕ :=
  (rounds.flatMap (boolOps.cornerValues pres u R)).countP id + fixedPart pres R

/-- The number of edges of the curve. -/
def curveEdges (pres : ℕ) (u : ℕ → Bool) : ℕ :=
  (rounds.map (boolOps.curveValue pres u)).countP id

/-- A conjunction of truth values. -/
theorem every_eq_true {l : List Bool} : boolOps.every l = true ↔ ∀ b ∈ l, b = true := by
  induction l with
  | nil => simp [Ops.every, boolOps]
  | cons a l ih => simp [Ops.every, boolOps] at ih ⊢; simp [ih]

/-- A disjunction of truth values. -/
theorem some'_eq_true {l : List Bool} : boolOps.some' l = true ↔ ∃ b ∈ l, b = true := by
  induction l with
  | nil => simp [Ops.some', Ops.bot, boolOps]
  | cons a l ih =>
    simp only [Ops.some', Ops.either, boolOps, List.mem_cons, exists_eq_or_imp] at ih ⊢
    cases a <;> simp [ih]

/-- A tally of truth values is the count modulo four. -/
theorem tally_eq (l : List Bool) :
    boolOps.tally l = (decide (l.countP id % 2 = 1), decide (l.countP id / 2 % 2 = 1)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [Ops.tally, ih]
    simp only [boolOps, List.countP_cons, id_eq]
    cases a <;> rcases Nat.mod_two_eq_zero_or_one (l.countP id) with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one (l.countP id / 2) with h' | h' <;>
      simp [h, h'] <;> omega

/-- A count up to two. -/
theorem upToTwo_eq (l : List Bool) : boolOps.upToTwo l =
    (decide (l.countP id = 0), decide (l.countP id = 1), decide (l.countP id = 2)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [Ops.upToTwo, ih]
    simp only [Ops.either, Ops.neg, boolOps, List.countP_cons, id_eq]
    cases a <;> rcases Nat.lt_or_ge (l.countP id) 3 with h | h
    all_goals first
      | (interval_cases hl : l.countP id <;> simp)
      | (simp [show l.countP id ≠ 0 by omega, show l.countP id ≠ 1 by omega,
          show l.countP id ≠ 2 by omega])

/-- Twice the extra and the mixed corners vanish modulo four when the check says so. -/
theorem fourValue_mod_four {pres R k : ℕ} {u : ℕ → Bool} (hk : k % 2 = 0)
    (h : boolOps.fourValue pres u R k = true) :
    ((rounds.flatMap (boolOps.cornerValues pres u R)).countP id + k) % 4 = 0 := by
  simp only [Ops.fourValue, Ops.same, Ops.neg, Ops.bot, tally_eq] at h
  generalize ((rounds.flatMap (boolOps.cornerValues pres u R)).countP id) = m at h ⊢
  simp only [boolOps] at h
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
    by_cases hk4 : k % 4 = 0 <;> simp [hm, hk4] at h <;> omega

/-- Weights add over disjoint sets. -/
theorem weight_union' {pres C R R' : ℕ} {u : ℕ → Bool}
    (hu : ∀ i, C.testBit i = (R.testBit i || R'.testBit i))
    (hd : ∀ i, R.testBit i = true → R'.testBit i = false) :
    weight pres u C = weight pres u R + weight pres u R' := by
  have hc : ∀ a b c d, (if boolOps.cornerValue pres u C a b c d = true then 1 else 0 : ℕ) =
      (if boolOps.cornerValue pres u R a b c d = true then 1 else 0) +
        if boolOps.cornerValue pres u R' a b c d = true then 1 else 0 := fun a b c d => by
    simp only [Ops.cornerValue, hu a.2.2]
    rcases (Bool.eq_false_or_eq_true (R.testBit a.2.2)).symm with hR | hR
    · simp [hR, Ops.bot, boolOps]
    · simp [hR, hd _ hR, Ops.bot, boolOps]
  have hf : fixedPart pres C = fixedPart pres R + fixedPart pres R' := by
    simp only [fixedPart, countIn_union hu hd]
    rw [show countIn true C = fun o => countIn true R o + countIn true R' o from
      funext fun o => countIn_union hu hd o, sum_map_add, sum_map_add, sum_map_add]
    ring
  have hl : ∀ l : List Round, (l.flatMap (boolOps.cornerValues pres u C)).countP id =
      (l.flatMap (boolOps.cornerValues pres u R)).countP id +
        (l.flatMap (boolOps.cornerValues pres u R')).countP id := fun l => by
    induction l with
    | nil => rfl
    | cons r l ih =>
      obtain ⟨a, b, c, d⟩ := r
      simp only [List.flatMap_cons, List.countP_append, ih, Ops.cornerValues, List.countP_cons,
        List.countP_nil, id_eq, zero_add, hc]
      ring
  simp only [weight, hl, hf]
  ring

/-- One state of the table. -/
theorem starValue_of_hasValence (f g : ℕ → Bool) (hval : hasValence (maskBelow 12 f) = true) :
    ((∀ o < 8, IsClosedUnder (maskBelow 12 f) (sector (maskBelow 12 f) o)) ∧
      (maskBelow 12 f = 0 → ∀ o ∈ leastOctants (maskBelow 12 f),
        fixedPart (maskBelow 12 f) (sector (maskBelow 12 f) o) % 4 = 0)) ∧
      boolOps.starValue (maskBelow 12 f) (maskBelow 12 g).testBit = true := by
  have hjlt : maskBelow 12 g < 2 ^ 12 := Nat.lt_pow_two_of_testBit _ fun i hi => by
    simp [testBit_maskBelow, show ¬i < 12 by omega]
  have hpass := presPasses_maskBelow f
  rw [presPasses, hval, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hpass
  obtain ⟨hsec, htable⟩ := hpass
  rw [Bool.and_eq_true, Bool.or_eq_true] at hsec
  refine ⟨⟨fun o ho => isClosedUnder_of_sweep_eq
    (eq_of_beq (List.all_eq_true.1 hsec.1 o (List.mem_range.2 ho))), fun hp o ho => ?_⟩, ?_⟩
  · exact eq_of_beq (List.all_eq_true.1 (hsec.2.resolve_left fun hn => by simp [hp] at hn) o ho)
  · have e := congrArg (fun a => Nat.testBit a (maskBelow 12 g)) (eq_of_beq htable)
    rw [testBit_allBits, decide_eq_true hjlt, (isReading_tableOps hjlt).starValue] at e
    rwa [show (fun a => a.testBit (maskBelow 12 g)) ∘ column 12 = (maskBelow 12 g).testBit from
      funext fun i => by
        rcases Nat.lt_or_ge i 12 with hi | hi
        · exact testBit_column hi hjlt
        · simp [column_eq_zero hi, testBit_maskBelow, show ¬i < 12 by omega]] at e

/-- What a passing state says on the curve and off it. -/
theorem cases_of_starValue {pres : ℕ} {u : ℕ → Bool} (h : boolOps.starValue pres u = true)
    (hv : ∀ r ∈ rounds, boolOps.validValue pres u r = true) :
    (curveEdges pres u = 2 →
      boolOps.some' ((leastOctants pres).map fun o => boolOps.oneValue pres u (sector pres o)) = true ∨
      boolOps.every ((leastOctants pres).map fun o =>
        boolOps.fourValue pres u (sector pres o) (fixedPart pres (sector pres o))) = true) ∧
      (curveEdges pres u = 0 → boolOps.every (sides.map fun s =>
        boolOps.either (boolOps.neg (boolOps.freeValue pres u s))
          (boolOps.every ((leastOctants pres).map fun o => boolOps.fourValue pres u (sector pres o)
            (fixedPart pres (sector pres o) + 2 * sidesIn (sector pres o) s)))) = true) := by
  have hvalid : boolOps.every (rounds.map (boolOps.validValue pres u)) = true := by
    rw [every_eq_true]
    simpa using hv
  unfold Ops.starValue at h
  simp only [upToTwo_eq, hvalid] at h
  have key : ∀ a b c d e : Bool, boolOps.either (boolOps.neg true) (boolOps.both
      (boolOps.either (boolOps.neg a) (boolOps.either b c))
      (boolOps.either (boolOps.neg d) e)) = true →
        (a = true → b = true ∨ c = true) ∧ (d = true → e = true) := by
    decide
  obtain ⟨h2, h0⟩ := key _ _ _ _ _ h
  exact ⟨fun hc => h2 (decide_eq_true hc), fun hc => h0 (decide_eq_true hc)⟩

/-- **The weight of a closed set of octants.**  In a valid star it is zero modulo four when the
star is empty or when it is on two edges of the curve and no sector sees one sign; off the curve
it is so with twice the sides of a free square in the set. -/
theorem weight_mod_four (f g : ℕ → Bool) (hval : hasValence (maskBelow 12 f) = true)
    (hv : ∀ r ∈ rounds,
      boolOps.validValue (maskBelow 12 f) (maskBelow 12 g).testBit r = true) {h : ℕ → Bool}
    (hC : IsClosedUnder (maskBelow 12 f) (maskBelow 8 h)) :
    let pres := maskBelow 12 f
    let u := (maskBelow 12 g).testBit
    let C := maskBelow 8 h
    (pres = 0 → weight pres u C % 4 = 0) ∧
      (curveEdges pres u = 2 → (∀ o < 8, boolOps.oneValue pres u (sector pres o) = false) →
        weight pres u C % 4 = 0) ∧
      (curveEdges pres u = 0 → ∀ s ∈ sides, boolOps.freeValue pres u s = true →
        (weight pres u C + 2 * sidesIn C s) % 4 = 0) := by
  intro pres u C
  obtain ⟨hsec, hstar⟩ := starValue_of_hasValence f g hval
  obtain ⟨hS2, hS0⟩ := cases_of_starValue hstar hv
  have hfix : ∀ R, fixedPart pres R % 2 = 0 := fun R => by simp [fixedPart]
  suffices key : ∀ Φ : ℕ → ℕ, Φ 0 % 4 = 0 →
      (∀ C R R', (∀ i, C.testBit i = (R.testBit i || R'.testBit i)) →
        (∀ i, R.testBit i = true → R'.testBit i = false) → Φ C = Φ R + Φ R') →
      (∀ o ∈ leastOctants pres, Φ (sector pres o) % 4 = 0) → Φ C % 4 = 0 by
    have hw0 : weight pres u 0 = 0 := by
      have := weight_union' (pres := pres) (u := u) (C := 0) (R := 0) (R' := 0)
        (fun i => by simp) fun i h => by simp at h
      omega
    have hs0 : ∀ s, sidesIn 0 s = 0 := fun s => by simp [sidesIn, countIn]
    refine ⟨fun hp => key _ (by simp [hw0]) (fun _ _ _ hu hd => weight_union' hu hd) fun o ho => ?_,
      fun hc h1 => key _ (by simp [hw0]) (fun _ _ _ hu hd => weight_union' hu hd) fun o ho => ?_,
      fun hc s hs hfree => key (fun R => weight pres u R + 2 * sidesIn R s) (by simp [hw0, hs0 s])
        (fun _ _ _ hu hd => by rw [weight_union' hu hd, sidesIn_union hu hd]; ring) fun o ho => ?_⟩
    · have h4 := hsec.2 hp o ho
      have hz : (rounds.flatMap (boolOps.cornerValues pres u (sector pres o))).countP id = 0 := by
        refine List.countP_eq_zero.2 fun b hb => ?_
        simp only [List.mem_flatMap] at hb
        obtain ⟨⟨a₁, a₂, a₃, a₄⟩, -, hb⟩ := hb
        simp [Ops.cornerValues, Ops.cornerValue, hp, Ops.bot, boolOps] at hb
        simp [hb]
      simpa [weight, hz] using h4
    · have h2 := (hS2 hc).resolve_left fun hsome => by
        obtain ⟨b, hb, rfl⟩ := some'_eq_true.1 hsome
        obtain ⟨o', ho', e⟩ := List.mem_map.1 hb
        exact Bool.false_ne_true ((h1 o' (List.mem_range.1 (List.mem_filter.1 ho').1)).symm.trans e)
      exact fourValue_mod_four (hfix _) (every_eq_true.1 h2 _ (List.mem_map.2 ⟨o, ho, rfl⟩))
    · have h0 := every_eq_true.1 (hS0 hc) _
        (List.mem_map.2 ⟨s, hs, rfl⟩)
      have himp : ∀ a b, boolOps.either (boolOps.neg a) b = true → a = true → b = true := by decide
      have h4 := every_eq_true.1 (himp _ _ h0 hfree) _ (List.mem_map.2 ⟨o, ho, rfl⟩)
      rw [weight, add_assoc]
      exact fourValue_mod_four (by have := hfix (sector pres o); omega) h4
  intro Φ h0 hadd hΦ
  suffices main : ∀ m, ∀ h : ℕ → Bool, (List.range 8).countP h ≤ m →
      IsClosedUnder pres (maskBelow 8 h) → Φ (maskBelow 8 h) % 4 = 0 from main _ h le_rfl hC
  intro m
  induction m with
  | zero =>
    intro h hm _
    have e : maskBelow 8 h = 0 := Nat.eq_of_testBit_eq fun i => by
      by_cases hi : i < 8
      · have := List.countP_eq_zero.1 (Nat.le_zero.1 hm) i (List.mem_range.2 hi)
        simp [testBit_maskBelow, hi, this]
      · simp [testBit_maskBelow, hi]
    rw [e, h0]
  | succ m ih =>
    intro h hm hcl
    by_cases hex : ∃ o, o < 8 ∧ h o = true
    swap
    · push Not at hex
      exact ih h ((List.countP_eq_zero.2 fun i hi => by simp [hex i (List.mem_range.1 hi)]).le.trans
        (Nat.zero_le _)) hcl
    obtain ⟨o, ⟨ho, hho⟩, hmin⟩ : ∃ o, (o < 8 ∧ h o = true) ∧ ∀ i < o, h i = false :=
      ⟨Nat.find hex, Nat.find_spec hex, fun i hi => by
        have := Nat.find_min hex hi
        have := (Nat.find_spec hex).1
        cases hh : h i
        · rfl
        · exact absurd ⟨by omega, hh⟩ (Nat.find_min hex hi)⟩
    set R := sector pres o with hR
    have hsub := testBit_sector_of_subset hcl (o := o) (by simp [testBit_maskBelow, ho, hho])
    have hlow : R % 2 ^ o = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
      by_cases hi : i < o
      · cases hb : R.testBit i
        · simp
        · have := hsub i hb
          simp [testBit_maskBelow, hmin i hi] at this
      · simp [hi]
    have hmem : o ∈ leastOctants pres :=
      List.mem_filter.2 ⟨List.mem_range.2 ho, by simpa using hlow⟩
    have hclosed := hsec.1 o ho
    set h' : ℕ → Bool := fun i => h i && !R.testBit i
    have hu : ∀ i, (maskBelow 8 h).testBit i = (R.testBit i || (maskBelow 8 h').testBit i) := fun i => by
      cases hb : R.testBit i
      · simp [testBit_maskBelow, h', hb]
      · simp [hsub i hb]
    have hd : ∀ i, R.testBit i = true → (maskBelow 8 h').testBit i = false := fun i hi => by
      simp [testBit_maskBelow, h', hi]
    have hlt : (List.range 8).countP h' < (List.range 8).countP h := by
      have hR' : R.testBit o = true := testBit_sector_self pres o
      have h₁ : (List.range 8).countP h' + (List.range 8).countP (fun i => h i && R.testBit i) =
          (List.range 8).countP h := by
        simp only [h']
        induction (List.range 8) with
        | nil => rfl
        | cons a l ih => cases ha : h a <;> cases hb : R.testBit a <;>
            simp [ha, hb] <;> omega
      have h₂ : 0 < (List.range 8).countP (fun i => h i && R.testBit i) :=
        List.countP_pos_iff.2 ⟨o, List.mem_range.2 ho, by simp [hho, hR']⟩
      omega
    have hcl' : IsClosedUnder pres (maskBelow 8 h') := fun s hs hp => by
      have e₁ := hcl s hs hp
      have e₂ := hclosed s hs hp
      rw [hu, hu] at e₁
      cases hb : R.testBit s.2.1
      · simpa [hb, show R.testBit s.2.2 = false from e₂ ▸ hb] using e₁
      · rw [hd _ hb, hd _ (e₂ ▸ hb)]
    rw [hadd _ _ _ hu hd, Nat.add_mod, hΦ o hmem, ih h' (by omega) hcl']

end FurtherTheory.GrigsbyNi.Star
