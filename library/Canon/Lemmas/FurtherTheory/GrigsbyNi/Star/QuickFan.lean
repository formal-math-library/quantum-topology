/-
Lemmas only: the check of fans on all stars, evaluated quickly.
-/
import Canon.Lemmas.FurtherTheory.GrigsbyNi.Star.FanDefs
import Canon.Lemmas.FurtherTheory.GrigsbyNi.Star.QuickBasic

/-!
# All stars pass the check of fans

The check is evaluated with the quick operations, one sixteenth of the masks at a time.

## Main results

* `FurtherTheory.GrigsbyNi.Star.fanTable_eq_true`: the check, for every state.
-/

namespace FurtherTheory.GrigsbyNi.Star

namespace Quick

/-- The entries of an edge, each with the one across it. -/
noncomputable def across (r : Round) : List ((ℕ × Bool × ℕ) × (ℕ × Bool × ℕ)) :=
  [(r.1, r.2.2.1), (r.2.1, r.2.2.2), (r.2.2.1, r.1), (r.2.2.2, r.2.1)]

/-- The squares out of the plane of the other two where three meet. -/
noncomputable def fins' (pres : ℕ) (r : Round) : List (ℕ × Bool × ℕ) :=
  pick (Nat.beq (present pres r).length 3)
    (List.map Prod.fst (keep (across r) fun e => and' (bit' pres e.1.1) (not' (bit' pres e.2.1)))) []

/-- Two truth values differ. -/
noncomputable def unlike (a b : Bool) : Bool := pick a (not' b) b

/-- The square is a face of the set of octants. -/
noncomputable def face (pres R i : ℕ) : Bool :=
  any' sides fun s => and' (Nat.beq s.1 i) (and' (bit' pres i) (unlike (bit' R s.2.1) (bit' R s.2.2)))

/-- No present square has both sides in the set. -/
noncomputable def apart (pres R : ℕ) : Bool :=
  all' sides fun s => not' (and' (and' (bit' pres s.1) (bit' R s.2.1)) (bit' R s.2.2))

/-- Both sides of the square are across faces of the set at the edge. -/
noncomputable def beyond (pres R : ℕ) (r : Round) (i : ℕ) : Bool :=
  all' sides fun s => or' (not' (Nat.beq s.1 i)) (all' [s.2.1, s.2.2] fun o =>
    any' (present pres r) fun e => any' sides fun s' => and' (Nat.beq s'.1 e.1)
      (or' (and' (bit' R s'.2.1) (bit' (sector' pres o) s'.2.2))
        (and' (bit' R s'.2.2) (bit' (sector' pres o) s'.2.1))))

/-- Every other square at the edge turns against the one. -/
noncomputable def lone (pres : ℕ) (r : Round) (e : ℕ × Bool × ℕ) : ℕ :=
  meet (keep (present pres r) fun f => not' (Nat.beq f.1 e.1)) fun f => Nat.xor (turn e) (turn f)

/-- The sign that a square shows to the set. -/
noncomputable def sign (R i : ℕ) : ℕ :=
  pick (any' sides fun s => and' (Nat.beq s.1 i) (bit' R s.2.1)) (col i) (flipAll (col i))

/-- The square is on the curve at the edge or gets a pass there from beyond the set. -/
noncomputable def entry (pres R i : ℕ) : ℕ :=
  join rounds fun r => pick (any' (present pres r) fun e => Nat.beq e.1 i)
    (Nat.lor (curve pres r) (join (keep (present pres r) fun e =>
      and' (and' (not' (Nat.beq e.1 i)) (not' (face pres R e.1))) (beyond pres R r e.1))
      (lone pres r))) 0

/-- The square gets a pass from a face of the set that has the value. -/
noncomputable def pass (pres R : ℕ) (F : ℕ → ℕ) (i : ℕ) : ℕ :=
  join rounds fun r => pick (any' (present pres r) fun e => Nat.beq e.1 i)
    (join (keep (present pres r) fun e => and' (not' (Nat.beq e.1 i)) (face pres R e.1)) fun e =>
      Nat.land (Nat.land (flipAll (Nat.xor (sign R e.1) (sign R i))) (lone pres r e)) (F e.1)) 0

/-- The square is fed within two steps. -/
noncomputable def fed (pres R i : ℕ) : ℕ :=
  Nat.lor (entry pres R i)
    (pass pres R (fun j => Nat.lor (entry pres R j) (pass pres R (entry pres R) j)) i)

/-- The premise of the check of fans. -/
noncomputable def premise (pres : ℕ) : ℕ :=
  Nat.land (meet rounds (valid pres)) (Nat.land
    (meet rounds fun r => meet (fins' pres r) fun e => Nat.land (flipAll (lone pres r e))
      (meet (keep rounds fun r' => any' (present pres r') fun f => Nat.beq f.1 e.1)
        fun r' => flipAll (curve pres r')))
    (Nat.land (Nat.lor
      (Nat.land (join rounds (curve pres))
        (meet (leasts pres) fun o => flipAll (one pres (sector' pres o))))
      (Nat.land (flipAll (join rounds (curve pres)))
        (join (keep sides fun s => bit' pres s.1) fun s =>
          Nat.land (one pres (sector' pres s.2.1)) (one pres (sector' pres s.2.2)))))
      (allBits 12)))

/-- The check of fans for all signs at once. -/
noncomputable def fan (pres : ℕ) : ℕ :=
  Nat.lor (flipAll (premise pres))
    (meet (keep (leasts pres) fun o => apart pres (sector' pres o)) fun o =>
      Nat.lor (one pres (sector' pres o))
        (meet (keep squares fun i => face pres (sector' pres o) i) fun i =>
          fed pres (sector' pres o) i))

/-- One set of present squares passes. -/
noncomputable def fanPass (pres : ℕ) : Bool :=
  or' (not' (valence pres)) (Nat.beq (fan pres) (allBits 12))

/-- All masks that agree below `n` pass. -/
noncomputable def fanMasks (k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ pres => fanPass pres)
    (fun _ ih n pres => and' (ih (n + 1) pres) (ih (n + 1) (Nat.lor pres (Nat.shiftLeft 1 n)))) k

theorem fins'_eq (pres : ℕ) (r : Round) : fins' pres r = fins pres r := by
  obtain ⟨a, b, c, d⟩ := r
  simp only [fins', across, fins, facing, pick_eq, present_eq, keep_eq, and'_eq, not'_eq, bit'_eq,
    beq_eq]

theorem unlike_eq (a b : Bool) : unlike a b = (a != b) := by cases a <;> cases b <;> rfl

theorem face_eq (pres R i : ℕ) : face pres R i = isFaceIn pres R i := by
  simp only [face, isFaceIn, any'_eq, and'_eq, beq_eq, bit'_eq, unlike_eq, Bool.and_assoc]

theorem apart_eq (pres R : ℕ) : apart pres R = isSeparated pres R := by
  simp only [apart, isSeparated, all'_eq, and'_eq, not'_eq, bit'_eq]

theorem beyond_eq (pres R : ℕ) (r : Round) (i : ℕ) : beyond pres R r i = isBeyond pres R r i := by
  simp only [beyond, isBeyond, all'_eq, any'_eq, or'_eq, and'_eq, not'_eq, bit'_eq, present_eq,
    beq_eq, sector'_eq, bne]

theorem lone_eq (pres : ℕ) (r : Round) (e : ℕ × Bool × ℕ) :
    lone pres r e = tableOps.loneValue pres (column 12) r e := by
  simp only [lone, Ops.loneValue, meet_eq, keep_eq, present_eq, not'_eq, beq_eq, xor_eq, turn_eq,
    bne]

theorem sign_eq (R i : ℕ) : sign R i = tableOps.signValue (column 12) R i := by
  simp only [sign, Ops.signValue, pick_eq, any'_eq, and'_eq, beq_eq, bit'_eq, col_eq, flipAll_eq]

theorem entry_eq (pres R : ℕ) : entry pres R = tableOps.entryValue pres (column 12) R := by
  funext i
  simp only [entry, Ops.entryValue, join_eq, pick_eq, any'_eq, present_eq, keep_eq, and'_eq,
    not'_eq, beq_eq, face_eq, beyond_eq, curve_eq, lor_eq, funext (lone_eq pres _), zero_eq_bot,
    bne]

theorem pass_eq (pres R : ℕ) (F : ℕ → ℕ) (i : ℕ) :
    pass pres R F i = tableOps.passValue pres (column 12) R F i := by
  simp only [pass, Ops.passValue, join_eq, pick_eq, any'_eq, present_eq, keep_eq, and'_eq, not'_eq,
    beq_eq, face_eq, land_eq, flipAll_eq, xor_eq, sign_eq, lone_eq, zero_eq_bot, Ops.same, bne]

theorem fed_eq (pres R : ℕ) : fed pres R = tableOps.fedValue pres (column 12) R := by
  funext i
  simp only [fed, Ops.fedValue, lor_eq, entry_eq, pass_eq]

theorem premise_eq (pres : ℕ) : premise pres = tableOps.fanPremise pres (column 12) := by
  simp only [premise, Ops.fanPremise, Ops.every, meet_eq, join_eq, fins'_eq, lone_eq, keep_eq,
    any'_eq, present_eq, beq_eq, bit'_eq, leasts_eq, sector'_eq, one_eq, land_eq, lor_eq,
    flipAll_eq, full_eq, funext (curve_eq pres), funext (valid_eq pres)]

theorem fan_eq (pres : ℕ) : fan pres = tableOps.fanValue pres (column 12) := by
  simp only [fan, Ops.fanValue, premise_eq, meet_eq, keep_eq, leasts_eq, sector'_eq, apart_eq,
    one_eq, squares_eq, face_eq, fed_eq, lor_eq, flipAll_eq]

theorem fanMasks_eq (k n pres : ℕ) : fanMasks k n pres = allFansPass k n pres := by
  induction k generalizing n pres with
  | zero =>
    change fanPass pres = fanPasses pres
    simp only [fanPass, fanPasses, or'_eq, not'_eq, valence_eq, fan_eq, beq_eq, full_eq]
  | succ k ih =>
    change and' (fanMasks k (n + 1) pres) (fanMasks k (n + 1) (pres ||| 1 <<< n)) = _
    rw [ih, ih, and'_eq, allFansPass]

private theorem part0 : fanMasks 8 4 0 = true := by decide +kernel
private theorem part1 : fanMasks 8 4 1 = true := by decide +kernel
private theorem part2 : fanMasks 8 4 2 = true := by decide +kernel
private theorem part3 : fanMasks 8 4 3 = true := by decide +kernel
private theorem part4 : fanMasks 8 4 4 = true := by decide +kernel
private theorem part5 : fanMasks 8 4 5 = true := by decide +kernel
private theorem part6 : fanMasks 8 4 6 = true := by decide +kernel
private theorem part7 : fanMasks 8 4 7 = true := by decide +kernel
private theorem part8 : fanMasks 8 4 8 = true := by decide +kernel
private theorem part9 : fanMasks 8 4 9 = true := by decide +kernel
private theorem part10 : fanMasks 8 4 10 = true := by decide +kernel
private theorem part11 : fanMasks 8 4 11 = true := by decide +kernel
private theorem part12 : fanMasks 8 4 12 = true := by decide +kernel
private theorem part13 : fanMasks 8 4 13 = true := by decide +kernel
private theorem part14 : fanMasks 8 4 14 = true := by decide +kernel
private theorem part15 : fanMasks 8 4 15 = true := by decide +kernel

/-- A mask passes if both of its next extensions do. -/
theorem fanMasks_succ (k n pres : ℕ) (h₀ : fanMasks k (n + 1) pres = true)
    (h₁ : fanMasks k (n + 1) (pres ||| 1 <<< n) = true) : fanMasks (k + 1) n pres = true := by
  change and' (fanMasks k (n + 1) pres) (fanMasks k (n + 1) (pres ||| 1 <<< n)) = true
  rw [h₀, h₁]
  rfl

/-- All masks pass. -/
theorem fanMasks_eq_true : fanMasks 12 0 0 = true :=
  (fanMasks_succ _ _ _ (fanMasks_succ _ _ _ (fanMasks_succ _ _ _ (fanMasks_succ _ _ _ part0 part8)
    (fanMasks_succ _ _ _ part4 part12)) (fanMasks_succ _ _ _ (fanMasks_succ _ _ _ part2 part10)
    (fanMasks_succ _ _ _ part6 part14))) (fanMasks_succ _ _ _ (fanMasks_succ _ _ _
    (fanMasks_succ _ _ _ part1 part9) (fanMasks_succ _ _ _ part5 part13)) (fanMasks_succ _ _ _
    (fanMasks_succ _ _ _ part3 part11) (fanMasks_succ _ _ _ part7 part15))))

end Quick

/-- Every state passes. -/
theorem fanTable_eq_true : allFansPass 12 0 0 = true := by
  rw [← Quick.fanMasks_eq]
  exact Quick.fanMasks_eq_true

end FurtherTheory.GrigsbyNi.Star
