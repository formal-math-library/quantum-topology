/-
Lemmas only: the parity check on all stars, evaluated quickly.
-/
import Canon.Lemmas.FurtherTheory.GrigsbyNi.Star.QuickBasic

/-!
# All stars pass the parity check

The check is evaluated with the quick operations, one sixteenth of the masks at a time.

## Main results

* `FurtherTheory.GrigsbyNi.Star.table_eq_true`: the check, for every state.
-/

namespace FurtherTheory.GrigsbyNi.Star

namespace Quick

/-- The last two binary digits of the number of true entries. -/
noncomputable def tally' (l : List ℕ) : ℕ × ℕ :=
  List.rec (0, 0) (fun a _ ih => (Nat.xor a ih.1, Nat.xor (Nat.land a ih.1) ih.2)) l

/-- No true entry; exactly one; exactly two. -/
noncomputable def upTo (l : List ℕ) : ℕ × ℕ × ℕ :=
  List.rec (allBits 12, 0, 0) (fun a _ ih =>
    (Nat.land (flipAll a) ih.1,
      Nat.lor (Nat.land (flipAll a) ih.2.1) (Nat.land a ih.1),
      Nat.lor (Nat.land (flipAll a) ih.2.2) (Nat.land a ih.2.1))) l

/-- The present square after the first of four. -/
noncomputable def next' (pres : ℕ) (a b c d : ℕ × Bool × ℕ) : ℕ × Bool × ℕ :=
  pick (bit' pres b.1) b (pick (bit' pres c.1) c (pick (bit' pres d.1) d a))

/-- The mixed corner after the first square of four. -/
noncomputable def corner (pres R : ℕ) (a b c d : ℕ × Bool × ℕ) : ℕ :=
  pick (and' (bit' pres a.1) (bit' R a.2.2))
    (flipAll (Nat.xor (turn a) (turn (next' pres a b c d)))) 0

/-- The mixed corners that start in a set. -/
noncomputable def corners (pres R : ℕ) : List ℕ :=
  gather rounds fun r =>
    [corner pres R r.1 r.2.1 r.2.2.1 r.2.2.2, corner pres R r.2.1 r.2.2.1 r.2.2.2 r.1,
      corner pres R r.2.2.1 r.2.2.2 r.1 r.2.1, corner pres R r.2.2.2 r.1 r.2.1 r.2.2.1]

/-- One or zero. -/
noncomputable def count (b : Bool) (R o : ℕ) : ℕ := pick (and' b (bit' R o)) 1 0

/-- A sum over a list. -/
noncomputable def total {α : Type} (l : List α) (f : α → ℕ) : ℕ :=
  List.rec 0 (fun a _ ih => Nat.add (f a) ih) l

/-- Twice the octants, free squares and free edges of a set. -/
noncomputable def fixed' (pres R : ℕ) : ℕ :=
  Nat.mul 2 (Nat.add (Nat.add (total octants (count true R))
    (total sides fun s => count (not' (bit' pres s.1)) R s.2.1))
    (total rounds fun r => count (and' (and' (and' (not' (bit' pres r.1.1))
      (not' (bit' pres r.2.1.1))) (not' (bit' pres r.2.2.1.1))) (not' (bit' pres r.2.2.2.1)))
      R r.2.2.2.2.2))

/-- The mixed corners and an extra number are zero modulo four. -/
noncomputable def four (pres R extra : ℕ) : ℕ :=
  Nat.land (flipAll (tally' (corners pres R)).1)
    (flipAll (Nat.xor (tally' (corners pres R)).2
      (pick (Nat.beq (Nat.mod extra 4) 0) 0 (allBits 12))))

/-- The two sectors at a present square see one sign, and no others. -/
noncomputable def free (pres : ℕ) (s : ℕ × ℕ × ℕ) : ℕ :=
  pick (bit' pres s.1)
    (Nat.land (Nat.land (one pres (sector' pres s.2.1)) (one pres (sector' pres s.2.2)))
      (meet (keep octants fun o => and' (not' (bit' (sector' pres o) s.2.1))
        (not' (bit' (sector' pres o) s.2.2))) fun o => flipAll (one pres (sector' pres o)))) 0

/-- What is checked of one set of present squares, for all signs at once. -/
noncomputable def star (pres : ℕ) : ℕ :=
  Nat.lor (flipAll (meet rounds (valid pres)))
    (Nat.land
      (Nat.lor (flipAll (upTo (List.map (curve pres) rounds)).2.2)
        (Nat.lor (join (leasts pres) fun o => one pres (sector' pres o))
          (meet (leasts pres) fun o =>
            four pres (sector' pres o) (fixed' pres (sector' pres o)))))
      (Nat.lor (flipAll (upTo (List.map (curve pres) rounds)).1)
        (meet sides fun s => Nat.lor (flipAll (free pres s))
          (meet (leasts pres) fun o => four pres (sector' pres o)
            (Nat.add (fixed' pres (sector' pres o))
              (Nat.mul 2 (Nat.add (count true (sector' pres o) s.2.1)
                (count true (sector' pres o) s.2.2))))))))

/-- One set of present squares passes. -/
noncomputable def passes (pres : ℕ) : Bool :=
  or' (not' (valence pres))
    (and' (and' (all' octants fun o => Nat.beq (sweep' pres (sector' pres o)) (sector' pres o))
      (or' (not' (Nat.beq pres 0))
        (all' (leasts pres) fun o =>
          Nat.beq (Nat.mod (fixed' pres (sector' pres o)) 4) 0)))
      (Nat.beq (star pres) (allBits 12)))

/-- All masks that agree below `n` pass. -/
noncomputable def sweepMasks (k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ pres => passes pres)
    (fun _ ih n pres => and' (ih (n + 1) pres) (ih (n + 1) (Nat.lor pres (Nat.shiftLeft 1 n)))) k

theorem natAdd_eq : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl

theorem natMul_eq : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl

theorem natMod_eq : ∀ a b : ℕ, Nat.mod a b = a % b := fun _ _ => rfl

theorem total_eq {α : Type} (l : List α) (f : α → ℕ) : total l f = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (f a + ·) ih

theorem tally'_eq (l : List ℕ) : tally' l = tableOps.tally l := by
  induction l with
  | nil =>
    change ((0 : ℕ), (0 : ℕ)) = _
    rw [Ops.tally, zero_eq_bot]
  | cons a l ih =>
    change (Nat.xor a (tally' l).1, Nat.xor (Nat.land a (tally' l).1) (tally' l).2) = _
    simp only [ih, xor_eq, land_eq, Ops.tally]

theorem upTo_eq (l : List ℕ) : upTo l = tableOps.upToTwo l := by
  induction l with
  | nil =>
    change (allBits 12, (0 : ℕ), (0 : ℕ)) = _
    rw [Ops.upToTwo, zero_eq_bot, full_eq]
  | cons a l ih =>
    change (Nat.land (flipAll a) (upTo l).1,
      Nat.lor (Nat.land (flipAll a) (upTo l).2.1) (Nat.land a (upTo l).1),
      Nat.lor (Nat.land (flipAll a) (upTo l).2.2) (Nat.land a (upTo l).2.1)) = _
    simp only [ih, flipAll_eq, land_eq, lor_eq, Ops.upToTwo]

theorem count_eq (b : Bool) (R o : ℕ) : count b R o = countIn b R o := by
  simp only [count, countIn, pick_eq, and'_eq, bit'_eq]

theorem corners_eq (pres R : ℕ) :
    corners pres R = rounds.flatMap (tableOps.cornerValues pres (column 12) R) := by
  rw [corners, gather_eq]
  congr 1
  funext r
  obtain ⟨a, b, c, d⟩ := r
  simp only [corner, next', pick_eq, and'_eq, bit'_eq, turn_eq, flipAll_eq, xor_eq, zero_eq_bot,
    Ops.cornerValues, Ops.cornerValue, Ops.nextPresent, Ops.same]

theorem fixed'_eq (pres R : ℕ) : fixed' pres R = fixedPart pres R := by
  simp only [fixed', fixedPart, natMul_eq, natAdd_eq, total_eq, octants_eq, and'_eq, not'_eq,
    bit'_eq]
  simp only [funext fun o => count_eq true R o, count_eq]
  rfl

theorem four_eq (pres R extra : ℕ) :
    four pres R extra = tableOps.fourValue pres (column 12) R extra := by
  simp only [four, Ops.fourValue, pick_eq, natMod_eq, beq_eq, tally'_eq, corners_eq, flipAll_eq,
    xor_eq, land_eq, Ops.same, zero_eq_bot, full_eq]

theorem free_eq (pres : ℕ) (s : ℕ × ℕ × ℕ) :
    free pres s = tableOps.freeValue pres (column 12) s := by
  simp only [free, Ops.freeValue, pick_eq, bit'_eq, land_eq, one_eq, sector'_eq, meet_eq, keep_eq,
    and'_eq, not'_eq, octants_eq, flipAll_eq, zero_eq_bot]

theorem star_eq (pres : ℕ) : star pres = tableOps.starValue pres (column 12) := by
  simp only [star, Ops.starValue, meet_eq, join_eq, upTo_eq, flipAll_eq, land_eq, lor_eq, one_eq,
    four_eq, fixed'_eq, sector'_eq, leasts_eq, free_eq, natAdd_eq, natMul_eq, count_eq, sidesIn,
    funext (valid_eq pres), funext (curve_eq pres)]

theorem passes_eq (pres : ℕ) : passes pres = presPasses pres := by
  simp only [passes, presPasses, or'_eq, and'_eq, not'_eq, valence_eq, all'_eq, beq_eq, star_eq,
    fixed'_eq, sector'_eq, sweep'_eq, leasts_eq, octants_eq, natMod_eq, full_eq, bne]

theorem sweepMasks_eq (k n pres : ℕ) : sweepMasks k n pres = allPass k n pres := by
  induction k generalizing n pres with
  | zero => exact passes_eq pres
  | succ k ih =>
    change and' (sweepMasks k (n + 1) pres) (sweepMasks k (n + 1) (pres ||| 1 <<< n)) = _
    rw [ih, ih, and'_eq, allPass]

private theorem part0 : sweepMasks 8 4 0 = true := by decide +kernel
private theorem part1 : sweepMasks 8 4 1 = true := by decide +kernel
private theorem part2 : sweepMasks 8 4 2 = true := by decide +kernel
private theorem part3 : sweepMasks 8 4 3 = true := by decide +kernel
private theorem part4 : sweepMasks 8 4 4 = true := by decide +kernel
private theorem part5 : sweepMasks 8 4 5 = true := by decide +kernel
private theorem part6 : sweepMasks 8 4 6 = true := by decide +kernel
private theorem part7 : sweepMasks 8 4 7 = true := by decide +kernel
private theorem part8 : sweepMasks 8 4 8 = true := by decide +kernel
private theorem part9 : sweepMasks 8 4 9 = true := by decide +kernel
private theorem part10 : sweepMasks 8 4 10 = true := by decide +kernel
private theorem part11 : sweepMasks 8 4 11 = true := by decide +kernel
private theorem part12 : sweepMasks 8 4 12 = true := by decide +kernel
private theorem part13 : sweepMasks 8 4 13 = true := by decide +kernel
private theorem part14 : sweepMasks 8 4 14 = true := by decide +kernel
private theorem part15 : sweepMasks 8 4 15 = true := by decide +kernel

/-- A mask passes if both of its next extensions do. -/
theorem sweepMasks_succ (k n pres : ℕ) (h₀ : sweepMasks k (n + 1) pres = true)
    (h₁ : sweepMasks k (n + 1) (pres ||| 1 <<< n) = true) : sweepMasks (k + 1) n pres = true := by
  change and' (sweepMasks k (n + 1) pres) (sweepMasks k (n + 1) (pres ||| 1 <<< n)) = true
  rw [h₀, h₁]
  rfl

/-- All masks pass. -/
theorem sweepMasks_eq_true : sweepMasks 12 0 0 = true :=
  (sweepMasks_succ _ _ _ (sweepMasks_succ _ _ _ (sweepMasks_succ _ _ _ (sweepMasks_succ _ _ _ part0
    part8) (sweepMasks_succ _ _ _ part4 part12)) (sweepMasks_succ _ _ _ (sweepMasks_succ _ _ _ part2
    part10) (sweepMasks_succ _ _ _ part6 part14))) (sweepMasks_succ _ _ _ (sweepMasks_succ _ _ _
    (sweepMasks_succ _ _ _ part1 part9) (sweepMasks_succ _ _ _ part5 part13)) (sweepMasks_succ _ _ _
    (sweepMasks_succ _ _ _ part3 part11) (sweepMasks_succ _ _ _ part7 part15))))

end Quick

/-- Every state passes. -/
theorem table_eq_true : allPass 12 0 0 = true := by
  rw [← Quick.sweepMasks_eq]
  exact Quick.sweepMasks_eq_true

end FurtherTheory.GrigsbyNi.Star
