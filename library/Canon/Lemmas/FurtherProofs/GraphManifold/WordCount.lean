/-
The linked pairs of two words, counted by their signs.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.LinkedClasses
import Canon.Lemmas.FurtherProofs.GraphManifold.WordPassages

/-!
# Signs of linked pairs

The pairing of two cyclic words counts their linked pairs: the squares in which they cross and the
runs of common letters that the one word enters and leaves on different sides of the other.  Each
linked pair has a sign, the signs add up to the intersection number of the classes of the words, and
a sign occurs exactly when the line of the first word passes over the line of the second with it.

## Main definitions

* `Words.line`: the line of a cyclic word.
* `Words.crossNumber`: the intersection number of the classes of two words.
* `Words.signCount`: the number of linked pairs with a given sign.

## Main results

* `Words.exists_count`: the linked pairs by signs.
-/

noncomputable section

namespace FurtherProofs.GraphManifold.Words

open BorderedFloer.CurvePairing BorderedFloer.CurveUniqueness BorderedFloer

variable {k k' : ℕ} (w : Fin (k + 1) → ZMod 4) (w' : Fin (k' + 1) → ZMod 4)

/-- The line of a cyclic word. -/
def line (n : ℤ) : ZMod 4 :=
  w (stepIdx k n)

/-- The intersection number of the classes of two words. -/
def crossNumber : ℤ :=
  (∑ i, stepY (w i)) * ∑ j, stepX (w' j) - (∑ i, stepX (w i)) * ∑ j, stepY (w' j)

/-- The sign of one way through a square with respect to another, doubled. -/
def pairSign (p p' q q' : ZMod 4) : ℤ :=
  turn (p + 2) p' q' - turn (p + 2) p' (q + 2)

/-- The sum of the signs is the intersection number. -/
theorem sum_pairSign :
    ∑ i, ∑ j, pairSign (w i) (w (i + 1)) (w' j) (w' (j + 1)) = 2 * crossNumber w w' := by
  have key : ∀ p p' q q' : ZMod 4, pairSign p p' q q' =
      (turn 0 p' q' + turn 0 q' (p + 2)) - (turn 0 p' (q + 2) + turn 0 (q + 2) (p + 2)) := by
    decide
  have key2 : ∀ p q : ZMod 4,
      (turn 0 p q + turn 0 q (p + 2)) - (turn 0 p (q + 2) + turn 0 (q + 2) (p + 2)) =
        2 * (stepY p * stepX q - stepX p * stepY q) := by decide
  have e1 : ∀ {n : ℕ} (f : Fin (n + 1) → ℤ), ∑ i, f (i + 1) = ∑ i, f i := fun f =>
    Equiv.sum_comp (Equiv.addRight 1) f
  simp only [key, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun i _ => e1 fun j => turn 0 (w (i + 1)) (w' j),
    Finset.sum_congr rfl fun i _ => e1 fun j => turn 0 (w' j) (w i + 2),
    e1 fun i => ∑ j, turn 0 (w i) (w' j), e1 fun i => ∑ j, turn 0 (w i) (w' j + 2)]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, key2]
  rw [crossNumber, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]

variable {r r' : ℕ} {w w'} (hw : IsReducedWord w) (hw' : IsReducedWord w')
  (Φ : GL (Fin r) (ZMod 2)) (Φ' : GL (Fin r') (ZMod 2))

/-- Where the second word goes from the letter `j` if it is read forwards (`true`) or backwards. -/
def onward (w' : Fin (k' + 1) → ZMod 4) (j : Fin (k' + 1)) (b : Bool) : ZMod 4 :=
  if b then w' (j + 1) else w' (j - 1) + 2

include hw' in
/-- The word does not turn back. -/
theorem onward_ne (j : Fin (k' + 1)) (b : Bool) : onward w' j b ≠ if b then w' j + 2 else w' j := by
  cases b
  · have h := hw' (j - 1)
    rw [sub_add_cancel] at h
    exact h.symm
  · exact hw' j

/-- The side beyond an end of a letter. -/
theorem side_across (j : Fin (k' + 1)) (b : Bool) :
    (wordSystem w' hw' Φ').side ((wordSystem w' hw' Φ').across (j, b)) =
      outSide (onward w' j b) := by
  cases b
  · rw [across_wordSystem_false]
    show inSide (w' (j - 1)) = outSide (w' (j - 1) + 2)
    generalize w' (j - 1) = d
    revert d; decide
  · rw [across_wordSystem_true]
    rfl

/-- The class at the start of a run as a turn. -/
theorem zeroStart_iff {i : Fin (k + 1)} {j : Fin (k' + 1)} {b : Bool}
    (h : (wordSystem w hw Φ).Matched (wordSystem w' hw' Φ') (i, j, b))
    (h' : ¬ (wordSystem w hw Φ).Matched (wordSystem w' hw' Φ')
      (((wordSystem w hw Φ).shift (wordSystem w' hw' Φ')).symm (i, j, b))) :
    ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).zeroStart (i, j, b) ↔
      turn (onward w i false) (w i) (onward w' j (!b)) = 1 := by
  have h1 := onward_ne hw' j (!b)
  have h2 := onward_ne hw i false
  rw [(wordSystem w hw Φ).zeroStart_runSystem_iff _ h h', side_across, side_across]
  rw [matched_wordSystem_iff] at h
  have h3 : onward w' j (!b) ≠ w i := by cases b <;> simpa [h] using h1
  have key : ∀ s d f : ZMod 4, s ≠ d → f ≠ d →
      (outSide f - outSide d < outSide s - outSide d ↔ turn s d f = 1) := by decide
  exact key _ _ _ h2 h3

/-- The class at the end of a run as a turn. -/
theorem zeroEnd_iff {i : Fin (k + 1)} {j : Fin (k' + 1)} {b : Bool}
    (h : (wordSystem w hw Φ).Matched (wordSystem w' hw' Φ') (i, j, b))
    (h' : ¬ (wordSystem w hw Φ).Matched (wordSystem w' hw' Φ')
      (((wordSystem w hw Φ).shift (wordSystem w' hw' Φ')) (i, j, b))) :
    ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).zeroEnd (i, j, b) ↔
      turn (w i + 2) (w (i + 1)) (onward w' j b) = -1 := by
  have h1 := onward_ne hw' j b
  have h2 := onward_ne hw i true
  rw [(wordSystem w hw Φ).zeroEnd_runSystem_iff _ h h', side_across, side_across]
  rw [matched_wordSystem_iff] at h
  have h3 : onward w' j b ≠ w i + 2 := by
    cases b
    · rw [h, if_neg Bool.false_ne_true, add_two_add_two]
      exact h1
    · rw [h]
      exact h1
  have key : ∀ s d f : ZMod 4, d ≠ s + 2 → f ≠ s + 2 →
      (outSide f - inSide s < outSide d - inSide s ↔ turn (s + 2) d f = -1) := by decide
  exact key _ _ _ h2 h3

set_option synthInstance.maxSize 1000 in
/-- Two ways through a square carry a class and have four different ends when they cross. -/
theorem hasClass_iff_turn : ∀ p p' q q' : ZMod 4, p' ≠ p + 2 → q' ≠ q + 2 →
    (HasClass (sidePattern (min (inSide p) (outSide p')) (max (inSide p) (outSide p'))
        (min (inSide q) (outSide q')) (max (inSide q) (outSide q'))) ∧
      (∀ σ, ¬ HasEqualSides (min (inSide p) (outSide p')) (max (inSide p) (outSide p'))
        (min (inSide q) (outSide q')) (max (inSide q) (outSide q')) σ) ↔
    turn (p + 2) p' q' * turn (p + 2) p' (q + 2) = -1) := by
  decide +kernel

/-- The sides of the ends of an arc. -/
theorem letterSide_letterEnd (w : Fin (k + 1) → ZMod 4) (i : Fin (k + 1)) :
    letterSide w (letterEnd w (i, false)) = min (inSide (w i)) (outSide (w (i + 1))) ∧
      letterSide w (letterEnd w (i, true)) = max (inSide (w i)) (outSide (w (i + 1))) := by
  by_cases h : inSide (w i) < outSide (w (i + 1))
  · simp [letterEnd, isRising, h, letterSide, h.le]
  · simp [letterEnd, isRising, h, letterSide, not_lt.1 h]

/-- The crossing pairs in terms of turns. -/
theorem crossingPair_iff (i : Fin (k + 1)) (j : Fin (k' + 1)) :
    (HasClass ((wordSystem w hw Φ).pattern (wordSystem w' hw' Φ') (i, j)) ∧
      ∀ σ, ¬ (wordSystem w hw Φ).IsEqualAt (wordSystem w' hw' Φ') (i, j) σ) ↔
    turn (w i + 2) (w (i + 1)) (w' (j + 1)) * turn (w i + 2) (w (i + 1)) (w' j + 2) = -1 := by
  rw [← hasClass_iff_turn _ _ _ _ (hw i) (hw' j), ArcSystem.pattern_eq]
  simp only [ArcSystem.isEqualAt_iff, letterSide_letterEnd]

/-- The sign of a passage that begins at a point, if one begins there. -/
def startSign (w : Fin (k + 1) → ZMod 4) (w' : Fin (k' + 1) → ZMod 4)
    (x : Fin (k + 1) × Fin (k' + 1) × Bool) : ℤ :=
  turn (onward w x.1 false) (w x.1) (onward w' x.2.1 (!x.2.2)) * if x.2.2 then -1 else 1

/-- The sign of a passage that ends at a point, if one ends there. -/
def endSign (w : Fin (k + 1) → ZMod 4) (w' : Fin (k' + 1) → ZMod 4)
    (x : Fin (k + 1) × Fin (k' + 1) × Bool) : ℤ :=
  turn (w x.1 + 2) (onward w x.1 true) (onward w' x.2.1 x.2.2) * if x.2.2 then 1 else -1

/-- The letters of a point are equal, or opposite if the second word is read backwards. -/
def IsJoint (w : Fin (k + 1) → ZMod 4) (w' : Fin (k' + 1) → ZMod 4)
    (x : Fin (k + 1) × Fin (k' + 1) × Bool) : Prop :=
  w x.1 = if x.2.2 then w' x.2.1 else w' x.2.1 + 2

instance (x : Fin (k + 1) × Fin (k' + 1) × Bool) : Decidable (IsJoint w w' x) := by
  unfold IsJoint; infer_instance

/-- The sum over all pairs of arcs by crossing pairs, starts and ends. -/
theorem pairSign_eq : ∀ p p' q q' : ZMod 4, p' ≠ p + 2 → q' ≠ q + 2 →
    pairSign p p' q q' =
      (if turn (p + 2) p' q' * turn (p + 2) p' (q + 2) = -1 then 2 * turn (p + 2) p' q' else 0) +
      ((if p' = q' ∧ p ≠ q then turn (p + 2) p' (q + 2) * -1 else 0) +
        (if p' = q + 2 ∧ p ≠ q' + 2 then turn (p + 2) p' q' * 1 else 0)) +
      ((if p = q ∧ p' ≠ q' then turn (p + 2) p' q' * 1 else 0) +
        (if p = q' + 2 ∧ p' ≠ q + 2 then turn (p + 2) p' (q + 2) * -1 else 0)) := by
  decide

/-- The next point of a run. -/
def nextPoint (x : Fin (k + 1) × Fin (k' + 1) × Bool) : Fin (k + 1) × Fin (k' + 1) × Bool :=
  (x.1 + 1, if x.2.2 then x.2.1 + 1 else x.2.1 - 1, x.2.2)

/-- The point before in a run. -/
def prevPoint (x : Fin (k + 1) × Fin (k' + 1) × Bool) : Fin (k + 1) × Fin (k' + 1) × Bool :=
  (x.1 - 1, if x.2.2 then x.2.1 - 1 else x.2.1 + 1, x.2.2)

include hw hw' in
/-- The intersection number by crossing pairs, starts and ends of runs. -/
theorem two_mul_crossNumber : 2 * crossNumber w w' =
    (∑ i, ∑ j, if turn (w i + 2) (w (i + 1)) (w' (j + 1)) *
        turn (w i + 2) (w (i + 1)) (w' j + 2) = -1 then
          2 * turn (w i + 2) (w (i + 1)) (w' (j + 1)) else 0) +
      (∑ x, if IsJoint w w' x ∧ ¬ IsJoint w w' (prevPoint x) then startSign w w' x else 0) +
      ∑ x, if IsJoint w w' x ∧ ¬ IsJoint w w' (nextPoint x) then endSign w w' x else 0 := by
  have e1 : ∀ {n : ℕ} (f : Fin (n + 1) → ℤ), ∑ i, f i = ∑ i, f (i + 1) := fun f =>
    (Equiv.sum_comp (Equiv.addRight 1) f).symm
  rw [← sum_pairSign]
  simp only [fun i j => pairSign_eq _ _ _ _ (hw i) (hw' j), Finset.sum_add_distrib,
    Fintype.sum_prod_type, Fintype.sum_bool]
  refine congrArg₂ _ (congrArg _ (congrArg₂ _ ?_ ?_)) (congrArg₂ _ ?_ ?_)
  · refine Eq.trans ?_ (e1 _).symm
    refine Finset.sum_congr rfl fun i _ => Eq.trans ?_ (e1 _).symm
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [IsJoint, prevPoint, startSign, onward]
  · refine Eq.trans ?_ (e1 _).symm
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [IsJoint, prevPoint, startSign, onward]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [IsJoint, nextPoint, endSign, onward]
  · refine Finset.sum_congr rfl fun i _ => Eq.trans ?_ (e1 _).symm
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [IsJoint, nextPoint, endSign, onward]

/-- The points of the run system are the joint letters. -/
theorem matched_iff (x : Fin (k + 1) × Fin (k' + 1) × Bool) :
    (wordSystem w hw Φ).Matched (wordSystem w' hw' Φ') x ↔ IsJoint w w' x :=
  matched_wordSystem_iff hw Φ hw' Φ' x.1 x.2.1 x.2.2

/-- The step of the run system. -/
theorem shift_eq (x : Fin (k + 1) × Fin (k' + 1) × Bool) :
    (wordSystem w hw Φ).shift (wordSystem w' hw' Φ') x = nextPoint x :=
  shift_wordSystem hw Φ hw' Φ' x.1 x.2.1 x.2.2

/-- The step back of the run system. -/
theorem shift_symm_eq (x : Fin (k + 1) × Fin (k' + 1) × Bool) :
    ((wordSystem w hw Φ).shift (wordSystem w' hw' Φ')).symm x = prevPoint x := by
  rw [Equiv.symm_apply_eq, shift_eq]
  obtain ⟨i, j, b⟩ := x
  cases b <;> simp [nextPoint, prevPoint]

/-- The sign at the start of a run. -/
theorem startSign_spec {x : Fin (k + 1) × Fin (k' + 1) × Bool} (h : IsJoint w w' x)
    (h' : ¬ IsJoint w w' (prevPoint x)) :
    (startSign w w' x = 1 ∨ startSign w w' x = -1) ∧
      (((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).zeroStart x ↔
        startSign w w' x = if x.2.2 then -1 else 1) := by
  obtain ⟨i, j, b⟩ := x
  rw [zeroStart_iff hw hw' Φ Φ' ((matched_iff hw hw' Φ Φ' _).2 h) fun e => h' (by
    rwa [matched_iff, shift_symm_eq] at e)]
  have h1 := onward_ne hw' j (!b)
  have h2 := onward_ne hw i false
  simp only [IsJoint, prevPoint] at h h'
  have key : ∀ s d f : ZMod 4, s ≠ d → f ≠ d → f ≠ s → turn s d f = 1 ∨ turn s d f = -1 := by
    decide
  have h3 : turn (onward w i false) (w i) (onward w' j (!b)) = 1 ∨
      turn (onward w i false) (w i) (onward w' j (!b)) = -1 := by
    refine key _ _ _ h2 ?_ ?_
    · cases b <;> simpa [h] using h1
    · intro e
      apply h'
      cases b <;> simp [onward] at e ⊢
      · rw [e, add_two_add_two]
      · exact e.symm
  cases b <;> simp only [startSign, Bool.false_eq_true, if_true, if_false] <;> omega

/-- The sign at the end of a run. -/
theorem endSign_spec {x : Fin (k + 1) × Fin (k' + 1) × Bool} (h : IsJoint w w' x)
    (h' : ¬ IsJoint w w' (nextPoint x)) :
    (endSign w w' x = 1 ∨ endSign w w' x = -1) ∧
      (((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).zeroEnd x ↔
        endSign w w' x = if x.2.2 then -1 else 1) := by
  obtain ⟨i, j, b⟩ := x
  rw [zeroEnd_iff hw hw' Φ Φ' ((matched_iff hw hw' Φ Φ' _).2 h) fun e => h' (by
    rwa [matched_iff, shift_eq] at e)]
  have h1 := onward_ne hw' j b
  have h2 := onward_ne hw i true
  simp only [IsJoint, nextPoint] at h h'
  have key : ∀ s d f : ZMod 4, d ≠ s → f ≠ s → f ≠ d → turn s d f = 1 ∨ turn s d f = -1 := by
    decide
  have h3 : turn (w i + 2) (onward w i true) (onward w' j b) = 1 ∨
      turn (w i + 2) (onward w i true) (onward w' j b) = -1 := by
    refine key _ _ _ h2 ?_ ?_
    · cases b
      · rw [h, if_neg Bool.false_ne_true, add_two_add_two]
        exact h1
      · rw [h]
        exact h1
    · intro e
      apply h'
      cases b <;> simp [onward] at e ⊢ <;> exact e.symm
  cases b <;> simp only [endSign, onward, Bool.false_eq_true, if_true, if_false] at h3 ⊢ <;> omega

/-- The sum over the ends of runs as a sum over their starts. -/
theorem sum_ends (f : Fin (k + 1) × Fin (k' + 1) × Bool → ℤ) :
    (∑ x, if IsJoint w w' x ∧ ¬ IsJoint w w' (nextPoint x) then f x else 0) =
      ∑ x, if IsJoint w w' x ∧ ¬ IsJoint w w' (prevPoint x) then
        f (((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).last x) else 0 := by
  classical
  set R := (wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')
  have : Fintype {x // R.matched x ∧ ¬ R.matched (R.step x) ∧ True} := Fintype.ofFinite _
  have : Fintype {x // R.matched x ∧ ¬ R.matched (R.step.symm x) ∧ True} := Fintype.ofFinite _
  have h1 : ∀ x, R.matched x ↔ IsJoint w w' x := matched_iff hw hw' Φ Φ'
  have h2 : ∀ x, R.step x = nextPoint x := shift_eq hw hw' Φ Φ'
  have h3 : ∀ x, R.step.symm x = prevPoint x := shift_symm_eq hw hw' Φ Φ'
  rw [← Finset.sum_filter, ← Finset.sum_filter,
    Finset.sum_subtype (p := fun x => R.matched x ∧ ¬ R.matched (R.step x) ∧ True) _
      (fun x => by simp [h1, h2]),
    Finset.sum_subtype (p := fun x => R.matched x ∧ ¬ R.matched (R.step.symm x) ∧ True) _
      (fun x => by simp [h1, h3])]
  refine Fintype.sum_equiv (R.endEquivStart fun _ => True) _ _ fun y => ?_
  have := congrArg Subtype.val ((R.endEquivStart fun _ => True).symm_apply_apply y)
  exact congrArg f this.symm

/-- The direction does not change along a run. -/
theorem iterate_snd (x : Fin (k + 1) × Fin (k' + 1) × Bool) (n : ℕ) :
    (((wordSystem w hw Φ).shift (wordSystem w' hw' Φ'))^[n] x).2.2 = x.2.2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', shift_eq]; exact ih

/-- Two ways through a square that cross with the sign `σ`. -/
def IsCrossing (σ : ℤ) (w : Fin (k + 1) → ZMod 4) (w' : Fin (k' + 1) → ZMod 4)
    (P : Fin (k + 1) × Fin (k' + 1)) : Prop :=
  turn (w P.1 + 2) (w (P.1 + 1)) (w' P.2 + 2) = -σ ∧
    turn (w P.1 + 2) (w (P.1 + 1)) (w' (P.2 + 1)) = σ

/-- A run that begins and ends with the sign `σ`. -/
def IsRun (σ : ℤ) (x : Fin (k + 1) × Fin (k' + 1) × Bool) : Prop :=
  (IsJoint w w' x ∧ ¬ IsJoint w w' (prevPoint x)) ∧ startSign w w' x = σ ∧
    endSign w w' (((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).last x) = σ

/-- The number of pairs that are linked with the sign `σ`. -/
def signCount (σ : ℤ) : ℕ :=
  Nat.card {P // IsCrossing σ w w' P} + Nat.card {x // IsRun hw hw' Φ Φ' σ x}

/-- Three directions have an orientation or two of them agree. -/
theorem turn_cases (a b c : ZMod 4) : turn a b c = 1 ∨ turn a b c = -1 ∨ turn a b c = 0 := by
  revert a b c; decide

/-- The end of a run that has a start. -/
theorem last_spec {x : Fin (k + 1) × Fin (k' + 1) × Bool} (h : IsJoint w w' x)
    (h' : ¬ IsJoint w w' (prevPoint x)) :
    IsJoint w w' (((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).last x) ∧
      ¬ IsJoint w w'
        (nextPoint (((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).last x)) ∧
      (((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).last x).2.2 = x.2.2 := by
  set R := (wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ') with hR
  have h1 : ∀ x, R.matched x ↔ IsJoint w w' x := matched_iff hw hw' Φ Φ'
  have h2 : ∀ x, R.step x = nextPoint x := shift_eq hw hw' Φ Φ'
  have h3 : ∀ x, R.step.symm x = prevPoint x := shift_symm_eq hw hw' Φ Φ'
  have hc : ¬ R.IsCyclic x := R.not_isCyclic_of_start (by rwa [h1, h3])
  obtain ⟨h4, h5⟩ := R.ahead_spec ((h1 x).2 h) hc
  rw [Function.iterate_succ_apply', h1, h2] at h5
  exact ⟨(h1 _).1 (h4 _ le_rfl), h5, iterate_snd hw hw' Φ Φ' x _⟩

/-- A run is linked when its two ends have one sign. -/
theorem linkedStart_iff (x : Fin (k + 1) × Fin (k' + 1) × Bool) :
    (((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).matched x ∧
      ¬ ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).matched
        (((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).step.symm x) ∧
      (((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).zeroStart x ↔
        ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).zeroEnd
          (((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).last x))) ↔
    IsRun hw hw' Φ Φ' 1 x ∨ IsRun hw hw' Φ Φ' (-1) x := by
  set R := (wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ') with hR
  have h1 : ∀ x, R.matched x ↔ IsJoint w w' x := matched_iff hw hw' Φ Φ'
  have h3 : ∀ x, R.step.symm x = prevPoint x := shift_symm_eq hw hw' Φ Φ'
  rw [h1, h1, h3, ← and_assoc, IsRun, IsRun, ← hR, ← and_or_left]
  refine and_congr_right fun ⟨h, h'⟩ => ?_
  obtain ⟨h4, h5, h6⟩ := last_spec hw hw' Φ Φ' h h'
  obtain ⟨h7, h8⟩ := startSign_spec hw hw' Φ Φ' h h'
  obtain ⟨h9, h10⟩ := endSign_spec hw hw' Φ Φ' h4 h5
  rw [← hR] at h8 h9 h10
  rw [h8, h10, h6]
  cases x.2.2 <;> simp only [Bool.false_eq_true, if_true, if_false] <;> omega

/-- The number of elements with one of two properties that exclude each other. -/
theorem card_or {X : Type*} [Finite X] {p q : X → Prop} (h : ∀ x, p x → ¬ q x) :
    Nat.card {x // p x ∨ q x} = Nat.card {x // p x} + Nat.card {x // q x} := by
  classical
  have := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_or_disjoint p q (Pi.disjoint_iff.2 fun x => by
    simpa [Prop.disjoint_iff] using h x)

/-- The linked pairs have one of the two signs. -/
theorem card_eq : Nat.card ((wordSystem w hw Φ).CrossingPair (wordSystem w' hw' Φ')) +
      Nat.card ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).LinkedStart =
    signCount hw hw' Φ Φ' 1 + signCount hw hw' Φ Φ' (-1) := by
  have e1 : Nat.card ((wordSystem w hw Φ).CrossingPair (wordSystem w' hw' Φ')) =
      Nat.card {P // IsCrossing 1 w w' P} + Nat.card {P // IsCrossing (-1) w w' P} := by
    rw [← card_or fun P h h' => by have h1 := h.1; have h2 := h'.1; omega]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun P => ?_)
    rw [crossingPair_iff hw hw' Φ Φ' P.1 P.2]
    unfold IsCrossing
    have h1 := turn_cases (w P.1 + 2) (w (P.1 + 1)) (w' P.2 + 2)
    have h2 := turn_cases (w P.1 + 2) (w (P.1 + 1)) (w' (P.2 + 1))
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rw [h1, h2] <;> decide
  have e2 : Nat.card ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).LinkedStart =
      Nat.card {x // IsRun hw hw' Φ Φ' 1 x} + Nat.card {x // IsRun hw hw' Φ Φ' (-1) x} := by
    rw [← card_or fun P h h' => by have h1 := h.2.1; have h2 := h'.2.1; omega]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => linkedStart_iff hw hw' Φ Φ' x)
  rw [e1, e2, signCount, signCount]
  omega

open Classical in
/-- A number of elements as a sum. -/
theorem card_eq_sum {X : Type*} [Fintype X] (p : X → Prop) :
    (Nat.card {x // p x} : ℤ) = ∑ x, if p x then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]

/-- The signs add up to the intersection number. -/
theorem crossNumber_eq :
    crossNumber w w' = (signCount hw hw' Φ Φ' 1 : ℤ) - signCount hw hw' Φ Φ' (-1) := by
  classical
  have h := two_mul_crossNumber hw hw'
  rw [sum_ends hw hw' Φ Φ', add_assoc, ← Finset.sum_add_distrib, ← Fintype.sum_prod_type'] at h
  suffices h' : 2 * crossNumber w w' =
      2 * ((signCount hw hw' Φ Φ' 1 : ℤ) - signCount hw hw' Φ Φ' (-1)) by omega
  rw [h, signCount, signCount, Nat.cast_add, Nat.cast_add, card_eq_sum, card_eq_sum, card_eq_sum,
    card_eq_sum, add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, mul_add,
    Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ _ (Finset.sum_congr rfl fun P _ => ?_) (Finset.sum_congr rfl fun x _ => ?_)
  · unfold IsCrossing
    have h1 := turn_cases (w P.1 + 2) (w (P.1 + 1)) (w' P.2 + 2)
    have h2 := turn_cases (w P.1 + 2) (w (P.1 + 1)) (w' (P.2 + 1))
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> simp [h1, h2]
  · unfold IsRun
    by_cases hx : IsJoint w w' x ∧ ¬ IsJoint w w' (prevPoint x)
    · obtain ⟨h4, h5, -⟩ := last_spec hw hw' Φ Φ' hx.1 hx.2
      have h1 := (startSign_spec hw hw' Φ Φ' hx.1 hx.2).1
      have h2 := (endSign_spec hw hw' Φ Φ' h4 h5).1
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [hx, h1, h2]
    · simp [hx]

/-- The last point of a run by its length. -/
theorem last_eq {x : Fin (k + 1) × Fin (k' + 1) × Bool} {T : ℕ}
    (h : ∀ t ≤ T, IsJoint w w' (((wordSystem w hw Φ).shift (wordSystem w' hw' Φ'))^[t] x))
    (h' : ¬ IsJoint w w' (((wordSystem w hw Φ).shift (wordSystem w' hw' Φ'))^[T + 1] x)) :
    ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).last x =
      ((wordSystem w hw Φ).shift (wordSystem w' hw' Φ'))^[T] x := by
  classical
  set R := (wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ') with hR
  have h1 : ∀ x, R.matched x ↔ IsJoint w w' x := matched_iff hw hw' Φ Φ'
  have he : ∃ n, ¬ R.matched (R.step^[n + 1] x) := ⟨T, fun e => h' ((h1 _).1 e)⟩
  have h2 : R.ahead x = T := by
    simp only [RunSystem.ahead, dif_pos he]
    exact (Nat.find_eq_iff he).2 ⟨fun e => h' ((h1 _).1 e), fun t ht => not_not.2
      ((h1 _).2 (h (t + 1) ht))⟩
  rw [RunSystem.last, h2]
  rfl

/-- Joint letters of two lines. -/
theorem isJoint_stepIdx (n m : ℤ) (b : Bool) :
    IsJoint w w' (stepIdx k n, stepIdx k' m, b) ↔
      line w n = if b then line w' m else line w' m + 2 :=
  Iff.rfl

/-- The point before a point of two lines. -/
theorem prevPoint_stepIdx (n m : ℤ) (b : Bool) :
    prevPoint (stepIdx k n, stepIdx k' m, b) =
      (stepIdx k (n - 1), stepIdx k' (m - direction b), b) := by
  cases b <;> simp [prevPoint, direction, stepIdx_sub_one, stepIdx_add_one]

/-- Where a line goes. -/
theorem onward_stepIdx (w : Fin (k + 1) → ZMod 4) (n : ℤ) (b : Bool) :
    onward w (stepIdx k n) b = if b then line w (n + 1) else line w (n - 1) + 2 := by
  cases b <;> simp [onward, line, stepIdx_sub_one, stepIdx_add_one]

/-- A run by its length. -/
theorem isRun_iff_exists {σ : ℤ} (n m : ℤ) (b : Bool) :
    IsRun hw hw' Φ Φ' σ (stepIdx k n, stepIdx k' m, b) ↔ ∃ T : ℕ,
      (∀ t : ℕ, t ≤ T → IsJoint w w' (stepIdx k (n + t), stepIdx k' (m + t * direction b), b)) ∧
      ¬ IsJoint w w' (stepIdx k (n - 1), stepIdx k' (m - direction b), b) ∧
      ¬ IsJoint w w' (stepIdx k (n + (T + 1 : ℕ)),
        stepIdx k' (m + (T + 1 : ℕ) * direction b), b) ∧
      startSign w w' (stepIdx k n, stepIdx k' m, b) = σ ∧
      endSign w w' (stepIdx k (n + T), stepIdx k' (m + T * direction b), b) = σ := by
  have hit := fun T => iterate_shift_stepIdx hw hw' Φ Φ' n m b T
  rw [IsRun, prevPoint_stepIdx]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    set R := (wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ') with hR
    have e1 : ∀ x, R.matched x ↔ IsJoint w w' x := matched_iff hw hw' Φ Φ'
    have e3 : ∀ x, R.step.symm x = prevPoint x := shift_symm_eq hw hw' Φ Φ'
    obtain ⟨h5, h6⟩ := R.ahead_spec ((e1 _).2 h1) (R.not_isCyclic_of_start (by
      rwa [e1, e3, prevPoint_stepIdx]))
    have h7 : ∀ t ≤ R.ahead (stepIdx k n, stepIdx k' m, b), IsJoint w w'
        (((wordSystem w hw Φ).shift (wordSystem w' hw' Φ'))^[t] (stepIdx k n, stepIdx k' m, b)) :=
      fun t ht => (e1 _).1 (h5 t ht)
    have h8 : ¬ IsJoint w w' (((wordSystem w hw Φ).shift (wordSystem w' hw' Φ'))^[
        R.ahead (stepIdx k n, stepIdx k' m, b) + 1] (stepIdx k n, stepIdx k' m, b)) :=
      fun e => h6 ((e1 _).2 e)
    rw [last_eq hw hw' Φ Φ' h7 h8, hit] at h4
    simp only [hit] at h7 h8
    exact ⟨_, h7, h2, h8, h3, h4⟩
  · rintro ⟨T, h1, h2, h3, h4, h5⟩
    refine ⟨⟨by simpa using h1 0 (Nat.zero_le T), h2⟩, h4, ?_⟩
    rw [last_eq hw hw' Φ Φ' (T := T) (fun t ht => by rw [hit]; exact h1 t ht)
      (by rw [hit]; exact h3), hit]
    exact h5

/-- A run along both words is a passage. -/
theorem isRun_true_iff {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (n m : ℤ) :
    IsRun hw hw' Φ Φ' σ (stepIdx k (n + 1), stepIdx k' (m + 1), true) ↔
      ∃ T : ℕ, IsPassage σ (line w) (line w') n m (T + 1) := by
  rw [isRun_iff_exists]
  refine exists_congr fun T => ?_
  have hs : ∀ s d : ZMod 4, turn s d s = 0 := by decide
  have hf : ∀ s d : ZMod 4, turn s d d = 0 := by decide
  have e1 : startSign w w' (stepIdx k (n + 1), stepIdx k' (m + 1), true) =
      -turn (line w n + 2) (line w (n + 1)) (line w' m + 2) := by
    simp [startSign, onward_stepIdx, line]
  have e2 : endSign w w' (stepIdx k (n + 1 + T), stepIdx k' (m + 1 + T * direction true), true) =
      turn (line w (n + (T + 1 : ℕ)) + 2) (line w (n + (T + 1 : ℕ) + 1))
        (line w' (m + (T + 1 : ℕ) + 1)) := by
    simp [endSign, onward_stepIdx, line, direction, add_comm, add_left_comm]
  rw [e1, e2]
  simp only [isJoint_stepIdx, if_true]
  constructor
  · rintro ⟨h1, -, -, h4, h5⟩
    exact ⟨fun t ht => by simpa [direction] using h1 t (by omega), by omega, h5⟩
  · rintro ⟨h1, h4, h5⟩
    refine ⟨fun t ht => by simpa [direction] using h1 t (by omega), fun e => ?_, fun e => ?_,
      by omega, h5⟩
    · rw [add_sub_cancel_right, direction, if_pos rfl, add_sub_cancel_right] at e
      rw [e, hs] at h4
      omega
    · rw [show n + (T + 1 : ℕ) + 1 = n + 1 + (T + 1 : ℕ) by ring, e, direction, if_pos rfl, mul_one,
        show m + (T + 1 : ℕ) + 1 = m + 1 + (T + 1 : ℕ) by ring, hf] at h5
      omega

/-- A run along the second word read backwards is a passage. -/
theorem isRun_false_iff {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (n m : ℤ) :
    IsRun hw hw' Φ Φ' σ (stepIdx k (n + 1), stepIdx k' (-m - 1), false) ↔
      ∃ T : ℕ, IsPassage (-σ) (line w) (backwards (line w')) n m (T + 1) := by
  rw [isRun_iff_exists]
  refine exists_congr fun T => ?_
  have hs : ∀ s d : ZMod 4, turn s d s = 0 := by decide
  have hf : ∀ s d : ZMod 4, turn s d d = 0 := by decide
  have e1 : startSign w w' (stepIdx k (n + 1), stepIdx k' (-m - 1), false) =
      turn (line w n + 2) (line w (n + 1)) (backwards (line w') m + 2) := by
    rw [backwards, add_two_add_two]
    simp [startSign, onward_stepIdx, line]
  have e2 : endSign w w' (stepIdx k (n + 1 + T), stepIdx k' (-m - 1 + T * direction false), false) =
      -turn (line w (n + (T + 1 : ℕ)) + 2) (line w (n + (T + 1 : ℕ) + 1))
        (backwards (line w') (m + (T + 1 : ℕ) + 1)) := by
    have e3 : -(m + ((T + 1 : ℕ) : ℤ) + 1) = -m - 1 + T * direction false - 1 := by
      simp [direction]; ring
    have e4 : n + ((T + 1 : ℕ) : ℤ) = n + 1 + T := by push_cast; ring
    rw [backwards, e3, e4]
    simp [endSign, onward_stepIdx, line]
  have e5 : ∀ t : ℕ, line w' (-m - 1 + t * direction false) + 2 =
      backwards (line w') (m + 1 + t) := fun t => by
    rw [backwards]
    congr 2
    simp [direction]; ring
  rw [e1, e2]
  simp only [isJoint_stepIdx, if_false, Bool.false_eq_true, e5]
  constructor
  · rintro ⟨h1, -, -, h4, h5⟩
    exact ⟨fun t ht => h1 t (by omega), by omega, by omega⟩
  · rintro ⟨h1, h4, h5⟩
    refine ⟨fun t ht => h1 t (by omega), fun e => ?_, fun e => ?_, by omega, by omega⟩
    · have e6 : line w' (-m - 1 - direction false) + 2 = backwards (line w') m := by
        simp [direction, backwards]
      rw [add_sub_cancel_right, e6] at e
      rw [e, hs] at h4
      omega
    · rw [show n + (T + 1 : ℕ) + 1 = n + 1 + (T + 1 : ℕ) by ring, e,
        show m + (T + 1 : ℕ) + 1 = m + 1 + (T + 1 : ℕ) by ring, hf] at h5
      omega

/-- Linked pairs of a sign are passages of that sign. -/
theorem signCount_pos_iff {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    0 < signCount hw hw' Φ Φ' σ ↔ Passes σ (line w) (line w') := by
  rw [signCount, Nat.add_pos_iff_pos_or_pos, Nat.card_pos_iff, Nat.card_pos_iff]
  have hstep : ∀ {k : ℕ} (i : Fin (k + 1)) (s : ℤ), ∃ n : ℤ, i = stepIdx k (n + s) :=
    fun i s => ⟨(i : ℕ) - s, by rw [sub_add_cancel, stepIdx_val]⟩
  constructor
  · rintro (⟨⟨⟨⟨i, j⟩, h1, h2⟩⟩, -⟩ | ⟨⟨⟨⟨i, j, b⟩, h⟩⟩, -⟩)
    · refine Or.inl ⟨(i : ℕ), (j : ℕ), 0, fun t ht => absurd ht (Nat.not_lt_zero t), ?_, ?_⟩
      · simpa [line, stepIdx_add_one, stepIdx_val] using h1
      · simpa [line, stepIdx_add_one, stepIdx_val] using h2
    · obtain ⟨n, rfl⟩ := hstep i 1
      cases b
      · obtain ⟨m, rfl⟩ := hstep j (-1)
        rw [← neg_neg m, ← sub_eq_add_neg, isRun_false_iff hw hw' Φ Φ' hσ] at h
        obtain ⟨T, h⟩ := h
        exact Or.inr ⟨n, _, _, h⟩
      · obtain ⟨m, rfl⟩ := hstep j 1
        rw [isRun_true_iff hw hw' Φ Φ' hσ] at h
        obtain ⟨T, h⟩ := h
        exact Or.inl ⟨n, m, _, h⟩
  · rintro (⟨n, m, T, h⟩ | ⟨n, m, T, h⟩)
    · rcases T with - | T
      · refine Or.inl ⟨⟨⟨(stepIdx k n, stepIdx k' m), ?_, ?_⟩⟩, inferInstance⟩
        · have := h.start
          rwa [line, line, line, stepIdx_add_one] at this
        · have := h.finish
          rwa [Nat.cast_zero, add_zero, add_zero, line, line, line, stepIdx_add_one,
            stepIdx_add_one] at this
      · exact Or.inr ⟨⟨⟨_, (isRun_true_iff hw hw' Φ Φ' hσ n m).2 ⟨T, h⟩⟩⟩, inferInstance⟩
    · rcases T with - | T
      · refine Or.inl ⟨⟨⟨(stepIdx k n, stepIdx k' (-m - 1)), ?_, ?_⟩⟩, inferInstance⟩
        · have := h.finish
          rw [Nat.cast_zero, add_zero, add_zero, line, line, stepIdx_add_one, backwards,
            show -(m + 1) = -m - 1 by ring] at this
          exact this
        · have := h.start
          rw [line, line, stepIdx_add_one, backwards, add_two_add_two, neg_neg] at this
          have e : stepIdx k' (-m - 1) + 1 = stepIdx k' (-m) := by
            rw [← stepIdx_add_one, sub_add_cancel]
          show turn (w (stepIdx k n) + 2) (w (stepIdx k n + 1)) (w' (stepIdx k' (-m - 1) + 1)) = σ
          rw [e]
          exact this
      · exact Or.inr ⟨⟨⟨_, (isRun_false_iff hw hw' Φ Φ' hσ n m).2 ⟨T, h⟩⟩⟩, inferInstance⟩

/-- **Linked pairs by signs.**  The number of linked pairs of two words is the sum, and their
intersection number the difference, of the numbers of pairs with the two signs. -/
theorem exists_count : ∃ p q : ℕ,
    Nat.card ((wordSystem w hw Φ).CrossingPair (wordSystem w' hw' Φ')) +
      Nat.card ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).LinkedStart = p + q ∧
    crossNumber w w' = p - q ∧ (0 < p ↔ Passes 1 (line w) (line w')) ∧
    (0 < q ↔ Passes (-1) (line w) (line w')) :=
  ⟨_, _, card_eq hw hw' Φ Φ', crossNumber_eq hw hw' Φ Φ',
    signCount_pos_iff hw hw' Φ Φ' (Or.inl rfl), signCount_pos_iff hw hw' Φ Φ' (Or.inr rfl)⟩

end FurtherProofs.GraphManifold.Words
