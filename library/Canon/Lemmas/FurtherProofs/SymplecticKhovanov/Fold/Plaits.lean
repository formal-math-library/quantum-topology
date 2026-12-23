/-
Plaits: the classes that half twists make from the nested matchings.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Circles.ClassMoves
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.NestedClass

/-!
# Plaits

Half twists of the points make the plaits from the nested matchings.  A small arc makes a plait from
a plait, and two small arcs may be put in in either order: next to the innermost arc of a nested
matching a small arc may stand on either side, and half twists carry this to all plaits.

## Main definitions

* `SeidelSmith.IsPlait`: the classes.
* `SeidelSmith.plaitCalculus F`: the calculus of small arcs and half twists of plaits, with the
  ranks of the Floer cohomology over `F`.

## Main results

* `SeidelSmith.IsPlait.cupClass`: a small arc makes a plait from a plait.
* `SeidelSmith.IsPlait.cupClass_cupClass`: two small arcs may be put in in either order.
-/

open Braid EmbeddedKahler FurtherTheory.SymplecticKhovanov SymplecticKhovanov

noncomputable section

namespace SeidelSmith

variable {n i j : ℕ} {b : Bool} {X Y : Quotient isotopy}

/-! ### Relations between small arcs and half twists -/

theorem sizeClass_toClass {A : GradedSubmanifold n} (hn : 1 ≤ n) : sizeClass (A.toClass hn) = n :=
  rfl

/-- A small arc passes a point in the other direction. -/
theorem cupClass_eq_succ (b : Bool) (hi : i < 2 * sizeClass X) :
    cupClass i X = twistClass (i + 1) b (twistClass i b (cupClass (i + 1) X)) := by
  have h := twistClass_not (j := i) (b := !b) (X := twistClass (i + 1) (!b) (cupClass i X))
  have h' := twistClass_not (j := i + 1) (b := !b) (X := cupClass i X)
  rw [Bool.not_not] at h h'
  rw [cupClass_succ (!b) hi, h, h']

theorem injective_twistClass (j : ℕ) (b : Bool) : Function.Injective (twistClass j b) :=
  (show Function.LeftInverse (twistClass j (!b)) (twistClass j b) from
    fun _ => twistClass_not).injective

/-- There is no half twist without two points. -/
theorem twistClass_of_le (h : 2 * sizeClass X < j + 2) : twistClass j b X = X := by
  obtain ⟨n, hn, A, rfl⟩ := exists_toClass_eq X
  change 2 * n < j + 2 at h
  have h1 : halfTwist n j b = 1 := dif_neg (by omega)
  exact twistClass_toClass hn (by rw [h1]; exact carries_one A)

/-- The last gap is behind all points. -/
theorem cupClass_min (i : ℕ) (X : Quotient isotopy) :
    cupClass (min i (2 * sizeClass X)) X = cupClass i X := by
  obtain ⟨n, hn, A, rfl⟩ := exists_toClass_eq X
  exact cupClass_toClass hn (min_le_right i (2 * n))
    (exists_isArc hn (min_le_right i (2 * n)) A).choose_spec

/-! ### The order of two small arcs -/

/-- Whether two small arcs may be put in in either order does not depend on the place of the
first. -/
theorem cupClass_cupClass_succ_left (h : i + 1 ≤ j) (hj : j ≤ 2 * sizeClass X) :
    cupClass (i + 1) (cupClass j X) = cupClass (j + 2) (cupClass (i + 1) X) ↔
      cupClass i (cupClass j X) = cupClass (j + 2) (cupClass i X) := by
  have h1 := sizeClass_cupClass i X
  have h2 := sizeClass_cupClass j X
  rw [cupClass_succ (i := i) (X := cupClass j X) true (by omega),
    cupClass_succ (i := i) (X := X) true (by omega),
    cupClass_twistClass_left (by omega) (by rw [sizeClass_twistClass]; omega),
    cupClass_twistClass_left (by omega) (by omega),
    (injective_twistClass _ _).eq_iff, (injective_twistClass _ _).eq_iff]

/-- It does not depend on the place of the second. -/
theorem cupClass_cupClass_succ_right (h : i ≤ j) (hj : j < 2 * sizeClass X) :
    cupClass i (cupClass (j + 1) X) = cupClass (j + 1 + 2) (cupClass i X) ↔
      cupClass i (cupClass j X) = cupClass (j + 2) (cupClass i X) := by
  have h1 := sizeClass_cupClass i X
  have h2 := sizeClass_cupClass j X
  rw [cupClass_succ true hj, show j + 1 + 2 = j + 2 + 1 by omega,
    cupClass_succ (i := j + 2) true (by omega),
    cupClass_twistClass_right h (by rw [sizeClass_twistClass]; omega),
    cupClass_twistClass_right (by omega) (by omega),
    (injective_twistClass _ _).eq_iff, (injective_twistClass _ _).eq_iff]

theorem cupClass_cupClass_iff (h : i ≤ j) (hj : j ≤ 2 * sizeClass X) :
    cupClass i (cupClass j X) = cupClass (j + 2) (cupClass i X) ↔
      cupClass 0 (cupClass 0 X) = cupClass 2 (cupClass 0 X) := by
  induction i with
  | zero =>
    induction j with
    | zero => rfl
    | succ j ih =>
      exact (cupClass_cupClass_succ_right j.zero_le hj).trans (ih (by omega) j.zero_le)
  | succ i ih => exact (cupClass_cupClass_succ_left h hj).trans (ih (by omega))

/-- A small arc in the middle of a nested matching. -/
theorem exists_cupClass_eq_of_isNested (hn : 1 ≤ n) {A : GradedSubmanifold n}
    (hA : IsNestedMatchingLagrangian n (symmetricPoints n) A.carrier) :
    ∃ L : GradedSubmanifold (n + 1),
      IsNestedMatchingLagrangian (n + 1) (symmetricPoints (n + 1)) L.carrier ∧
        cupClass n (A.toClass hn) = L.toClass (by omega) := by
  obtain ⟨L, hL⟩ := exists_isNested (n := n + 1) (by omega)
  obtain ⟨m, hm⟩ := exists_isArc_of_isNested hn hA hL
  exact ⟨L.shift m, hL, cupClass_toClass hn (by omega) hm⟩

/-- **Next to the innermost arc** of a nested matching a small arc may stand on either side. -/
theorem cupClass_cupClass_of_isNested (hn : 1 ≤ n) {A : GradedSubmanifold n}
    (hA : IsNestedMatchingLagrangian n (symmetricPoints n) A.carrier) :
    cupClass n (cupClass n (A.toClass hn)) = cupClass (n + 2) (cupClass n (A.toClass hn)) := by
  obtain ⟨L, hL, h1⟩ := exists_cupClass_eq_of_isNested hn hA
  obtain ⟨M, hM, h2⟩ := exists_cupClass_eq_of_isNested (by omega) hL
  have hs := sizeClass_toClass (A := L) (Nat.le_add_left 1 n)
  -- the ends of the two innermost arcs may be exchanged on the left or on the right
  have h3 : twistClass n true (M.toClass (by omega)) =
      twistClass (n + 2) true (M.toClass (by omega)) := by
    obtain ⟨B, hB⟩ := exists_carries (by omega) (halfTwist (n + 2) (n + 2) true) M
    have h : Carries (halfTwist (n + 2) n true * (halfTwist (n + 2) (n + 2) true)⁻¹) M M := by
      have h := carries_of_isNested (by omega) hM ⟨n, by omega⟩
      simp only [show 2 * (n + 1 + 1) - 2 - n = n + 2 by omega] at h
      rwa [halfTwist_of_lt (by omega), halfTwist_of_lt (by omega)]
    have h' := h.mul hB
    rw [← mul_assoc, ← halfTwist_comm le_rfl, mul_inv_cancel_right] at h'
    rw [twistClass_toClass _ h', twistClass_toClass _ hB]
  rw [h1, cupClass_eq_succ (i := n) true (by omega), cupClass_succ (i := n + 1) true (by omega), h2,
    h3]

/-! ### Plaits -/

/-- The classes that half twists make from the nested matchings of the symmetric points. -/
inductive IsPlait : Quotient isotopy → Prop
  | nested {n : ℕ} (hn : 1 ≤ n) {A : GradedSubmanifold n}
      (hA : IsNestedMatchingLagrangian n (symmetricPoints n) A.carrier) : IsPlait (A.toClass hn)
  | twist {X : Quotient isotopy} (j : ℕ) (b : Bool) (h : IsPlait X) : IsPlait (twistClass j b X)

theorem isPlait_cupClass_iff (hi : i ≤ 2 * sizeClass X) :
    IsPlait (cupClass i X) ↔ IsPlait (cupClass 0 X) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (ih (by omega))
    · rw [cupClass_eq_succ true hi]
      exact .twist _ _ (.twist _ _ h)
    · rw [cupClass_succ true hi]
      exact .twist _ _ (.twist _ _ h)

/-- **A small arc makes a plait from a plait.** -/
theorem IsPlait.cupClass (h : IsPlait X) (i : ℕ) : IsPlait (cupClass i X) := by
  rw [← cupClass_min, isPlait_cupClass_iff (min_le_right _ _)]
  induction h with
  | @nested n hn A hA =>
    obtain ⟨L, hL, h1⟩ := exists_cupClass_eq_of_isNested hn hA
    rw [← isPlait_cupClass_iff (i := n) (by rw [sizeClass_toClass hn]; omega), h1]
    exact .nested _ hL
  | @twist X j b h ih =>
    by_cases hj : j + 2 ≤ 2 * sizeClass X
    · rw [cupClass_twistClass_right (Nat.zero_le _) hj]
      exact .twist _ _ ih
    · rwa [twistClass_of_le (by omega)]

/-- **Two small arcs** in a plait may be put in in either order. -/
theorem IsPlait.cupClass_cupClass (h : IsPlait X) (hij : i ≤ j) (hj : j ≤ 2 * sizeClass X) :
    SeidelSmith.cupClass i (SeidelSmith.cupClass j X) =
      SeidelSmith.cupClass (j + 2) (SeidelSmith.cupClass i X) := by
  rw [cupClass_cupClass_iff hij hj]
  clear hij hj
  induction h with
  | nested hn hA =>
    exact (cupClass_cupClass_iff le_rfl (by rw [sizeClass_toClass hn]; omega)).1
      (cupClass_cupClass_of_isNested hn hA)
  | @twist X j b h ih =>
    by_cases hj : j + 2 ≤ 2 * sizeClass X
    · have hs := sizeClass_cupClass 0 X
      rw [cupClass_twistClass_right (Nat.zero_le _) hj,
        cupClass_twistClass_right (Nat.zero_le _) (by omega),
        cupClass_twistClass_right (by omega) (by omega), ih]
    · rwa [twistClass_of_le (by omega)]

/-- Words of small arcs and half twists make plaits from plaits. -/
theorem IsMade.isPlait {m : ℕ} {A : GradedSubmanifold n} {L : GradedSubmanifold m}
    {u : List (ℕ ⊕ ℕ × Bool)} (hn : 1 ≤ n) (hA : IsPlait (A.toClass hn)) (h : IsMade A u L) :
    IsPlait (L.toClass (hn.trans h.le)) := by
  induction h with
  | nil => exact hA
  | arc hi h h' ih => exact cupClass_toClass (hn.trans h.le) hi h' ▸ ih.cupClass _
  | twist h h' ih => exact twistClass_toClass (hn.trans h.le) h' ▸ ih.twist _ _

/-! ### The calculus -/

/-- **The calculus of plaits**: small arcs, half twists and the ranks of the cohomology. -/
def plaitCalculus (F : Type) [Field F] : ArcCalculus {X // IsPlait X} (ℤ → ℕ) where
  size X := sizeClass X.1
  cup i X := ⟨cupClass i X.1, X.2.cupClass i⟩
  twist j b X := ⟨twistClass j b X.1, X.2.twist j b⟩
  pairing X Y := rankClass F X.1 Y.1
  size_cup i X := sizeClass_cupClass i X.1
  size_twist j b X := sizeClass_twistClass j b X.1
  twist_not _ := Subtype.ext twistClass_not
  twist_comm h _ := Subtype.ext (twistClass_comm h)
  cup_twist_left h hi := Subtype.ext (cupClass_twistClass_left h hi)
  cup_twist_right h hj := Subtype.ext (cupClass_twistClass_right h hj)
  cup_succ b hi := Subtype.ext (cupClass_succ b hi)
  cup_cup {_ _ X} h hj := Subtype.ext (X.2.cupClass_cupClass h hj)
  pairing_twist h _ := rankClass_twistClass F h
  pairing_cup h hi := rankClass_cupClass F h hi

end SeidelSmith
