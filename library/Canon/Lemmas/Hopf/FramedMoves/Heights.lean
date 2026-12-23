/-
The value read from a diagram does not change when pieces side by side change their heights.
-/
import Canon.Lemmas.Hopf.FramedMoves.Reading

/-!
# Changes of heights

Two rows of pieces that stand side by side may be read in either order, the places of the right one
being counted on the line where it is read.  This is the invariance of the value read from a diagram
under changes of heights.

## Main results

* `Supplements.FramedMoves.readPiece_comm`: two pieces.
* `Supplements.FramedMoves.readRow_comm`: two rows.
-/

open HopfAlgebra Hopf TensorProduct Diagram

namespace Supplements.FramedMoves

open Arcs

/-! ### A crossing with elements on its strands, and another piece -/

section Arcs

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {g : A} {N : ℕ} {s : Arcs A}

/-- Two elements at neighbouring places, seen at another place. -/
theorem two_ne {b a : ℕ} (x y : A) (h1 : a ≠ b) (h2 : a ≠ b + 1) : two b x y a = 1 := by
  simp [two, h1, h2]

/-- Two crossings. -/
theorem pass_pass {b b' : ℕ} (hb : b + 2 ≤ b') (x y x' y' : A) :
    (((s.attach k (two b x y)).cross b).attach k (two b' x' y')).cross b' =
      (((s.attach k (two b' x' y')).cross b').attach k (two b x y)).cross b := by
  simp only [attach_cross, attach_attach]
  rw [cross_cross hb]
  congr 1
  funext a
  have h1 : two b x y (exch b (exch b' a)) = two b x y (exch b a) := by
    simp only [two, exch]
    split_ifs <;> first | omega | rfl
  have h2 : two b' x' y' (exch b' (exch b a)) = two b' x' y' (exch b' a) := by
    simp only [two, exch]
    split_ifs <;> first | omega | rfl
  simp only [Function.comp_apply, Pi.mul_apply, h1, h2]
  by_cases h : a < b + 2
  · rw [two_ne x' y', mul_one, one_mul] <;> unfold exch <;> split_ifs <;> omega
  · rw [two_ne x y, mul_one, one_mul] <;> unfold exch <;> split_ifs <;> omega

/-- A crossing on the left of a maximum. -/
theorem pass_cap {b b' : ℕ} (hb : b + 2 ≤ b') (x y : A) :
    ((s.attach k (two b x y)).cross b).cap k g b' =
      ((s.cap k g b').attach k (two b x y)).cross b := by
  rw [cross_cap hb, attach_cap (m' := two b x y)]
  · exact two_ne x y (by omega) (by omega)
  · exact two_ne x y (by omega) (by omega)
  · intro a
    simp only [two, ins]
    split_ifs <;> first | omega | rfl

/-- A maximum on the left of a crossing. -/
theorem cap_pass {b b' : ℕ} (hb : b ≤ b') (x y : A) :
    ((s.cap k g b).attach k (two (b' + 2) x y)).cross (b' + 2) =
      ((s.attach k (two b' x y)).cross b').cap k g b := by
  rw [← cap_cross hb, attach_cap (m' := two (b' + 2) x y)]
  · exact two_ne x y (by omega) (by omega)
  · exact two_ne x y (by omega) (by omega)
  · intro a
    simp only [two, ins]
    split_ifs <;> first | omega | rfl

/-- A crossing on the left of a minimum. -/
theorem pass_cup (hg : IsPivotalElem k g) (hs : Valid k g N s) {b b' : ℕ} (hb : b + 2 ≤ b')
    (hl : s.mate b' ≠ b' + 1) (x y : A) :
    ((s.attach k (two b x y)).cross b).cup g b' =
      ((s.cup g b').attach k (two b x y)).cross b := by
  rw [cross_cup (hs.attach hg _) hb hl, attach_cup hs _ _ hl]
  · congr 2
    funext a
    simp only [Function.comp_apply, two, ins]
    split_ifs <;> first | omega | rfl
  · exact two_ne x y (by omega) (by omega)
  · exact two_ne x y (by omega) (by omega)

/-- A minimum on the left of a crossing. -/
theorem cup_pass (hg : IsPivotalElem k g) (hs : Valid k g N s) {b b' : ℕ} (hb : b ≤ b')
    (hl : s.mate b ≠ b + 1) (x y : A) :
    ((s.cup g b).attach k (two b' x y)).cross b' =
      ((s.attach k (two (b' + 2) x y)).cross (b' + 2)).cup g b := by
  rw [← cup_cross (hs.attach hg _) hb hl, attach_cup hs _ _ hl]
  · congr 2
    funext a
    simp only [Function.comp_apply, two, ins]
    split_ifs <;> first | omega | rfl
  · exact two_ne x y (by omega) (by omega)
  · exact two_ne x y (by omega) (by omega)

end Arcs

/-! ### A minimum and another piece

The value is `0` when the minimum closes a component. -/

variable {k A M : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] [AddCommGroup M]
  {g : A} {N : ℕ} {s : Arcs A} {φ : Arcs A → M}

/-- A crossing on the left of a minimum. -/
theorem cross_min_comm (hg : IsPivotalElem k g) (hs : Valid k g N s) {b b' : ℕ} (hb : b + 2 ≤ b')
    (z : A ⊗[k] A) :
    (tensorSum z fun x y => if ((s.attach k (two b x y)).cross b).mate b' = b' + 1 then 0
        else φ (((s.attach k (two b x y)).cross b).cup g b')) =
      if s.mate b' = b' + 1 then 0
      else tensorSum z fun x y => φ (((s.cup g b').attach k (two b x y)).cross b) := by
  have h1 : ∀ x y : A, ((s.attach k (two b x y)).cross b).mate b' = b' + 1 ↔
      s.mate b' = b' + 1 := by
    intro x y
    change exch b (s.mate (exch b b')) = b' + 1 ↔ _
    unfold exch
    split_ifs <;> omega
  by_cases hl : s.mate b' = b' + 1
  · simp [h1, hl, tensorSum]
  · simp only [h1, hl, if_false]
    exact Finset.sum_congr rfl fun p _ => congrArg φ (pass_cup hg hs hb hl _ _)

/-- A minimum on the left of a crossing. -/
theorem min_cross_comm (hg : IsPivotalElem k g) (hs : Valid k g N s) {b b' : ℕ} (hb : b ≤ b')
    (z : A ⊗[k] A) :
    (if s.mate b = b + 1 then 0
      else tensorSum z fun x y => φ (((s.cup g b).attach k (two b' x y)).cross b')) =
      tensorSum z fun x y =>
        if ((s.attach k (two (b' + 2) x y)).cross (b' + 2)).mate b = b + 1 then 0
        else φ (((s.attach k (two (b' + 2) x y)).cross (b' + 2)).cup g b) := by
  have h1 : ∀ x y : A, ((s.attach k (two (b' + 2) x y)).cross (b' + 2)).mate b = b + 1 ↔
      s.mate b = b + 1 := by
    intro x y
    change exch (b' + 2) (s.mate (exch (b' + 2) b)) = b + 1 ↔ _
    unfold exch
    split_ifs <;> omega
  by_cases hl : s.mate b = b + 1
  · simp [h1, hl, tensorSum]
  · simp only [h1, hl, if_false]
    exact Finset.sum_congr rfl fun p _ => congrArg φ (cup_pass hg hs hb hl _ _)

/-- A maximum on the left of a minimum. -/
theorem max_min_comm (hs : Valid k g N s) {b b' : ℕ} (hb : b ≤ b') :
    (if (s.cap k g b).mate (b' + 2) = b' + 3 then 0 else φ ((s.cap k g b).cup g (b' + 2))) =
      if s.mate b' = b' + 1 then 0 else φ ((s.cup g b').cap k g b) := by
  have h1 : (s.cap k g b).mate (b' + 2) = b' + 3 ↔ s.mate b' = b' + 1 := by
    have e : del b (b' + 2) = b' := by unfold del; split_ifs <;> omega
    simp only [cap, e]
    unfold ins
    split_ifs <;> omega
  by_cases hl : s.mate b' = b' + 1
  · rw [if_pos hl, if_pos (h1.2 hl)]
  · rw [if_neg hl, if_neg (fun h => hl (h1.1 h)), cap_cup hs hb hl]

/-- A minimum on the left of a maximum. -/
theorem min_max_comm (hs : Valid k g N s) {b b' : ℕ} (hb : b ≤ b') :
    (if s.mate b = b + 1 then 0 else φ ((s.cup g b).cap k g b')) =
      if (s.cap k g (b' + 2)).mate b = b + 1 then 0 else φ ((s.cap k g (b' + 2)).cup g b) := by
  have h1 : (s.cap k g (b' + 2)).mate b = b + 1 ↔ s.mate b = b + 1 := by
    have e : del (b' + 2) b = b := by unfold del; split_ifs <;> omega
    simp only [cap, e]
    unfold ins
    split_ifs <;> omega
  by_cases hl : s.mate b = b + 1
  · rw [if_pos hl, if_pos (h1.2 hl)]
  · rw [if_neg hl, if_neg (fun h => hl (h1.1 h)), cup_cap hs hb hl]

/-- Two minima. -/
theorem min_min_comm (hs : Valid k g N s) {b b' : ℕ} (hb : b ≤ b') :
    (if s.mate b = b + 1 then 0
      else if (s.cup g b).mate b' = b' + 1 then 0 else φ ((s.cup g b).cup g b')) =
      if s.mate (b' + 2) = b' + 3 then 0
      else if (s.cup g (b' + 2)).mate b = b + 1 then 0
        else φ ((s.cup g (b' + 2)).cup g b) := by
  have i1 := hs.mate_mate b
  have i2 := hs.mate_mate (b + 1)
  have i3 := hs.mate_mate (b' + 2)
  have i4 := hs.mate_mate (b' + 3)
  have i5 := hs.mate_ne b
  have i6 := hs.mate_ne (b + 1)
  have i7 := hs.mate_ne (b' + 2)
  have i8 := hs.mate_ne (b' + 3)
  have e1 : ins b b' = b' + 2 := by unfold ins; split_ifs <;> omega
  have e2 : ins (b' + 2) b = b := by unfold ins; split_ifs <;> omega
  have e3 : ∀ z, z ≠ b → z ≠ b + 1 → (del b z = b' + 1 ↔ z = b' + 3) := by
    intro z; unfold del; split_ifs <;> omega
  have e4 : ∀ z, z ≠ b' + 2 → z ≠ b' + 3 → (del (b' + 2) z = b + 1 ↔ z = b + 1) := by
    intro z; unfold del; split_ifs <;> omega
  -- the second minimum closes a component exactly if it does so alone or the two do so together
  have h1 : s.mate b ≠ b + 1 → ((s.cup g b).mate b' = b' + 1 ↔ s.mate (b' + 2) = b' + 3 ∨
      (s.mate b = b' + 2 ∧ s.mate (b + 1) = b' + 3) ∨
      (s.mate b = b' + 3 ∧ s.mate (b + 1) = b' + 2)) := by
    intro hl
    simp only [cup, join, e1]
    grind
  have h2 : s.mate (b' + 2) ≠ b' + 3 → ((s.cup g (b' + 2)).mate b = b + 1 ↔ s.mate b = b + 1 ∨
      (s.mate b = b' + 2 ∧ s.mate (b + 1) = b' + 3) ∨
      (s.mate b = b' + 3 ∧ s.mate (b + 1) = b' + 2)) := by
    intro hl
    simp only [cup, join, e2]
    grind
  by_cases hl : s.mate b = b + 1
  · by_cases hl' : s.mate (b' + 2) = b' + 3
    · rw [if_pos hl, if_pos hl']
    · rw [if_pos hl, if_neg hl', if_pos ((h2 hl').2 (Or.inl hl))]
  · by_cases hl' : s.mate (b' + 2) = b' + 3
    · rw [if_neg hl, if_pos hl', if_pos ((h1 hl).2 (Or.inl hl'))]
    · rw [if_neg hl, if_neg hl']
      by_cases hx : (s.mate b = b' + 2 ∧ s.mate (b + 1) = b' + 3) ∨
          (s.mate b = b' + 3 ∧ s.mate (b + 1) = b' + 2)
      · rw [if_pos ((h1 hl).2 (Or.inr hx)), if_pos ((h2 hl').2 (Or.inr hx))]
      · rw [if_neg, if_neg, cup_cup hs hb hl hl' (fun h => hx (Or.inl h)) fun h => hx (Or.inr h)]
        · rw [h2 hl']
          exact fun h => h.elim hl hx
        · rw [h1 hl]
          exact fun h => h.elim hl' hx

/-! ### Pieces and rows -/

/-- Two pieces side by side may be read in either order: the right one stands at the place `p` below
the left one and at the place `q` above it. -/
theorem readPiece_comm (hg : IsPivotalElem k g) (hs : Valid k g N s) {b p q : ℕ}
    (d d' : Elementary × (A ⊗[k] A)) (hp : b + d.1.ends false ≤ p)
    (hq : p + d.1.ends true = q + d.1.ends false) :
    readPiece g b d (readPiece g p d' φ) s = readPiece g q d' (readPiece g b d φ) s := by
  obtain ⟨e, z⟩ := d
  obtain ⟨e', z'⟩ := d'
  have c1 : b + 2 ≤ p → (tensorSum z fun x y => tensorSum z' fun x' y' =>
      φ ((((s.attach k (two b x y)).cross b).attach k (two p x' y')).cross p)) =
        tensorSum z' fun x' y' => tensorSum z fun x y =>
          φ ((((s.attach k (two p x' y')).cross p).attach k (two b x y)).cross b) := fun h0 =>
    Finset.sum_comm.trans (Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
      congrArg φ (pass_pass h0 _ _ _ _))
  have c2 : b + 2 ≤ p → (tensorSum z fun x y => φ (((s.attach k (two b x y)).cross b).cap k g p)) =
      tensorSum z fun x y => φ (((s.cap k g p).attach k (two b x y)).cross b) := fun h0 =>
    Finset.sum_congr rfl fun p _ => congrArg φ (pass_cap h0 _ _)
  cases e
  case id =>
    obtain rfl : p = q := Nat.add_right_cancel hq
    rfl
  case crossPos =>
    obtain rfl : p = q := Nat.add_right_cancel hq
    cases e'
    exacts [rfl, c1 hp, c1 hp, c2 hp, cross_min_comm hg hs hp z]
  case crossNeg =>
    obtain rfl : p = q := Nat.add_right_cancel hq
    cases e'
    exacts [rfl, c1 hp, c1 hp, c2 hp, cross_min_comm hg hs hp z]
  case max =>
    obtain rfl : p = q + 2 := hq
    have h0 : b ≤ q := Nat.le_of_add_le_add_right hp
    cases e'
    case id => rfl
    case max => exact congrArg φ (cap_cap h0)
    case min => exact max_min_comm hs h0
    all_goals exact Finset.sum_congr rfl fun p _ => congrArg φ (cap_pass h0 _ _)
  case min =>
    obtain rfl : p + 2 = q := hq
    have h0 : b ≤ p := hp
    cases e'
    case id => rfl
    case max => exact min_max_comm hs h0
    case min => exact min_min_comm hs h0
    all_goals exact min_cross_comm hg hs h0 z'

/-- A piece and a row on its right may be read in either order. -/
theorem readPiece_readRow_comm (hg : IsPivotalElem k g) {b p q r : ℕ}
    (d : Elementary × (A ⊗[k] A)) (t : List (Elementary × (A ⊗[k] A)))
    (hp : b + d.1.ends false ≤ p) (hq : p + d.1.ends true = q + d.1.ends false)
    (hs : Valid k g (q + simpleEnds (t.map Prod.fst) true + r) s) :
    readPiece g b d (readRow g p t φ) s = readRow g q t (readPiece g b d φ) s := by
  induction t generalizing p q s with
  | nil => rfl
  | cons d' t ih =>
    rw [List.map_cons, simpleEnds_cons, ← Nat.add_assoc, Nat.add_assoc] at hs
    refine (readPiece_comm hg hs d d' hp hq).trans (readPiece_congr hg d' (fun s hs => ?_) hs)
    rw [← Nat.add_assoc] at hs
    exact ih (by omega) (by omega) hs

/-- Two rows side by side may be read in either order: the right one begins at the place `p` below
the left one and at the place `q` above it. -/
theorem readRow_comm (hg : IsPivotalElem k g) {b p q r : ℕ} (t t' : List (Elementary × (A ⊗[k] A)))
    (hp : b + simpleEnds (t.map Prod.fst) false ≤ p)
    (hq : p + simpleEnds (t.map Prod.fst) true = q + simpleEnds (t.map Prod.fst) false)
    (hs : Valid k g (q + simpleEnds (t'.map Prod.fst) true + r) s) :
    readRow g b t (readRow g p t' φ) s = readRow g q t' (readRow g b t φ) s := by
  induction t generalizing b q s with
  | nil =>
    obtain rfl : p = q := hq
    rfl
  | cons d t ih =>
    rw [List.map_cons, simpleEnds_cons] at hp
    rw [List.map_cons, simpleEnds_cons, simpleEnds_cons] at hq
    refine Eq.trans ?_ (readPiece_readRow_comm hg d t' (p := q + d.1.ends false - d.1.ends true)
      (by omega) (by omega) hs)
    have h1 : q + simpleEnds (t'.map Prod.fst) true + r = b + d.1.ends true +
      (q + simpleEnds (t'.map Prod.fst) true + r - b - d.1.ends true) := by omega
    rw [h1] at hs
    refine readPiece_congr hg d (fun s hs => ih (by omega) (by omega) ?_) hs
    convert hs using 1
    omega

end Supplements.FramedMoves
