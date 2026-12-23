/-
Moves of pigments along the rungs of a ladder.
-/
import Canon.FoamCategories.Sl2.LadderWeb
import Canon.Lemmas.FoamCategories.Sl2.ColouringModel.Colouring

/-!
# Moves of pigments along rungs

A colouring of the uprights by two pigments has at each upright a label `0`, `1` or `2`. A rung
labelled `1` moves one pigment from the upright at which it starts to the one at which it ends,
a rung labelled `2` moves both. Moves at different nodes can be made in either order unless they
use one pigment at a common upright.

* `FoamCat.Sl2.Colouring.labels`: the labels of a colouring.
* `FoamCat.Sl2.Colouring.CanMove`, `FoamCat.Sl2.Colouring.move`: a move and its result.
* `FoamCat.Sl2.Colouring.IndepMove`: two moves that can change places.
-/

namespace FoamCat.Sl2

variable {m : ℕ}

/-- The nodes of two steps share an upright. -/
def Step.Near (a b : Step m) : Prop := (a.2 : ℕ) = b.2 + 1 ∨ (b.2 : ℕ) = a.2 + 1

/-- Sharing an upright is decidable. -/
instance (a b : Step m) : Decidable (a.Near b) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Being neighbours is symmetric. -/
theorem Step.Near.symm {a b : Step m} (h : a.Near b) : b.Near a := Or.symm h

/-- The steps at one node in opposite directions. -/
theorem Step.reverse_snd (a : Step m) : a.reverse.2 = a.2 := rfl

/-- The source of a step to a smaller upright. -/
theorem Step.source_pos (i : Fin (m - 1)) : Step.source ((1 : ℤˣ), i) = hi i := rfl

/-- The target of a step to a smaller upright. -/
theorem Step.target_pos (i : Fin (m - 1)) : Step.target ((1 : ℤˣ), i) = lo i := rfl

/-- The source of a step to a larger upright. -/
theorem Step.source_neg (i : Fin (m - 1)) : Step.source ((-1 : ℤˣ), i) = lo i := rfl

/-- The target of a step to a larger upright. -/
theorem Step.target_neg (i : Fin (m - 1)) : Step.target ((-1 : ℤˣ), i) = hi i := rfl

/-- The uprights of steps at nodes that are not near are different. -/
theorem Step.uprights_ne {a b : Step m} (h : a.2 ≠ b.2) (h' : ¬ a.Near b) :
    a.source ≠ b.source ∧ a.source ≠ b.target ∧ a.target ≠ b.source ∧ a.target ≠ b.target := by
  obtain ⟨e, i⟩ := a
  obtain ⟨e', j⟩ := b
  have hn : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
  simp only [Step.Near, not_or] at h'
  rcases Int.units_eq_one_or e with rfl | rfl <;> rcases Int.units_eq_one_or e' with rfl | rfl <;>
    simp [Step.source_pos, Step.target_pos, Step.source_neg, Step.target_neg, lo, hi,
      Fin.ext_iff] <;> omega

namespace Colouring

/-- The number of pigments, one pigment at a time. -/
theorem number_eq (R : Colouring m) (p : Bool) (s : Fin m) :
    number R s = (R p s).toNat + (R (!p) s).toNat := by
  cases p <;> simp [number, add_comm]

/-- The labels count the pigments. -/
@[simp]
theorem labels_val (R : Colouring m) (s : Fin m) : (labels R s : ℕ) = number R s := rfl

variable {a b : Step m} {p q c : Bool} {R : Colouring m} {i : Fin (m - 1)}

/-- A move to a smaller upright is a move up. -/
theorem move_pos : move ((1 : ℤˣ), i) p R = up p i R := rfl

/-- A move to a larger upright is a move down. -/
theorem move_neg : move ((-1 : ℤˣ), i) p R = down p i R := rfl

/-- A pigment can move to a larger upright when it can move down. -/
theorem canMove_neg : CanMove ((-1 : ℤˣ), i) p R ↔ CanDown p i R := Iff.rfl

/-- Moving a pigment does not change the other one. -/
theorem move_of_ne (h : c ≠ p) (s : Fin m) : move a p R c s = R c s := by
  simp [move, h]

/-- A moved pigment sits on the target. -/
@[simp]
theorem move_target : move a p R p a.target = true := by
  simp [move]

/-- A moved pigment has left the source. -/
@[simp]
theorem move_source : move a p R p a.source = false := by
  simp [move, a.source_ne_target]

/-- A move changes nothing away from its two uprights. -/
theorem move_of_site {s : Fin m} (h₁ : s ≠ a.source) (h₂ : s ≠ a.target) :
    move a p R c s = R c s := by
  simp [move, h₁, h₂]

/-- What moved can move back. -/
theorem canMove_reverse_move : CanMove a.reverse p (move a p R) := by
  simp [CanMove, Step.source_reverse, Step.target_reverse]

/-- Moving back undoes a move. -/
theorem move_reverse_move (h : CanMove a p R) : move a.reverse p (move a p R) = R := by
  funext c s
  by_cases h₁ : c = p ∧ s = a.source
  · obtain ⟨rfl, rfl⟩ := h₁
    simp [move, Step.target_reverse, h.1]
  · by_cases h₂ : c = p ∧ s = a.target
    · obtain ⟨rfl, rfl⟩ := h₂
      simp [move, Step.target_reverse, Step.source_reverse, a.source_ne_target.symm, h.2]
    · simp only [move, Step.target_reverse, Step.source_reverse, if_neg h₁, if_neg h₂]

/-- Moving forth undoes moving back. -/
theorem move_move_reverse (h : CanMove a.reverse p R) : move a p (move a.reverse p R) = R := by
  have e := move_reverse_move h
  rwa [Step.reverse_reverse] at e

/-- What moved back can move forth. -/
theorem canMove_move_reverse : CanMove a p (move a.reverse p R) := by
  have h := canMove_reverse_move (a := a.reverse) (p := p) (R := R)
  rwa [Step.reverse_reverse] at h

/-- A move determines the pigment that moved. -/
theorem move_inj_pigment (h : CanMove a p R) (e : move a p R = move a q R) : p = q := by
  by_contra hpq
  have := congrFun (congrFun e p) a.source
  simp [move_of_ne hpq, h.1] at this

/-- Moving one pigment does not affect whether the other can move. -/
theorem canMove_move_of_ne (h : q ≠ p) : CanMove b q (move a p R) ↔ CanMove b q R := by
  simp [CanMove, move_of_ne h]

/-- Moves of different pigments commute. -/
theorem move_comm_of_ne (h : p ≠ q) : move a p (move b q R) = move b q (move a p R) := by
  funext c s
  unfold move
  split_ifs <;> simp_all

/-- No pigment moves twice along one step. -/
theorem not_canMove_move_self : ¬ CanMove a p (move a p R) := by
  simp [CanMove]

/-- The pigments of two moves along one step differ. -/
theorem ne_of_canMove_move (h : CanMove a p (move a q R)) : p ≠ q := by
  rintro rfl
  exact not_canMove_move_self h

/-- Two moves can change places: they move different pigments or their nodes share no
upright. -/
def IndepMove (a : Step m) (p : Bool) (b : Step m) (q : Bool) : Prop :=
  p ≠ q ∨ ¬ a.Near b

/-- Whether two moves can change places is decidable. -/
instance (a : Step m) (p : Bool) (b : Step m) (q : Bool) : Decidable (IndepMove a p b q) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Independence is symmetric. -/
theorem IndepMove.symm (h : IndepMove a p b q) : IndepMove b q a p :=
  h.imp Ne.symm fun h e => h e.symm

/-- An independent move can be made after another exactly when it can be made before. -/
theorem canMove_move_iff (hne : a.2 ≠ b.2) (h : IndepMove a p b q) :
    CanMove a p (move b q R) ↔ CanMove a p R := by
  rcases h with h | h
  · exact canMove_move_of_ne h
  · obtain ⟨e₁, e₂, e₃, e₄⟩ := Step.uprights_ne hne h
    simp only [CanMove, move_of_site e₁ e₂, move_of_site e₃ e₄]

/-- Independent moves commute. -/
theorem move_comm (hne : a.2 ≠ b.2) (h : IndepMove a p b q) :
    move a p (move b q R) = move b q (move a p R) := by
  rcases h with h | h
  · exact move_comm_of_ne h
  · obtain ⟨e₁, e₂, e₃, e₄⟩ := Step.uprights_ne hne h
    funext c s
    unfold move
    split_ifs <;> simp_all

/-- Moves at different nodes that are not neighbours with one direction are always
independent. -/
theorem indep_of_not_adjacent (hne : a.2 ≠ b.2) (hadj : ¬ (a.1 = b.1 ∧ a.Near b))
    (hb : CanMove b q R) (ha : CanMove a p (move b q R)) : IndepMove a p b q := by
  by_contra hi
  simp only [IndepMove, not_or, ne_eq, not_not] at hi
  obtain ⟨rfl, hnear⟩ := hi
  obtain ⟨e, i⟩ := a
  obtain ⟨e', j⟩ := b
  obtain ⟨hb₁, hb₂⟩ := hb
  obtain ⟨ha₁, ha₂⟩ := ha
  have key : hi i = lo j ∨ lo i = hi j := by
    simp only [lo, hi, Fin.ext_iff]
    rcases hnear with h | h <;> simp only at h <;> omega
  rcases Int.units_eq_one_or e with rfl | rfl <;> rcases Int.units_eq_one_or e' with rfl | rfl
  · exact hadj ⟨rfl, hnear⟩
  · rcases key with hk | hk <;>
      simp_all [move, Step.source_pos, Step.target_pos, Step.source_neg, Step.target_neg,
        lo_ne_hi]
  · rcases key with hk | hk <;>
      simp_all [move, Step.source_pos, Step.target_pos, Step.source_neg, Step.target_neg,
        (lo_ne_hi _).symm]
  · exact hadj ⟨rfl, hnear⟩

/-- A move takes one pigment from the label of its source. -/
theorem number_move_source (h : CanMove a p R) :
    number (move a p R) a.source + 1 = number R a.source := by
  rw [number_eq _ p, number_eq R p, move_of_ne (Bool.not_ne_self p), h.1, move_source]
  simp [add_comm]

/-- A move adds one pigment to the label of its target. -/
theorem number_move_target (h : CanMove a p R) :
    number (move a p R) a.target = number R a.target + 1 := by
  rw [number_eq _ p, number_eq R p, move_of_ne (Bool.not_ne_self p), h.2, move_target]
  simp [add_comm]

/-- A move changes no other label. -/
theorem number_move_of_site {s : Fin m} (h₁ : s ≠ a.source) (h₂ : s ≠ a.target) :
    number (move a p R) s = number R s := by
  simp [number, move_of_site h₁ h₂]

/-- A rung labelled `1` acts on the labels as a move does. -/
theorem act_single_labels (h : CanMove a p R) :
    (Rung.single a).act (some (labels R)) = some (labels (move a p R)) := by
  have h₁ := number_move_source h
  have h₂ := number_move_target h
  have h₃ := number_le_two (move a p R) a.target
  simp only [Rung.act]
  rw [dif_pos ⟨by simp [Rung.label, Rung.step]; omega, by simp [Rung.label, Rung.step]; omega⟩]
  simp only [Rung.label, Rung.step]
  congr 1
  funext s
  rcases eq_or_ne s a.target with rfl | hs
  · simp only [Function.update_self, labels, Fin.ext_iff]
    omega
  rcases eq_or_ne s a.source with rfl | hs'
  · simp only [Function.update_of_ne hs, Function.update_self, labels, Fin.ext_iff]
    omega
  · simp only [Function.update_of_ne hs, Function.update_of_ne hs', labels,
      number_move_of_site hs' hs]

/-- A rung labelled `2` acts on the labels as the moves of both pigments do. -/
theorem act_double_labels (h : CanMove a p R) (h' : CanMove a (!p) R) :
    (Rung.double a).act (some (labels R)) = some (labels (move a (!p) (move a p R))) := by
  have h'' : CanMove a (!p) (move a p R) := (canMove_move_of_ne (Bool.not_ne_self p)).2 h'
  have h₁ := number_move_source h
  have h₂ := number_move_target h
  have h₃ := number_move_source h''
  have h₄ := number_move_target h''
  have h₅ := number_le_two (move a (!p) (move a p R)) a.target
  simp only [Rung.act]
  rw [dif_pos ⟨by simp [Rung.label, Rung.step]; omega, by simp [Rung.label, Rung.step]; omega⟩]
  simp only [Rung.label, Rung.step]
  congr 1
  funext s
  rcases eq_or_ne s a.target with rfl | hs
  · simp only [Function.update_self, labels, Fin.ext_iff]
    omega
  rcases eq_or_ne s a.source with rfl | hs'
  · simp only [Function.update_of_ne hs, Function.update_self, labels, Fin.ext_iff]
    omega
  · simp only [Function.update_of_ne hs, Function.update_of_ne hs', labels,
      number_move_of_site hs' hs]

/-- The rungs carry allowed colourings to allowed colourings. -/
theorem fits_step (l : Rung m) (x : Option (Labels m)) (L R : Colouring m) (h : rungMove l L R)
    (hR : fits x R) : fits (l.act x) L := by
  subst hR
  cases l with
  | single a =>
    obtain ⟨p, hp, rfl⟩ := h
    exact act_single_labels hp
  | double a =>
    obtain ⟨p, hp, hp', rfl⟩ := h
    exact act_double_labels hp hp'

end Colouring

end FoamCat.Sl2
