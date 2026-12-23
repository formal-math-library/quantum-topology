/-
Pieces at distant places of a system of arcs may be read in either order.
-/
import Canon.Lemmas.Hopf.FramedMoves.Arcs

/-!
# Pieces at distant places

Two pieces of a diagram at different places of a line may be read in either order, if the places of
the right one are counted anew.  This file has one lemma for each pair of a crossing, a maximum and
a minimum, the left piece first in the name of the lemma, and the lemmas that carry elements on the
strands and other products on the arcs past a piece.
-/

open HopfAlgebra Hopf

namespace Supplements.FramedMoves

namespace Arcs

/-- Two crossings. -/
theorem cross_cross {A : Type*} {s : Arcs A} [Ring A] {b b' : ℕ} (hb : b + 2 ≤ b') :
    (s.cross b).cross b' = (s.cross b').cross b := by
  have e : ∀ a, exch b (exch b' a) = exch b' (exch b a) := by
    intro a; unfold exch; split_ifs <;> omega
  ext a <;> simp only [cross, e]

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {g : A} {N : ℕ} {s : Arcs A}

/-- A crossing on the left of a maximum. -/
theorem cross_cap {b b' : ℕ} (hb : b + 2 ≤ b') :
    (s.cross b).cap k g b' = (s.cap k g b').cross b := by
  have e1 : ∀ a, a ≠ b' → a ≠ b' + 1 → del b' (exch b a) = exch b (del b' a) := by
    intro a h1 h2; unfold exch del; split_ifs <;> omega
  have e2 : ∀ z, ins b' (exch b z) = exch b (ins b' z) := by
    intro z; unfold exch ins; split_ifs <;> omega
  have e3 : ∀ a, exch b a = b' ↔ a = b' := by
    intro z; unfold exch; split_ifs <;> omega
  have e4 : ∀ a, exch b a = b' + 1 ↔ a = b' + 1 := by
    intro z; unfold exch; split_ifs <;> omega
  ext a <;> simp only [cross, cap, e3, e4] <;> split_ifs with h1 h2 <;>
    simp [*, (e3 b').2, (e4 (b' + 1)).2]

/-- A maximum on the left of a crossing. -/
theorem cap_cross {b b' : ℕ} (hb : b ≤ b') :
    (s.cap k g b).cross (b' + 2) = (s.cross b').cap k g b := by
  have e1 : ∀ a, a ≠ b → a ≠ b + 1 → del b (exch (b' + 2) a) = exch b' (del b a) := by
    intro a h1 h2; unfold exch del; split_ifs <;> omega
  have e2 : ∀ z, ins b (exch b' z) = exch (b' + 2) (ins b z) := by
    intro z; unfold exch ins; split_ifs <;> omega
  have e3 : ∀ a, exch (b' + 2) a = b ↔ a = b := by
    intro z; unfold exch; split_ifs <;> omega
  have e4 : ∀ a, exch (b' + 2) a = b + 1 ↔ a = b + 1 := by
    intro z; unfold exch; split_ifs <;> omega
  ext a <;> simp only [cross, cap, e3, e4] <;> split_ifs with h1 h2 <;>
    simp [*, (e3 b).2, (e4 (b + 1)).2]

/-- Two maxima. -/
theorem cap_cap {b b' : ℕ} (hb : b ≤ b') :
    (s.cap k g b).cap k g (b' + 2) = (s.cap k g b').cap k g b := by
  have e1 : ∀ a, a ≠ b → a ≠ b + 1 → a ≠ b' + 2 → a ≠ b' + 3 →
      del b (del (b' + 2) a) = del b' (del b a) := by
    intro a h1 h2 h3 h4; unfold del; split_ifs <;> omega
  have e2 : ∀ z, ins b (ins b' z) = ins (b' + 2) (ins b z) := by
    intro z; unfold ins; split_ifs <;> omega
  have e3 : ∀ a, a ≠ b' + 2 → a ≠ b' + 3 → (del (b' + 2) a = b ↔ a = b) := by
    intro z; unfold del; split_ifs <;> omega
  have e4 : ∀ a, a ≠ b' + 2 → a ≠ b' + 3 → (del (b' + 2) a = b + 1 ↔ a = b + 1) := by
    intro z; unfold del; split_ifs <;> omega
  have e5 : ∀ a, a ≠ b → a ≠ b + 1 → (del b a = b' ↔ a = b' + 2) := by
    intro z; unfold del; split_ifs <;> omega
  have e6 : ∀ a, a ≠ b → a ≠ b + 1 → (del b a = b' + 1 ↔ a = b' + 3) := by
    intro z; unfold del; split_ifs <;> omega
  have e7 : ins (b' + 2) b = b := by unfold ins; split_ifs <;> omega
  have e8 : ins (b' + 2) (b + 1) = b + 1 := by unfold ins; split_ifs <;> omega
  have e9 : ins b b' = b' + 2 := by unfold ins; split_ifs <;> omega
  have e10 : ins b (b' + 1) = b' + 3 := by unfold ins; split_ifs <;> omega
  ext a <;> simp only [cap] <;> grind

/-- A crossing on the left of a minimum. -/
theorem cross_cup (hs : Valid k g N s) {b b' : ℕ} (hb : b + 2 ≤ b') (hl : s.mate b' ≠ b' + 1) :
    (s.cross b).cup g b' = (s.cup g b').cross b := by
  have e1 : ∀ a, a ≠ b' → a ≠ b' + 1 → del b' (exch b a) = exch b (del b' a) := by
    intro a h1 h2; unfold exch del; split_ifs <;> omega
  have e2 : ∀ z, exch b (ins b' z) = ins b' (exch b z) := by
    intro z; unfold exch ins; split_ifs <;> omega
  have e3 : ∀ a, exch b a = b' ↔ a = b' := by
    intro z; unfold exch; split_ifs <;> omega
  have e4 : ∀ a, exch b a = b' + 1 ↔ a = b' + 1 := by
    intro z; unfold exch; split_ifs <;> omega
  have h2 := hs.mate_mate b'
  have h3 := hs.mate_mate (b' + 1)
  have h4 := hs.mate_ne b'
  have h5 := hs.mate_ne (b' + 1)
  ext a <;> simp only [cross, cup, join, e3, e4, e2, (e3 b').2, (e4 (b' + 1)).2]
  grind

/-- A minimum on the left of a crossing. -/
theorem cup_cross (hs : Valid k g N s) {b b' : ℕ} (hb : b ≤ b') (hl : s.mate b ≠ b + 1) :
    (s.cup g b).cross b' = (s.cross (b' + 2)).cup g b := by
  have e1 : ∀ a, a ≠ b → a ≠ b + 1 → del b (exch (b' + 2) a) = exch b' (del b a) := by
    intro a h1 h2; unfold exch del; split_ifs <;> omega
  have e2 : ∀ z, exch (b' + 2) (ins b z) = ins b (exch b' z) := by
    intro z; unfold exch ins; split_ifs <;> omega
  have e3 : ∀ a, exch (b' + 2) a = b ↔ a = b := by
    intro z; unfold exch; split_ifs <;> omega
  have e4 : ∀ a, exch (b' + 2) a = b + 1 ↔ a = b + 1 := by
    intro z; unfold exch; split_ifs <;> omega
  have h2 := hs.mate_mate b
  have h3 := hs.mate_mate (b + 1)
  have h4 := hs.mate_ne b
  have h5 := hs.mate_ne (b + 1)
  ext a <;> simp only [cross, cup, join, e3, e4, e2, (e3 b).2, (e4 (b + 1)).2]
  grind

/-- A maximum on the left of a minimum. -/
theorem cap_cup (hs : Valid k g N s) {b b' : ℕ} (hb : b ≤ b') (hl : s.mate b' ≠ b' + 1) :
    (s.cap k g b).cup g (b' + 2) = (s.cup g b').cap k g b := by
  have e1 : ∀ a, a ≠ b → a ≠ b + 1 → del b (ins (b' + 2) a) = ins b' (del b a) := by
    intro a h1 h2; unfold ins del; split_ifs <;> omega
  have e2 : ∀ a, ins (b' + 2) a = b ↔ a = b := by
    intro z; unfold ins; split_ifs <;> omega
  have e3 : ∀ a, ins (b' + 2) a = b + 1 ↔ a = b + 1 := by
    intro z; unfold ins; split_ifs <;> omega
  have e4 : ∀ z, ins b z = b' + 2 ↔ z = b' := by
    intro z; unfold ins; split_ifs <;> omega
  have e5 : ∀ z, ins b z = b' + 3 ↔ z = b' + 1 := by
    intro z; unfold ins; split_ifs <;> omega
  have e6 : ∀ z, z ≠ b' → z ≠ b' + 1 → del (b' + 2) (ins b z) = ins b (del b' z) := by
    intro z; unfold ins del; split_ifs <;> omega
  have e7 : del (b' + 2) b = b := by unfold del; split_ifs <;> omega
  have e8 : del (b' + 2) (b + 1) = b + 1 := by unfold del; split_ifs <;> omega
  have e9 : del b (b' + 2) = b' := by unfold del; split_ifs <;> omega
  have e10 : del b (b' + 3) = b' + 1 := by unfold del; split_ifs <;> omega
  have h2 := hs.mate_mate b'
  have h3 := hs.mate_mate (b' + 1)
  have h4 := hs.mate_ne b'
  have h5 := hs.mate_ne (b' + 1)
  ext a <;> simp only [cap, cup, join, e2, e3, e9] <;> grind

/-- A minimum on the left of a maximum. -/
theorem cup_cap (hs : Valid k g N s) {b b' : ℕ} (hb : b ≤ b') (hl : s.mate b ≠ b + 1) :
    (s.cup g b).cap k g b' = (s.cap k g (b' + 2)).cup g b := by
  have e1 : ∀ a, a ≠ b' → a ≠ b' + 1 → del (b' + 2) (ins b a) = ins b (del b' a) := by
    intro a h1 h2; unfold ins del; split_ifs <;> omega
  have e2 : ∀ a, ins b a = b' + 2 ↔ a = b' := by
    intro z; unfold ins; split_ifs <;> omega
  have e3 : ∀ a, ins b a = b' + 3 ↔ a = b' + 1 := by
    intro z; unfold ins; split_ifs <;> omega
  have e4 : ∀ z, ins (b' + 2) z = b ↔ z = b := by
    intro z; unfold ins; split_ifs <;> omega
  have e5 : ∀ z, ins (b' + 2) z = b + 1 ↔ z = b + 1 := by
    intro z; unfold ins; split_ifs <;> omega
  have e6 : ∀ z, z ≠ b → z ≠ b + 1 → del b (ins (b' + 2) z) = ins b' (del b z) := by
    intro z; unfold ins del; split_ifs <;> omega
  have e7 : del b (b' + 2) = b' := by unfold del; split_ifs <;> omega
  have e8 : del b (b' + 3) = b' + 1 := by unfold del; split_ifs <;> omega
  have e9 : del (b' + 2) b = b := by unfold del; split_ifs <;> omega
  have e10 : del (b' + 2) (b + 1) = b + 1 := by unfold del; split_ifs <;> omega
  have h2 := hs.mate_mate b
  have h3 := hs.mate_mate (b + 1)
  have h4 := hs.mate_ne b
  have h5 := hs.mate_ne (b + 1)
  ext a <;> simp only [cap, cup, join, e2, e3, e9] <;> grind

/-- Two minima that do not close a component. -/
theorem cup_cup (hs : Valid k g N s) {b b' : ℕ} (hb : b ≤ b') (hl : s.mate b ≠ b + 1)
    (hl' : s.mate (b' + 2) ≠ b' + 3) (hx : ¬ (s.mate b = b' + 2 ∧ s.mate (b + 1) = b' + 3))
    (hx' : ¬ (s.mate b = b' + 3 ∧ s.mate (b + 1) = b' + 2)) :
    (s.cup g b).cup g b' = (s.cup g (b' + 2)).cup g b := by
  have e1 : ∀ a, ins b (ins b' a) = ins (b' + 2) (ins b a) := by
    intro a; unfold ins; split_ifs <;> omega
  have e2 : ∀ z, z ≠ b → z ≠ b + 1 → z ≠ b' + 2 → z ≠ b' + 3 →
      del b' (del b z) = del b (del (b' + 2) z) := by
    intro z; unfold del; split_ifs <;> omega
  have e3 : ∀ z, z ≠ b → z ≠ b + 1 → (del b z = b' ↔ z = b' + 2) := by
    intro z; unfold del; split_ifs <;> omega
  have e4 : ∀ z, z ≠ b → z ≠ b + 1 → (del b z = b' + 1 ↔ z = b' + 3) := by
    intro z; unfold del; split_ifs <;> omega
  have e5 : ∀ z, z ≠ b' + 2 → z ≠ b' + 3 → (del (b' + 2) z = b ↔ z = b) := by
    intro z; unfold del; split_ifs <;> omega
  have e6 : ∀ z, z ≠ b' + 2 → z ≠ b' + 3 → (del (b' + 2) z = b + 1 ↔ z = b + 1) := by
    intro z; unfold del; split_ifs <;> omega
  have e7 : ins b b' = b' + 2 := by unfold ins; split_ifs <;> omega
  have e8 : ins b (b' + 1) = b' + 3 := by unfold ins; split_ifs <;> omega
  have e9 : ins (b' + 2) b = b := by unfold ins; split_ifs <;> omega
  have e10 : ins (b' + 2) (b + 1) = b + 1 := by unfold ins; split_ifs <;> omega
  have e11 : ∀ a, ins (b' + 2) (ins b a) ≠ b ∧ ins (b' + 2) (ins b a) ≠ b + 1 ∧
      ins (b' + 2) (ins b a) ≠ b' + 2 ∧ ins (b' + 2) (ins b a) ≠ b' + 3 := by
    intro a; unfold ins; split_ifs <;> omega
  ext a <;> simp only [cup, join, e1, e7, e8, e9, e10] <;> obtain ⟨f1, f2, f3, f4⟩ := e11 a <;>
    generalize ins (b' + 2) (ins b a) = c at *
  all_goals
    have h1 := hs.mate_mate b
    have h2 := hs.mate_mate (b + 1)
    have h3 := hs.mate_mate (b' + 2)
    have h4 := hs.mate_mate (b' + 3)
    have h5 := hs.mate_mate c
    have h6 := hs.mate_ne b
    have h7 := hs.mate_ne (b + 1)
    have h8 := hs.mate_ne (b' + 2)
    have h9 := hs.mate_ne (b' + 3)
    grind [mul_assoc]

/-! ### Elements on the strands -/

/-- Elements put on the strands one after the other are multiplied. -/
theorem attach_attach (m m' : ℕ → A) : (s.attach k m).attach k m' = s.attach k (m' * m) := by
  ext a
  · rfl
  · simp only [attach, Pi.mul_apply, antipode_mul_antidistrib, mul_assoc]

/-- The elements `1` change nothing. -/
theorem attach_one : s.attach k 1 = s := by
  ext a
  · rfl
  · simp [attach]

/-- Elements above a crossing. -/
theorem attach_cross (m : ℕ → A) (b : ℕ) :
    (s.attach k m).cross b = (s.cross b).attach k (m ∘ exch b) := by
  ext a
  · rfl
  · simp only [attach, cross, Function.comp_apply, exch_exch]

/-- Elements at the side of a maximum. -/
theorem attach_cap {m m' : ℕ → A} {b : ℕ} (h1 : m' b = 1) (h2 : m' (b + 1) = 1)
    (h3 : ∀ a, m' (ins b a) = m a) :
    (s.attach k m).cap k g b = (s.cap k g b).attach k m' := by
  have e : ∀ a, a ≠ b → a ≠ b + 1 → m' a = m (del b a) := by
    intro a h4 h5
    rw [← h3]
    congr 1
    unfold ins del; split_ifs <;> omega
  ext a
  · rfl
  · simp only [attach, cap]
    split_ifs with h4 h5
    · simp [h4, h1, h2]
    · simp [h5, h1, h2]
    · rw [e a h4 h5, h3]

/-- Elements at the side of a minimum. -/
theorem attach_cup (hs : Valid k g N s) {m : ℕ → A} {b : ℕ} (h1 : m b = 1) (h2 : m (b + 1) = 1)
    (hl : s.mate b ≠ b + 1) :
    (s.attach k m).cup g b = (s.cup g b).attach k (m ∘ ins b) := by
  have e : ∀ z, z ≠ b → z ≠ b + 1 → ins b (del b z) = z := by
    intro z h4 h5; unfold ins del; split_ifs <;> omega
  ext a
  · rfl
  · simp only [attach, cup, join, Function.comp_apply]
    generalize ins b a = c
    by_cases h5 : s.mate c = b
    · have h6 : s.mate (b + 1) ≠ b := fun h =>
        hl ((congrArg s.mate h).symm.trans (hs.mate_mate (b + 1)))
      simp [h5, h1, h2, e _ h6 (hs.mate_ne (b + 1)), mul_assoc]
    · by_cases h6 : s.mate c = b + 1
      · simp [h6, h1, h2, e _ (hs.mate_ne b) hl, mul_assoc]
      · simp only [h5, h6, if_false, e _ h5 h6]

/-! ### Another product on an arc -/

/-- A product may be given from either end of its arc. -/
theorem put_mate (hg : IsPivotalElem k g) (hs : Valid k g N s) (p : ℕ) (y : A) :
    s.put k g p y = s.put k g (s.mate p) (antipode k (y * g)) := by
  have h1 := hs.mate_ne p
  have h2 := hs.mate_mate p
  have h3 := antipode_antipode_mul_mul hg y
  ext a
  · rfl
  · simp only [put]
    grind

/-- Another product on an arc above a crossing. -/
theorem put_cross (p : ℕ) (y : A) (b : ℕ) :
    (s.put k g p y).cross b = (s.cross b).put k g (exch b p) y := by
  have e : ∀ a c, exch b a = c ↔ a = exch b c := fun a c =>
    ⟨fun h => by rw [← h, exch_exch], fun h => by rw [h, exch_exch]⟩
  ext a
  · rfl
  · simp only [put, cross, exch_exch, e]

/-- Another product on an arc at the side of a maximum. -/
theorem put_cap (p : ℕ) (y : A) (b : ℕ) :
    (s.put k g p y).cap k g b = (s.cap k g b).put k g (ins b p) y := by
  have e1 : ∀ a, del b (ins b a) = a := fun a => by unfold ins del; split_ifs <;> omega
  have e2 : ∀ a, ins b a ≠ b ∧ ins b a ≠ b + 1 := fun a => by unfold ins; split_ifs <;> omega
  have e3 : ∀ a c, a ≠ b → a ≠ b + 1 → (del b a = c ↔ a = ins b c) := fun a c => by
    unfold ins del; split_ifs <;> omega
  ext a
  · rfl
  · have h1 := e2 p
    have h2 := e2 (s.mate p)
    simp only [put, cap, h1.1, h1.2, if_false, e1]
    grind

/-- Another product on an arc above a minimum. -/
theorem put_cup (hg : IsPivotalElem k g) (hs : Valid k g N s) {b : ℕ} (hl : s.mate b ≠ b + 1)
    {p : ℕ} (h1 : p ≠ b) (h2 : p ≠ b + 1) (y : A) :
    (s.put k g p y).cup g b = (s.cup g b).put k g (del b p)
      (if s.mate p = b then s.word (b + 1) * g * y else if s.mate p = b + 1 then s.word b * y
        else y) := by
  have e1 : ∀ z, z ≠ b → z ≠ b + 1 → ins b (del b z) = z := by
    intro z h4 h5; unfold ins del; split_ifs <;> omega
  have e2 : ∀ z, ins b z ≠ b ∧ ins b z ≠ b + 1 := by
    intro z; unfold ins; split_ifs <;> omega
  have e3 : ∀ a, del b (ins b a) = a := fun a => by unfold ins del; split_ifs <;> omega
  have i1 := hs.mate_mate b
  have i2 := hs.mate_mate (b + 1)
  have i3 := hs.mate_mate p
  have i4 := hs.mate_ne b
  have i5 := hs.mate_ne (b + 1)
  have i6 := hs.mate_ne p
  have i7 : s.mate (b + 1) ≠ b := fun h => hl ((congrArg s.mate h).symm.trans i2)
  have h7 := hs.word_mate b
  have h8 := hs.word_mate (b + 1)
  have h9 : antipode k (s.word (b + 1) * g * y * g) =
      antipode k (y * g) * antipode k (s.word (b + 1) * g) := by
    simp only [antipode_mul_antidistrib, mul_assoc]
  have h10 : antipode k (s.word b * y * g) =
      antipode k (y * g) * g * antipode k (s.word b * g) := by
    simp only [antipode_mul_antidistrib, mul_assoc]
    rw [← mul_assoc g, hg.mul_antipode_cancel, one_mul]
  ext a
  · rfl
  · simp only [put, cup, join, e1 _ h1 h2]
    obtain ⟨h3, h4⟩ := e2 a
    have h5 := hs.mate_mate (ins b a)
    have h6 := e3 a
    have h7 : a = del b p ↔ ins b a = p := by grind
    have h7' : ∀ z, z ≠ b → z ≠ b + 1 → (a = del b z ↔ ins b a = z) := by grind
    simp only [h7]
    grind

/-- Another product on an arc above elements on the strands. -/
theorem put_attach (hg : IsPivotalElem k g) (hs : Valid k g N s) (m : ℕ → A) (p : ℕ) (y : A) :
    (s.put k g p y).attach k m =
      (s.attach k m).put k g p (m (s.mate p) * y * antipode k (m p)) := by
  have h1 := hs.mate_ne p
  have h2 := hs.mate_mate p
  ext a
  · rfl
  · simp only [put, attach]
    by_cases h3 : a = p
    · simp [h3]
    · by_cases h4 : a = s.mate p
      · simp only [h4, h1, if_false, if_true, h2, antipode_mul_antidistrib, hg.antipode_antipode]
        simp only [← mul_assoc, hg.antipode_mul_cancel, one_mul]
      · simp [h3, h4]

/-- Another element on one strand changes the product on its arc. -/
theorem attach_update (hg : IsPivotalElem k g) (hs : Valid k g N s) (m : ℕ → A) (p : ℕ) (y : A) :
    s.attach k (Function.update m p y) =
      (s.attach k m).put k g p (m (s.mate p) * s.word p * antipode k y) := by
  have h1 := hs.mate_ne p
  have h2 := hs.mate_mate p
  ext a
  · rfl
  · simp only [put, attach]
    by_cases h3 : a = p
    · simp [h3, h1]
    · by_cases h4 : a = s.mate p
      · simp only [h4, h1, if_false, if_true, h2, antipode_mul_antidistrib, hg.antipode_antipode,
          Function.update_self, Function.update_of_ne h1, hs.word_mate]
        simp only [← mul_assoc, hg.antipode_mul_cancel, one_mul]
      · have h5 : s.mate a ≠ p := fun h => h4 (by rw [← h, hs.mate_mate])
        simp [h3, h4, h5]

end Arcs

end Supplements.FramedMoves
