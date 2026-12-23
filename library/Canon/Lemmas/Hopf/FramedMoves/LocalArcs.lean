/-
The effect of the framed Turaev moves on systems of arcs.
-/
import Canon.Lemmas.Hopf.FramedMoves.Heights

/-!
# The Turaev moves on systems of arcs

The two sides of a Turaev move, with elements on the strands of their crossings, turn a system of
arcs into systems that differ only in the elements on the strands.  This file has one lemma for each
side of each move; the identities of the Hopf algebra that finish the comparison are applied later.
-/

open HopfAlgebra Hopf

namespace Supplements.FramedMoves

namespace Arcs

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {g : A} {N : ℕ} {s : Arcs A}

/-! ### Maxima next to minima -/

/-- A maximum on the left of a strand, and a minimum that joins the two. -/
theorem cap_cup_succ (hg : IsPivotalElem k g) (hs : Valid k g N s) (l : ℕ) :
    (s.cap k g l).cup g (l + 1) = s := by
  have h1 := hg.mul_antipode_cancel
  have h2 := hs.mate_ne l
  have h3 := hs.mate_mate l
  ext a <;> have h4 := hs.mate_ne a <;> have h5 := hs.mate_mate a <;>
    simp only [cap, cup, join] <;> unfold ins del <;> grind

/-- A maximum on the right of a strand, and a minimum that joins the two. -/
theorem cap_succ_cup (hg : IsPivotalElem k g) (hs : Valid k g N s) (l : ℕ) :
    (s.cap k g (l + 1)).cup g l = s := by
  have h1 := hg.antipode_mul_cancel
  have h2 := hs.mate_ne l
  have h3 := hs.mate_mate l
  ext a <;> have h4 := hs.mate_ne a <;> have h5 := hs.mate_mate a <;>
    simp only [cap, cup, join] <;> unfold ins del <;> grind

/-! ### A crossing and a maximum -/

/-- A strand passes through the left end of a maximum on its right, or through the right end of a
maximum on its left. -/
theorem cap_succ_cross (l : ℕ) : (s.cap k g (l + 1)).cross l = (s.cap k g l).cross (l + 1) := by
  have e1 : ∀ a, exch l a = l + 1 ↔ a = l := by intro a; unfold exch; split_ifs <;> omega
  have e2 : ∀ a, exch l a = l + 2 ↔ a = l + 2 := by intro a; unfold exch; split_ifs <;> omega
  have e3 : ∀ a, exch (l + 1) a = l ↔ a = l := by intro a; unfold exch; split_ifs <;> omega
  have e4 : ∀ a, exch (l + 1) a = l + 1 ↔ a = l + 2 := by intro a; unfold exch; split_ifs <;> omega
  have e5 : ∀ a, a ≠ l → a ≠ l + 2 → del (l + 1) (exch l a) = del l (exch (l + 1) a) := by
    intro a; unfold exch del; split_ifs <;> omega
  have e6 : ∀ z, exch l (ins (l + 1) z) = exch (l + 1) (ins l z) := by
    intro z; unfold exch ins; split_ifs <;> omega
  have e7 : exch l (l + 2) = l + 2 := (e2 _).2 rfl
  have e8 : exch l (l + 1) = l := by unfold exch; split_ifs <;> omega
  have e9 : exch (l + 1) (l + 1) = l + 2 := by unfold exch; split_ifs <;> omega
  have e10 : exch (l + 1) l = l := (e3 _).2 rfl
  ext a <;> simp only [cap, cross, e1, e2, e3, e4] <;> grind

/-- An element at the right end of a maximum may be moved to its left end, with the antipode. -/
theorem cap_slide (hg : IsPivotalElem k g) {m m' : ℕ → A} {l : ℕ} (h1 : m l = 1)
    (h2 : m' l = antipode k (m (l + 1))) (h3 : m' (l + 1) = 1)
    (h4 : ∀ a, a ≠ l → a ≠ l + 1 → m' a = m a) :
    (s.cap k g l).attach k m = (s.cap k g l).attach k m' := by
  have h5 : antipode k g * antipode k (antipode k (m (l + 1))) = m (l + 1) * antipode k g := by
    rw [hg.antipode_antipode, ← mul_assoc, ← mul_assoc, hg.antipode_mul_cancel, one_mul]
  have e : ∀ z, ins l z ≠ l ∧ ins l z ≠ l + 1 := by intro z; unfold ins; split_ifs <;> omega
  ext a
  · rfl
  · simp only [cap, attach]
    by_cases h6 : a = l
    · simp [h6, h1, h2, h3, h5]
    · by_cases h7 : a = l + 1
      · simp [h7, h1, h2, h3]
      · simp only [h6, h7, if_false, h4 _ (e _).1 (e _).2, h4 a h6 h7]

/-- A strand passes through the left or through the right end of a maximum, with the element `x` on
it and the element `y` at the right end of the maximum. -/
theorem cap_turn (hg : IsPivotalElem k g) (l : ℕ) (x y : A) :
    ((s.cap k g (l + 1)).attach k (two l x (antipode k y))).cross l =
      ((s.cap k g l).attach k (two (l + 1) y x)).cross (l + 1) := by
  have h1 : (s.cap k g l).attach k (two (l + 1) y x) = (s.cap k g l).attach k
      fun a => if a = l then antipode k y else if a = l + 2 then x else 1 := by
    refine cap_slide hg (two_ne y x (by omega) (by omega)) ?_ ?_ fun a h1 h2 => ?_ <;>
      simp_all [two]
  rw [h1, attach_cross, attach_cross, cap_succ_cross]
  congr 1
  funext a
  simp only [Function.comp_apply, two, exch]
  split_ifs <;> first | omega | rfl

/-! ### The first move -/

/-- A curl on the right of a strand, with the element `x` on the strand and the element `y` on the
left leg of the maximum where these cross. -/
theorem curl (hs : Valid k g N s) (l : ℕ) (x y : A) :
    (((s.cap k g (l + 1)).attach k (two l x y)).cross l).cup g (l + 1) =
      s.attach k (Function.update 1 l (y * g * x)) := by
  have h2 := hs.mate_ne l
  have h3 := hs.mate_mate l
  ext a
  · have h5 := hs.mate_ne a
    have h6 := hs.mate_mate a
    simp only [cap, cup, join, cross, attach]
    unfold ins del exch
    grind
  · have e1 : exch l l = l + 1 := by unfold exch; split_ifs <;> omega
    have e2 : exch l (l + 1) = l := by unfold exch; split_ifs <;> omega
    have e3 : exch l (l + 2) = l + 2 := by unfold exch; split_ifs <;> omega
    have e4 : del (l + 1) l = l := by unfold del; split_ifs <;> omega
    have e5 : ins (l + 1) l = l := by unfold ins; split_ifs <;> omega
    have e6 : ∀ z, z ≠ l → exch l (ins (l + 1) z) = ins (l + 1) z := by
      intro z; unfold exch ins; split_ifs <;> omega
    have e7 : ∀ z, del (l + 1) (ins (l + 1) z) = z := by
      intro z; unfold del ins; split_ifs <;> omega
    have e8 : ∀ z, ins (l + 1) z ≠ l + 1 ∧ ins (l + 1) z ≠ l + 2 := by
      intro z; unfold ins; split_ifs <;> omega
    have e9 : ∀ z, ins (l + 1) z = l ↔ z = l := by
      intro z; unfold ins; split_ifs <;> omega
    have e10 : l ≠ l + 1 + 1 := by omega
    by_cases h7 : a = l
    · subst h7
      simp [cap, cup, join, cross, attach, two, e1, e2, e3, e4, e5, e8, e9, e10, e10.symm, h2,
        antipode_mul_antidistrib, mul_assoc]
    · by_cases h8 : s.mate a = l <;>
        simp [cap, cup, join, cross, attach, two, e1, e2, e3, e4, e5, e6, e7, e8, e9, h7, h8,
          mul_assoc]

/-! ### The second move -/

/-- Two crossings of the same two strands. -/
theorem pass_pass_self (b : ℕ) (x y x' y' : A) :
    (((s.attach k (two b x y)).cross b).attach k (two b x' y')).cross b =
      s.attach k (two b (y' * x) (x' * y)) := by
  have h : ((s.attach k (two b x y)).cross b).cross b = s.attach k (two b x y) := by
    ext a <;> simp only [cross, exch_exch]
  rw [attach_cross (two b x' y'), h, attach_attach]
  congr 1
  funext a
  simp only [Function.comp_apply, Pi.mul_apply, two, exch]
  split_ifs <;> first | omega | simp

/-! ### The third move -/

/-- The elements `x`, `y`, `z` at the places `l`, `l + 1`, `l + 2`, and `1` at the other places. -/
def three (l : ℕ) (x y z : A) (a : ℕ) : A :=
  if a = l then x else if a = l + 1 then y else if a = l + 2 then z else 1

/-- The exchanges of three neighbouring places. -/
theorem exch_triple (l : ℕ) : exch l l = l + 1 ∧ exch l (l + 1) = l ∧ exch l (l + 2) = l + 2 ∧
    exch (l + 1) l = l ∧ exch (l + 1) (l + 1) = l + 2 ∧ exch (l + 1) (l + 2) = l + 1 ∧
    ∀ a, a = l ∨ a = l + 1 ∨ a = l + 2 ∨
      (a ≠ l ∧ a ≠ l + 1 ∧ a ≠ l + 2 ∧ exch l a = a ∧ exch (l + 1) a = a) := by
  unfold exch
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun a => ?_⟩ <;> split_ifs <;> omega

/-- Three crossings of three strands, the first and the last on the left. -/
theorem pass_left (l : ℕ) (x₁ y₁ x₂ y₂ x₃ y₃ : A) :
    (((((s.attach k (two l x₁ y₁)).cross l).attach k (two (l + 1) x₂ y₂)).cross
      (l + 1)).attach k (two l x₃ y₃)).cross l =
      (((s.attach k (three l (x₂ * x₁) (x₃ * y₁) (y₃ * y₂))).cross l).cross (l + 1)).cross l := by
  simp only [attach_cross, attach_attach]
  congr 1
  funext a
  obtain ⟨f1, f2, f3, f4, f5, f6, key⟩ := exch_triple l
  have h0 : l ≠ l + 1 + 1 := by omega
  rcases key a with rfl | rfl | rfl | ⟨h1, h2, h3, h4, h5⟩ <;> simp [two, three, *]

/-- Three crossings of three strands, the first and the last on the right. -/
theorem pass_right (l : ℕ) (x₁ y₁ x₂ y₂ x₃ y₃ : A) :
    (((((s.attach k (two (l + 1) x₁ y₁)).cross (l + 1)).attach k (two l x₂ y₂)).cross
      l).attach k (two (l + 1) x₃ y₃)).cross (l + 1) =
      (((s.attach k (three l (x₃ * x₂) (y₃ * x₁) (y₂ * y₁))).cross l).cross (l + 1)).cross l := by
  have h : ((s.cross (l + 1)).cross l).cross (l + 1) = ((s.cross l).cross (l + 1)).cross l := by
    have e : ∀ a, exch (l + 1) (exch l (exch (l + 1) a)) = exch l (exch (l + 1) (exch l a)) := by
      intro a
      unfold exch; split_ifs <;> omega
    ext a <;> simp only [cross, e]
  simp only [attach_cross, attach_attach, h]
  congr 1
  funext a
  obtain ⟨f1, f2, f3, f4, f5, f6, key⟩ := exch_triple l
  have h0 : l ≠ l + 1 + 1 := by omega
  rcases key a with rfl | rfl | rfl | ⟨h1, h2, h3, h4, h5⟩ <;> simp [two, three, *]

end Arcs

end Supplements.FramedMoves
