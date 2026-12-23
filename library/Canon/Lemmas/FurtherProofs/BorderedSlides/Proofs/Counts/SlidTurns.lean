/-
Sides of beta curves after a slide.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Joins
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Shells
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Tuples

/-!
# Sides of beta curves after a slide

Up to the first marked face the rows of squares that begin at the square of a slide stay the same
after the slide: between the two curves, beyond the parallel and on both sides of the tip.

## Main results

* `FurtherProofs.BorderedSlides.IsTipSite.turn_pow_src`, `turn_pow_new`, `turn_pow_circle`: the
  darts along these rows.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {M : SquareMap} {a t e : M.Dart} {ι κ : Type} {C : Curves M ι κ}

variable (h : (bare M).CanSlide t e)

/-- One step along an old side. -/
theorem turn_oldDart {x : M.Dart} (hx : ¬ ∃ q, betaEnd t q = M.fA x) :
    turn (slid h) (oldDart h x) = oldDart h (turn M x) := by
  rw [turn_apply, fA_oldDart, sB_oldDart h hx, turn_apply]

/-- One step along the parallel. -/
theorem turn_newDart (x : M.side e) (k : Bool) (h₁ : M.fA x ≠ e) (h₂ : M.fA x ≠ M.sB e) :
    turn (slid h) (newDart h x k) =
      newDart h ⟨turn M x, (sB_mem_side e).2 ((fA_mem_side e).2 x.2)⟩ k := by
  rw [turn_apply, fA_newDart, sB_newDart h _ h₁ h₂]
  rfl

/-- Old darts keep their sign. -/
@[simp]
theorem dartSign_oldDart (x : M.Dart) : dartSign (oldDart h x) = dartSign x := rfl

/-- The sign of a dart beyond the parallel. -/
@[simp]
theorem dartSign_newDart_false (x : M.side e) :
    dartSign (newDart h x false) = dartSign (x : M.Dart) := by
  show (if (M.parity x ^^ false) then (-1 : ℤ) else 1) = _
  rw [Bool.xor_false]
  rfl

/-- The sign of a dart in the strip. -/
@[simp]
theorem dartSign_newDart_true (x : M.side e) :
    dartSign (newDart h x true) = -dartSign (x : M.Dart) := by
  rw [← dartSign_newDart_false h, ← dartSign_fB]
  rfl

/-- The marking of an old dart off the circle. -/
theorem marked_oldDart {x : M.Dart} (hx : x ∉ M.side e) :
    (slid h).marked (oldDart h x) ↔ M.marked x := by
  rw [← placeDart_of_notMem h hx]
  exact slid_marked_old h x

/-- The marking beyond the parallel. -/
theorem marked_newDart_false (x : M.side e) : (slid h).marked (newDart h x false) ↔ M.marked x :=
  Iff.rfl

/-- A side is closed under steps along it. -/
theorem turn_pow_mem_side (x : M.side e) (i : ℕ) : (turn M ^ i) x ∈ M.side e := by
  induction i with
  | zero => exact x.2
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, turn_apply]
    exact (sB_mem_side e).2 ((fA_mem_side e).2 ih)

/-- The dart across the alpha axis is an end of the first edge only when the side closes up. -/
theorem fA_turn_pow_ne (a : M.Dart) {i : ℕ} (hne : (turn M ^ (i + 1)) a ≠ a) :
    M.fA ((turn M ^ i) a) ≠ a ∧ M.fA ((turn M ^ i) a) ≠ M.sB a ∧
      M.fA ((turn M ^ i) a) ≠ M.fB a ∧ M.fA ((turn M ^ i) a) ≠ M.sB (M.fB a) := by
  have h1 : M.fA ((turn M ^ i) a) = M.sB ((turn M ^ (i + 1)) a) := by
    rw [pow_succ', Equiv.Perm.mul_apply, turn_apply, M.sB_sB]
  have h2 := dartSign_turn_pow (i + 1) a
  have h3 := dartSign_eq a
  rw [h1]
  refine ⟨fun h => ?_, fun h => hne (M.sB_injective h), fun h => ?_, fun h => ?_⟩
  · have := congrArg dartSign h
    rw [dartSign_sB] at this
    omega
  · refine turn_zpow_ne (i + 1 : ℕ) a ?_
    rw [zpow_natCast, ← h, M.sB_sB]
  · have := congrArg dartSign (M.sB_injective h)
    rw [dartSign_fB] at this
    omega

/-- **Along the curve that is slid**, from the square. -/
theorem turn_pow_src (ha : a = t ∨ a = M.sB t) {i : ℕ}
    (hne : ∀ j < i, (turn M ^ (j + 1)) a ≠ a) :
    (turn (slid h) ^ i) (oldDart h a) = oldDart h ((turn M ^ i) a) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih fun j hj => hne j (by omega), turn_oldDart,
      ← Equiv.Perm.mul_apply, ← pow_succ']
    have h1 := fA_turn_pow_ne a (hne i (by omega))
    rintro ⟨⟨b, k⟩, hq⟩
    rcases ha with rfl | rfl <;> cases b <;> cases k <;> simp [betaEnd, ← M.sB_fB] at hq h1 <;>
      simp [← hq] at h1

/-- **Along the parallel**, from the gap. -/
theorem turn_pow_new (b k : Bool) {i : ℕ}
    (hne : ∀ j < i, (turn M ^ (j + 1)) (slideEnd e b : M.Dart) ≠ slideEnd e b) :
    (turn (slid h) ^ i) (newDart h (slideEnd e b) k) =
      newDart h ⟨(turn M ^ i) (slideEnd e b), turn_pow_mem_side _ i⟩ k := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h1 := fA_turn_pow_ne _ (hne i (by omega))
    rw [pow_succ', Equiv.Perm.mul_apply, ih fun j hj => hne j (by omega), turn_newDart]
    · congr 2
      rw [pow_succ', Equiv.Perm.mul_apply]
    · cases b
      exacts [h1.1, by simpa [slideEnd] using h1.2.1]
    · cases b
      exacts [h1.2.1, h1.1]

/-- **Along the circle.** -/
theorem turn_pow_circle (C : Curves M ι κ) (hb : C.beta t ≠ C.beta e) {x : M.Dart}
    (hx : C.beta x = C.beta e) (i : ℕ) :
    (turn (slid h) ^ i) (oldDart h x) = oldDart h ((turn M ^ i) x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, turn_oldDart, ← Equiv.Perm.mul_apply, ← pow_succ']
    rintro ⟨q, hq⟩
    have h1 := beta_betaEnd (t := t) C q
    rw [hq, C.beta_fA, beta_turn_pow, hx] at h1
    exact hb h1.symm

end FurtherProofs.BorderedSlides
