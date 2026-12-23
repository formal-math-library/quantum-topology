/-
Frames whose covectors are scaled by units.
-/
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.FurtherProofs.KnotContact.Point.Frame
import Canon.Lemmas.FurtherProofs.KnotContact.Point.StrandCycle
import Mathlib.Data.List.GetD
import Mathlib.Data.List.ReduceOption

/-!
# Scaled frames

The covectors of a frame may be multiplied by units that commute with the meridian, and the vectors
by their inverses.  Braids move the units along their strands.  So a frame that changes from block
to block by letters and units is moved by the whole word, and the units add up along the strands.

## Main definitions

* `KnotContact.Cord.scaleFrame χ c F`: the frame `F`, scaled by the values of `χ` at `c`.

## Main results

* `KnotContact.Cord.IsPairing.moveWord_scaleFrame`: moves of a scaled frame.
* `KnotContact.Cord.IsPairing.eq_scaleFrame_moveWord`: frames along the blocks of a word.
-/

open Multiplicative MulOpposite Braid

namespace KnotContact.Cord

variable {R M N Γ : Type} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module Rᵐᵒᵖ N]
  [CommGroup Γ] {τ : Multiplicative (ℤ × ℤ) →* R} {μ : M →+ N →+ R} {n : ℕ} (χ : Γ →* Rˣ)

/-- The frame with its covectors multiplied by `χ (c i)` and its vectors by the inverses. -/
def scaleFrame (c : Fin n → Γ) (F : (Fin n → M) × (Fin n → N)) : (Fin n → M) × (Fin n → N) :=
  (fun i => (χ (c i) : R) • F.1 i, fun i => op (χ (c i)⁻¹ : R) • F.2 i)

variable {χ}

/-- Frames are scaled twice. -/
theorem scaleFrame_scaleFrame (c d : Fin n → Γ) (F : (Fin n → M) × (Fin n → N)) :
    scaleFrame χ c (scaleFrame χ d F) = scaleFrame χ (fun i => c i * d i) F := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp only [scaleFrame, smul_smul, map_mul, Units.val_mul]
  · simp only [scaleFrame, smul_smul, ← op_mul, ← Units.val_mul, ← map_mul, mul_inv_rev]

/-- A letter moves a scaled frame. -/
theorem IsPairing.moveLetter_scaleFrame (h : IsPairing μ)
    (hχ : ∀ γ, Commute (χ γ : R) (τ (ofAdd (0, -1)))) (a : Fin (n - 1) × Bool) (c : Fin n → Γ)
    (F : (Fin n → M) × (Fin n → N)) :
    moveLetter τ μ a (scaleFrame χ c F) =
      scaleFrame χ (c ∘ BraidGroup.adjSwap n a.1) (moveLetter τ μ a F) := by
  obtain ⟨i, s⟩ := a
  have hi := i.isLt
  let p : Fin n := ⟨i.val, by omega⟩
  let q : Fin n := ⟨i.val + 1, by omega⟩
  have hpq : p ≠ q := by simp [p, q, Fin.ext_iff]
  have hp : BraidGroup.adjSwap n i p = q := Equiv.swap_apply_left p q
  have hq : BraidGroup.adjSwap n i q = p := Equiv.swap_apply_right p q
  have hpq' {k : Fin n} (h1 : k ≠ p) (h2 : k ≠ q) : BraidGroup.adjSwap n i k = k :=
    Equiv.swap_apply_of_ne_of_ne h1 h2
  have h1 (γ : Γ) : op (χ γ : R) * op (((χ γ)⁻¹ : Rˣ) : R) = 1 := by
    rw [← op_mul, Units.inv_mul, op_one]
  have h2 (γ : Γ) : ((χ γ)⁻¹ : Rˣ) * (τ (ofAdd (0, -1)) * χ γ) = τ (ofAdd (0, -1)) := by
    rw [← (hχ γ).eq, Units.inv_mul_cancel_left]
  have h3 (γ : Γ) : op (χ γ : R) * (op (τ (ofAdd (0, -1))) * op (((χ γ)⁻¹ : Rˣ) : R)) =
      op (τ (ofAdd (0, -1))) := by
    rw [← op_mul, ← op_mul, mul_assoc, h2]
  have key (k : Fin n) : (moveLetter τ μ (i, s) (scaleFrame χ c F)).1 k =
        (scaleFrame χ (c ∘ BraidGroup.adjSwap n i) (moveLetter τ μ (i, s) F)).1 k ∧
      (moveLetter τ μ (i, s) (scaleFrame χ c F)).2 k =
        (scaleFrame χ (c ∘ BraidGroup.adjSwap n i) (moveLetter τ μ (i, s) F)).2 k := by
    rcases eq_or_ne k p with rfl | hkp
    · cases s <;> simp [moveLetter, scaleFrame, hp, h.smul_left, h.smul_right, smul_smul, mul_assoc,
        p, q, h1, h2, smul_add, smul_sub]
    rcases eq_or_ne k q with rfl | hkq
    · cases s <;> simp [moveLetter, scaleFrame, hq, h.smul_left, h.smul_right, smul_smul, mul_assoc,
        p, q, h3, smul_add, smul_sub]
    · have h6 : k.val ≠ i.val := fun h => hkp (Fin.ext h)
      have h7 : k.val ≠ i.val + 1 := fun h => hkq (Fin.ext h)
      cases s <;> simp [moveLetter, scaleFrame, hpq' hkp hkq, h6, h7, Fin.ext_iff]
  exact Prod.ext (funext fun k => (key k).1) (funext fun k => (key k).2)

/-- **Moves of a scaled frame.** -/
theorem IsPairing.moveWord_scaleFrame (h : IsPairing μ)
    (hχ : ∀ γ, Commute (χ γ : R) (τ (ofAdd (0, -1)))) (w : List (Fin (n - 1) × Bool))
    (c : Fin n → Γ) (F : (Fin n → M) × (Fin n → N)) :
    moveWord τ μ w (scaleFrame χ c F) = scaleFrame χ (c ∘ strandPerm w) (moveWord τ μ w F) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    show moveLetter τ μ a (moveWord τ μ w (scaleFrame χ c F)) = _
    rw [ih, h.moveLetter_scaleFrame hχ]
    rfl

/-- **Frames along the blocks of a word**: each is the next one, moved by the letter of the block,
if there is one, and scaled. -/
theorem IsPairing.eq_scaleFrame_moveWord (h : IsPairing μ)
    (hχ : ∀ γ, Commute (χ γ : R) (τ (ofAdd (0, -1)))) {β : List (Option (Fin (n - 1) × Bool))}
    {F : ℕ → (Fin n → M) × (Fin n → N)} {c : ℕ → Fin n → Γ} {L : ℕ}
    (hF : ∀ r < L, F r = scaleFrame χ (c r)
      ((β.getD r none).elim (F (r + 1)) fun g => moveLetter τ μ g (F (r + 1)))) :
    F 0 = scaleFrame χ (fun i => ∏ r ∈ Finset.range L, c r (strandPerm (β.take r).reduceOption i))
      (moveWord τ μ (β.take L).reduceOption (F L)) := by
  induction L with
  | zero =>
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [scaleFrame, moveWord]
  | succ L ih =>
    have h1 : moveWord τ μ (β.take (L + 1)).reduceOption (F (L + 1)) =
        moveWord τ μ (β.take L).reduceOption
          ((β.getD L none).elim (F (L + 1)) fun g => moveLetter τ μ g (F (L + 1))) := by
      rcases lt_or_ge L β.length with hL | hL
      · rw [List.take_succ_eq_append_getElem hL, List.getD_eq_getElem _ _ hL]
        cases hg : β[L] with
        | none => simp [List.reduceOption_append]
        | some g => simp [List.reduceOption_append, moveWord]
      · rw [List.take_of_length_le hL, List.take_of_length_le (by omega),
          List.getD_eq_default _ _ hL]
        rfl
    rw [ih fun r hr => hF r (by omega), hF L (by omega), h.moveWord_scaleFrame hχ,
      scaleFrame_scaleFrame, h1]
    congr 1
    funext i
    rw [Finset.prod_range_succ]
    rfl

/-- **Functions on one cycle** with the product one are quotients. -/
theorem exists_apply_eq_mul {π : Equiv.Perm (Fin n)} (hπ : ∀ i j, π.SameCycle i j) {d : Fin n → Γ}
    (hd : ∏ i, d i = 1) : ∃ c : Fin n → Γ, ∀ i, c (π i) = d i * c i := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨d, fun i => i.elim0⟩
  · obtain ⟨c, -, hc⟩ := exists_apply_eq hπ (k := ⟨0, hn⟩) (f := fun i x => d i * x)
      (P := fun j => ∏ i ∈ Finset.range j, d (π^[i] ⟨0, hn⟩))
      (fun j => Finset.prod_range_succ_comm _ _) ((prod_iterate hπ).trans hd)
    exact ⟨c, hc⟩

end KnotContact.Cord
