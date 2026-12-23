/-
The signature of a form with one more unit on the diagonal.
-/
import Canon.Lemmas.Inertia.Gram

/-!
# One more unit on the diagonal

A crosscap adds an entry `±1` on the diagonal of the matrix of the form of a surface.

## Main results

* `Matrix.signature_fromBlocks_unit`.
-/

namespace Matrix

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- One more block of size one with entry a unit changes the signature by that entry. -/
theorem signature_fromBlocks_unit (A : Matrix k k ℝ) {e : ℤ} (he : e = 1 ∨ e = -1) :
    (fromBlocks A 0 0 (diagonal fun _ : Unit => (e : ℝ))).signature = A.signature + e := by
  have h : ∀ x : ℝ, ((diagonal fun _ : Unit => x).posInertia = if 0 < x then 1 else 0) ∧
      ((diagonal fun _ : Unit => x).negInertia = if x < 0 then 1 else 0) := fun x => by
    constructor <;> split_ifs with hx <;>
      simp [posInertia_diagonal, negInertia_diagonal, Fintype.card_subtype, hx]
  simp only [Matrix.signature, posInertia_fromBlocks_zero, negInertia_fromBlocks_zero, (h _).1,
    (h _).2]
  rcases he with rfl | rfl <;> norm_num
  all_goals ring

end Matrix
