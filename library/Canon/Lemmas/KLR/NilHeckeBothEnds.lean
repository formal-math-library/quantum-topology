/-
The idempotents `T_{w₀} x^δ` of a nilHecke ring for the two numberings of the strands.
-/
import Canon.Lemmas.KLR.NilHeckeDual
import Canon.Lemmas.KLR.NilHeckeFlip

/-!
# The idempotents `nilLong * nilStair` of the two numberings

Let `X a`, `T a` satisfy the relations of the nilHecke ring on `n` strands. The idempotent
`nilLong T n * nilStair X n` and the one of the relations read from the other end of the strands
(`KLRAlgebra.IsNilHecke.flip`) each take the other one onto itself, so that their images are
isomorphic (`KLRAlgebra.IsNilHecke.long_mul_stair_absorb_flip`).
-/

namespace KLRAlgebra.IsNilHecke

open MulOpposite

variable {A : Type*} [Ring A] {X T : ℕ → A} {n : ℕ}

/-- The relations of the nilHecke ring hold in the opposite ring for the same dots and
crossings. -/
theorem op (h : IsNilHecke X T n) :
    IsNilHecke (fun a => op (X a)) (fun a => op (T a)) n where
  dot_comm a b ha hb := congrArg MulOpposite.op (h.dot_comm b a hb ha)
  cross_sq a ha := congrArg MulOpposite.op (h.cross_sq a ha)
  cross_comm a b hab hb := congrArg MulOpposite.op (h.cross_comm a b hab hb).symm
  cross_dot a b ha hb h1 h2 := congrArg MulOpposite.op (h.cross_dot a b ha hb h1 h2).symm
  cross_dot_lo a ha := congrArg MulOpposite.op (h.dot_cross_lo a ha)
  dot_cross_lo a ha := congrArg MulOpposite.op (h.cross_dot_lo a ha)
  braid a ha := by
    have h1 := congrArg MulOpposite.op (h.braid a ha)
    simp only [op_mul, ← mul_assoc] at h1
    exact h1

/-- An element that every crossing kills from the left is fixed by the longest crossing
followed on its right by the staircase. -/
theorem nilLong_mul_nilStair_mul (h : IsNilHecke X T n) (y : A)
    (hy : ∀ a, a + 1 < n → T a * y = 0) : nilLong T n * nilStair X n * y = y := by
  have h1 := h.op.mul_nilStair_mul_nilLong le_rfl (MulOpposite.op y) fun a ha =>
    congrArg MulOpposite.op (hy a ha)
  rw [← map_nilStair_of_antiHom MulOpposite.op op_mul op_one h.dot_comm,
    ← h.map_nilLong_of_antiHom MulOpposite.op op_mul op_one] at h1
  have h2 := congrArg MulOpposite.unop h1
  simpa [mul_assoc] using h2

/-- The idempotents `nilLong * nilStair` of the two numberings of the strands: the first, then
the second, gives the second, and the second, then the first, gives the first. -/
theorem long_mul_stair_absorb_flip (h : IsNilHecke X T n) :
    nilLong T n * nilStair X n *
        (nilLong (fun a => -T (n - 2 - a)) n * nilStair (fun a => X (n - 1 - a)) n) =
      nilLong (fun a => -T (n - 2 - a)) n * nilStair (fun a => X (n - 1 - a)) n ∧
    nilLong (fun a => -T (n - 2 - a)) n * nilStair (fun a => X (n - 1 - a)) n *
        (nilLong T n * nilStair X n) = nilLong T n * nilStair X n := by
  have h1 : ∀ a, a + 1 < n → T a * nilLong (fun a => -T (n - 2 - a)) n = 0 := by
    intro a ha
    have h2 := h.flip.cross_mul_nilLong (a := n - 2 - a) (by omega) le_rfl
    simpa [show n - 2 - (n - 2 - a) = a by omega] using h2
  have h3 : ∀ a, a + 1 < n → (fun a => -T (n - 2 - a)) a * nilLong T n = 0 := by
    intro a ha
    simp [h.cross_mul_nilLong (a := n - 2 - a) (by omega) le_rfl]
  refine ⟨?_, ?_⟩
  · rw [← mul_assoc (_ * _), h.nilLong_mul_nilStair_mul _ h1]
  · rw [← mul_assoc (_ * _), h.flip.nilLong_mul_nilStair_mul _ h3]

/-- The idempotent `nilLong * nilStair` squares to itself. -/
theorem long_mul_stair_mul_self (h : IsNilHecke X T n) :
    nilLong T n * nilStair X n * (nilLong T n * nilStair X n) = nilLong T n * nilStair X n := by
  rw [← mul_assoc (_ * _), h.nilLong_mul_nilStair_mul _ fun a ha => h.cross_mul_nilLong ha le_rfl]

end KLRAlgebra.IsNilHecke
