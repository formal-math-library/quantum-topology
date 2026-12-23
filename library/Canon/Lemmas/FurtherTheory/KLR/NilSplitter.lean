/-
The splitter of two divided powers in rings with the relations of the nilHecke ring.
-/
import Canon.Lemmas.KLR.NilHeckeFlip
import Mathlib.Algebra.Ring.Opposite

/-!
# Splitting the idempotent of a divided power

Let `X r`, `T r` satisfy the relations of the nilHecke ring on `a + b` strands.  The idempotent of
the divided power of `a + b` strands is the dots staircase times the crossing of all the strands,
and the blocks of the first `a` and of the last `b` strands have such idempotents too.

* `FurtherTheory.splitter`: the element that leads from the big idempotent to the two blocks.
* `FurtherTheory.idem_mul_dots_mul_splitter`: followed by `b` dots on each strand of the first
  block and by the big idempotent it gives the big idempotent back.
-/

open KLRAlgebra MulOpposite

namespace FurtherTheory

variable {A : Type*} [Ring A] {X T : ℕ → A} {n : ℕ}

/-- The relations of the nilHecke ring hold for fewer strands. -/
theorem isNilHecke_mono (h : IsNilHecke X T n) {m : ℕ} (hm : m ≤ n) : IsNilHecke X T m where
  dot_comm a b ha hb := h.dot_comm a b (by omega) (by omega)
  cross_sq a ha := h.cross_sq a (by omega)
  cross_comm a b hab hb := h.cross_comm a b hab (by omega)
  cross_dot a b ha hb := h.cross_dot a b (by omega) (by omega)
  cross_dot_lo a ha := h.cross_dot_lo a (by omega)
  dot_cross_lo a ha := h.dot_cross_lo a (by omega)
  braid a ha := h.braid a (by omega)

/-- The relations of the nilHecke ring hold for the strands from a given one on. -/
theorem isNilHecke_shift {a b : ℕ} (h : IsNilHecke X T (a + b)) :
    IsNilHecke (fun r => X (a + r)) (fun r => T (a + r)) b where
  dot_comm r s hr hs := h.dot_comm _ _ (by omega) (by omega)
  cross_sq r hr := h.cross_sq _ (by omega)
  cross_comm r s hrs hs := h.cross_comm _ _ (by omega) (by omega)
  cross_dot r s hr hs h₁ h₂ := h.cross_dot _ _ (by omega) (by omega) (by omega) (by omega)
  cross_dot_lo r hr := h.cross_dot_lo (a + r) (by omega)
  dot_cross_lo r hr := h.dot_cross_lo (a + r) (by omega)
  braid r hr := h.braid (a + r) (by omega)

/-- The relations of the nilHecke ring hold in the opposite ring. -/
theorem isNilHecke_op (h : IsNilHecke X T n) :
    IsNilHecke (fun r => op (X r)) (fun r => op (T r)) n where
  dot_comm a b ha hb := congrArg op (h.dot_comm b a hb ha)
  cross_sq a ha := congrArg op (h.cross_sq a ha)
  cross_comm a b hab hb := congrArg op (h.cross_comm a b hab hb).symm
  cross_dot a b ha hb h₁ h₂ := congrArg op (h.cross_dot a b ha hb h₁ h₂).symm
  cross_dot_lo a ha := congrArg op (h.dot_cross_lo a ha)
  dot_cross_lo a ha := congrArg op (h.cross_dot_lo a ha)
  braid a ha := by simp only [← op_mul, ← mul_assoc, h.braid a ha]

/-- The crossing of all the strands is killed by a further crossing on the left. -/
theorem cross_mul_nilLong (h : IsNilHecke X T n) {a : ℕ} (ha : a + 1 < n) :
    T a * nilLong T n = 0 := by
  have h' := (isNilHecke_op h).nilLong_mul_cross ha le_rfl
  rw [← h.map_nilLong_of_antiHom op (fun _ _ => rfl) rfl] at h'
  exact op_injective h'

/-- An element killed by the crossings on its left absorbs the staircase followed by the crossing
of all the strands. -/
theorem nilLong_mul_nilStair_mul (h : IsNilHecke X T n) (L : A)
    (hL : ∀ a, a + 1 < n → T a * L = 0) : nilLong T n * (nilStair X n * L) = L := by
  have h' := (isNilHecke_op h).mul_nilStair_mul_nilLong le_rfl (op L)
    fun a ha => congrArg op (hL a ha)
  rw [← h.map_nilLong_of_antiHom op (fun _ _ => rfl) rfl,
    ← map_nilStair_of_antiHom op (fun _ _ => rfl) rfl h.dot_comm] at h'
  exact op_injective h'

/-- An element that commutes with the dots commutes with their staircase. -/
theorem commute_nilStair {y : A} {m : ℕ} (hy : ∀ r, r < m → Commute y (X r)) :
    Commute y (nilStair X m) := by
  have hd : ∀ j, j ≤ m → Commute y (nilDots X j) := fun j hj => by
    induction j with
    | zero => exact Commute.one_right y
    | succ j ih => exact (ih (by omega)).mul_right (hy j (by omega))
  induction m with
  | zero => exact Commute.one_right y
  | succ m ih =>
    exact (hd m (by omega)).mul_right
      (ih (fun r hr => hy r (by omega)) fun j hj => hd j (by omega))

/-- An element that commutes with the crossings commutes with the crossing of all the strands. -/
theorem commute_nilLong {y : A} {m : ℕ} (hy : ∀ r, r + 1 < m → Commute y (T r)) :
    Commute y (nilLong T m) := by
  have hc : ∀ j, j < m → Commute y (nilCyc T j) := fun j hj => by
    induction j with
    | zero => exact Commute.one_right y
    | succ j ih => exact (hy j hj).mul_right (ih (by omega))
  induction m with
  | zero => exact Commute.one_right y
  | succ m ih =>
    exact (ih (fun r hr => hy r (by omega)) fun j hj => hc j (by omega)).mul_right
      (hc m (by omega))

section Splitter

variable {a b : ℕ}

/-- The staircase of `a + b` strands: the staircases of the two blocks and `b` further dots on each
strand of the first one. -/
theorem nilStair_add (h : IsNilHecke X T (a + b)) :
    nilDots X a ^ b * (nilStair X a * nilStair (fun r => X (a + r)) b) = nilStair X (a + b) := by
  have hp : ∀ c, nilDots X a ^ c * nilStair X a =
      ((List.range a).map fun r => X r ^ (a - 1 - r + c)).prod := fun c => by
    induction c with
    | zero => simp [nilStair_eq_prod X (a + b) h.dot_comm a (by omega)]
    | succ c ih =>
      rw [pow_succ', mul_assoc, ih, ← prod_pow_succ_eq X (a + b) h.dot_comm _ a (by omega)]
      rfl
  rw [← mul_assoc, hp, nilStair_eq_prod X (a + b) h.dot_comm (a + b) le_rfl,
    nilStair_eq_prod (fun r => X (a + r)) b (isNilHecke_shift h).dot_comm b le_rfl,
    List.range_add, List.map_append, List.prod_append, List.map_map]
  congr 2
  · refine List.map_congr_left fun r hr => ?_
    have := List.mem_range.1 hr
    congr 1
    omega
  · refine List.map_congr_left fun r hr => ?_
    have := List.mem_range.1 hr
    show _ = X (a + r) ^ (a + b - 1 - (a + r))
    congr 1
    omega

/-- The idempotent of a block of `a` strands next to a block of `b` strands. -/
abbrev blockPair (X T : ℕ → A) (a b : ℕ) : A :=
  (nilStair (fun r => X (a + r)) b * nilLong (fun r => T (a + r)) b) * (nilStair X a * nilLong T a)

/-- The splitter: the crossing of all the strands followed by the staircases of the blocks. -/
abbrev splitter (X T : ℕ → A) (a b : ℕ) : A :=
  nilStair X a * nilStair (fun r => X (a + r)) b * nilLong T (a + b)

variable (h : IsNilHecke X T (a + b))

include h

/-- The splitter starts at the idempotent of all the strands. -/
theorem splitter_mul_idem :
    splitter X T a b * (nilStair X (a + b) * nilLong T (a + b)) = splitter X T a b := by
  rw [← mul_assoc]
  refine h.mul_nilStair_mul_nilLong le_rfl _ fun r hr => ?_
  rw [splitter, mul_assoc, h.nilLong_mul_cross hr le_rfl, mul_zero]

/-- The splitter ends at the idempotent of the two blocks. -/
theorem blockPair_mul_splitter : blockPair X T a b * splitter X T a b = splitter X T a b := by
  have h₁ := nilLong_mul_nilStair_mul (isNilHecke_mono h (Nat.le_add_right a b))
    (nilLong T (a + b)) fun r hr => cross_mul_nilLong h (by omega)
  have h₂ := nilLong_mul_nilStair_mul (isNilHecke_shift h)
    (nilLong T (a + b)) fun r hr => cross_mul_nilLong h (by omega)
  have c₁ : Commute (nilLong T a) (nilStair (fun r => X (a + r)) b) :=
    commute_nilStair fun s hs => (commute_nilLong fun r hr =>
      (h.cross_dot r (a + s) (by omega) (by omega) (by omega) (by omega)).symm).symm
  have c₂ : Commute (nilLong (fun r => T (a + r)) b) (nilStair X a) :=
    commute_nilStair fun s hs => (commute_nilLong fun r hr =>
      (h.cross_dot (a + r) s (by omega) (by omega) (by omega) (by omega)).symm).symm
  have c₃ : Commute (nilStair X a) (nilStair (fun r => X (a + r)) b) :=
    commute_nilStair fun s hs => (commute_nilStair fun r hr =>
      h.dot_comm (a + s) r (by omega) (by omega)).symm
  calc
    _ = nilStair (fun r => X (a + r)) b * nilLong (fun r => T (a + r)) b * nilStair X a *
          (nilLong T a * nilStair (fun r => X (a + r)) b) * (nilStair X a * nilLong T (a + b)) := by
      rw [splitter, c₃.eq]
      simp only [mul_assoc]
    _ = nilStair (fun r => X (a + r)) b * (nilLong (fun r => T (a + r)) b * nilStair X a) *
          nilStair (fun r => X (a + r)) b *
            (nilLong T a * (nilStair X a * nilLong T (a + b))) := by
      rw [c₁.eq]
      simp only [mul_assoc]
    _ = nilStair (fun r => X (a + r)) b * nilStair X a *
          (nilLong (fun r => T (a + r)) b *
            (nilStair (fun r => X (a + r)) b * nilLong T (a + b))) := by
      rw [h₁, c₂.eq]
      simp only [mul_assoc]
    _ = _ := by rw [h₂, splitter, c₃.eq]

/-- The idempotent of all the strands absorbs the idempotent of the two blocks. -/
theorem idem_mul_blockPair :
    nilStair X (a + b) * nilLong T (a + b) * blockPair X T a b =
      nilStair X (a + b) * nilLong T (a + b) := by
  have h₀ : ∀ r, r + 1 < a + b → nilStair X (a + b) * nilLong T (a + b) * T r = 0 := fun r hr => by
    rw [mul_assoc, h.nilLong_mul_cross hr le_rfl, mul_zero]
  have h₁ := (isNilHecke_shift h).mul_nilStair_mul_nilLong le_rfl
    (nilStair X (a + b) * nilLong T (a + b)) fun r hr => h₀ _ (by omega)
  have h₂ := h.mul_nilStair_mul_nilLong (Nat.le_add_right a b)
    (nilStair X (a + b) * nilLong T (a + b)) fun r hr => h₀ r (by omega)
  rw [blockPair, ← mul_assoc, ← mul_assoc, ← mul_assoc (_ * _) (nilStair (fun r => X (a + r)) b),
    h₁, h₂]

/-- The splitter, `b` dots on each strand of the first block and the merger compose to the identity
of the divided power. -/
theorem idem_mul_dots_mul_splitter :
    nilStair X (a + b) * nilLong T (a + b) * (nilDots X a ^ b * splitter X T a b) =
      nilStair X (a + b) * nilLong T (a + b) := by
  rw [splitter, ← mul_assoc (nilDots X a ^ b), nilStair_add h]
  exact h.stair_mul_long_mul_self le_rfl

end Splitter

end FurtherTheory
