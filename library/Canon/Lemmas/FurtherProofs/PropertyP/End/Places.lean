/-
The slices which contain the surfaces of a list of maps to the circle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Words

/-!
# Surfaces in slices

The surfaces of a list of maps of a slab to the circle lie in slices at increasing times.

## Main definitions

* `FurtherProofs.PropertyP.sliceTime`: the times.

## Main results

* `FurtherProofs.PropertyP.Slab.time_eq_of_mem_zeros_places`
-/

open scoped Quaternion
open Set

noncomputable section

/-- The smooth transition takes the value one half only in the middle. -/
theorem Real.eq_half_of_smoothTransition_eq_half {x : ℝ} (h : Real.smoothTransition x = 1 / 2) :
    x = 1 / 2 := by
  have h1 := Real.smoothTransition.pos_denom x
  have h2 : expNegInvGlue x = expNegInvGlue (1 - x) := by
    rw [Real.smoothTransition, div_eq_div_iff h1.ne' two_ne_zero] at h
    linarith
  have h3 : 0 < x := by
    by_contra h3
    rw [expNegInvGlue.zero_of_nonpos (not_lt.1 h3)] at h2
    exact (expNegInvGlue.pos_of_pos (x := 1 - x) (by linarith)).ne h2
  have h4 : 0 < 1 - x := by
    by_contra h4
    rw [expNegInvGlue.zero_of_nonpos (not_lt.1 h4)] at h2
    exact (expNegInvGlue.pos_of_pos h3).ne' h2
  rw [expNegInvGlue, expNegInvGlue, if_neg h3.not_ge, if_neg h4.not_ge, Real.exp_eq_exp, neg_inj,
    inv_inj] at h2
  linarith

namespace FurtherProofs.PropertyP

/-- An increasing sequence of times. -/
def sliceTime (i : ℕ) : ℝ := (slotTime (4 * i) + slotTime (4 * i + 1)) / 2

theorem sliceTime_mem (i : ℕ) : sliceTime i ∈ Ioo (slotTime (4 * i)) (slotTime (4 * i + 1)) := by
  have h := slotTime_lt (Nat.lt_succ_self (4 * i))
  rw [Nat.succ_eq_add_one] at h
  rw [sliceTime]
  constructor <;> linarith

theorem sliceTime_mem_Ioo (i : ℕ) : sliceTime i ∈ Ioo (0 : ℝ) 1 :=
  Ioo_subset_Ioo (slotTime_mem _).1.le (slotTime_mem _).2.le (sliceTime_mem i)

theorem sliceTime_lt {i j : ℕ} (h : i < j) : sliceTime i < sliceTime j :=
  (sliceTime_mem i).2.trans ((slotTime_lt (by lia)).trans (sliceTime_mem j).1)

namespace Slab

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X : Piece G q} {S : Slab X}

/-- The surface of a map to the circle lies in one slice. -/
theorem time_eq_of_mem_zeros {E : X → ℂ} (hE : S.IsAngle E) {a b : ℝ} (h : 0 < a ∧ a < b ∧ b < 1)
    {x : X} (hx : x ∈ (S.place hE h).zeros) : x ∈ S.region ∧ S.time x = (a + b) / 2 := by
  refine ⟨hx.1, ?_⟩
  have h1 := Real.eq_half_of_smoothTransition_eq_half
    (eq_half_of_add_eq_zero (hE.norm_eq_one x hx.1) hx.2)
  rw [div_eq_iff (sub_pos.2 h.2.1).ne'] at h1
  linarith

theorem length_places (k : ℕ) (w : List S.angles) : (S.places k w).length = w.length := by
  induction w generalizing k with
  | nil => rfl
  | cons E w ih => exact congrArg (· + 1) (ih (k + 1))

/-- **The surfaces of a list lie in slices** at increasing times. -/
theorem time_eq_of_mem_zeros_places {k i : ℕ} {w : List S.angles} (hi : i < (S.places k w).length)
    {x : X} (hx : x ∈ (S.places k w)[i].zeros) : x ∈ S.region ∧ S.time x = sliceTime (k + i) := by
  induction w generalizing k i with
  | nil => exact absurd hi (Nat.not_lt_zero i)
  | cons E w ih =>
    cases i with
    | zero => exact time_eq_of_mem_zeros E.2 (slot_mem (Nat.lt_succ_self _)) hx
    | succ i =>
      rw [← Nat.succ_add_eq_add_succ]
      exact ih (k := k + 1) (Nat.lt_of_succ_lt_succ hi) hx

end Slab

end FurtherProofs.PropertyP
