/-
The lines which fill the page with holes cut along the slits below the holes.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.DiscScale
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SlotSpeed
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SpunCircles

/-!
# The lines of the page with holes

The lines which come out of the highest point of the page are vertical in the cluster of holes.  There
they are bent beside the holes, so that they fill the page without the slits below the holes.

## Main definitions

* `FurtherProofs.KuperbergHennings.slotPos n k`: the first coordinate beside the hole `k`.
* `FurtherProofs.KuperbergHennings.linePos n`, `lineGap n`, `lineSpread κ n`: the functions which
  describe the lines.

## Main results

* `FurtherProofs.KuperbergHennings.near_or_isStraight`: at every point at most one hole counts.
* `FurtherProofs.KuperbergHennings.rise_eq`: the function which tells when the lines end.
-/

open scoped ContDiff Topology
open Filter Set
open Real (smoothTransition)

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n : ℕ}

/-! ### The coordinates beside a hole -/

/-- The first coordinate beside the hole `k`, in units of the radius of the hole. -/
def slotPos (n : ℕ) (k : Fin n) (x : ℝ) : ℝ :=
  (x - holeCentre n k) / holeRadius n

theorem eq_add_slotPos (k : Fin n) (x : ℝ) : x = holeCentre n k + holeRadius n * slotPos n k x := by
  rw [slotPos, mul_div_cancel₀ _ (holeRadius_pos n).ne', add_sub_cancel]

theorem slotPos_sub (j k : Fin n) (x : ℝ) :
    slotPos n j x - slotPos n k x = 20 * (k.val - j.val) := by
  have h : (0 : ℝ) < n + 1 := by positivity
  have h₁ : holeCentre n k - holeCentre n j = (k.val - j.val) / (20 * (n + 1)) := by
    simp only [holeCentre, re_shrink, Complex.natCast_re]
    ring
  rw [slotPos, slotPos, ← sub_div, sub_sub_sub_cancel_left, h₁, holeRadius]
  field_simp
  ring

/-- Near a hole the other holes are far. -/
theorem lt_abs_slotPos {j k : Fin n} (h : j ≠ k) {x : ℝ} (hx : |slotPos n k x| ≤ 10) :
    10 ≤ |slotPos n j x| := by
  have h₁ := slotPos_sub j k x
  have h₂ : (1 : ℝ) ≤ |(k.val : ℝ) - j.val| := by
    rcases lt_or_gt_of_ne h with h | h
    · have : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast h
      exact le_abs.2 (Or.inl (by linarith))
    · have : (k.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
      exact le_abs.2 (Or.inr (by linarith))
  have h₃ := abs_sub_abs_le_abs_sub (slotPos n j x - slotPos n k x) (slotPos n j x)
  rw [sub_sub_cancel_left, abs_neg, h₁, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20)] at h₃
  linarith

/-- The distance from a slot in the coordinates beside the hole. -/
theorem norm_expand_sub_eq (k : Fin n) (x y : ℝ) :
    400 * ‖expand n ⟨x, y⟩ - k.val‖ ^ 2 = slotPos n k x ^ 2 + (y / holeRadius n) ^ 2 := by
  have h : (0 : ℝ) < n + 1 := by positivity
  rw [norm_expand_sub_slot, shrink_slot, mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    slotPos, holeRadius]
  simp
  field_simp
  ring

/-- A sum over the slots in which only one slot counts. -/
theorem sum_slot_of_near {φ : ℝ → ℝ} (hφ : ∀ X, 9 ≤ |X| → φ X = 0) {k : Fin n} {x : ℝ}
    (hx : |slotPos n k x| ≤ 10) : ∑ j, φ (slotPos n j x) = φ (slotPos n k x) :=
  Finset.sum_eq_single k (fun _ _ h => hφ _ (by linarith [lt_abs_slotPos h hx]))
    fun h => absurd (Finset.mem_univ k) h

/-! ### The lines beside one hole -/

theorem slotCut_of_ge {X : ℝ} (h : 9 ≤ |X|) : slotCut X = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith [sq_abs X, abs_nonneg X])

/-- The lines far from the slit and the lines above the middle of the hole are vertical. -/
theorem slotRoot_of_straight {ε X η : ℝ} (h : 9 ≤ |X| ∨ 1 / 2 ≤ η) : slotRoot ε X η = |X| := by
  rcases h with h | h
  · rw [slotRoot, slotCut_of_ge h, zero_mul, zero_mul, sub_zero, sub_zero, Real.sqrt_sq_eq_abs]
  · exact slotRoot_of_ge h

/-- The first coordinate of the bent line. -/
def slotBend (ε X η : ℝ) : ℝ :=
  SignType.sign X * slotRoot ε X η

theorem slotBend_of_straight {ε X η : ℝ} (h : 9 ≤ |X| ∨ 1 / 2 ≤ η) : slotBend ε X η = X := by
  rw [slotBend, slotRoot_of_straight h, sign_mul_abs]

theorem slotBend_sq {ε X η : ℝ} (h : X ≠ 0 ∨ 1 / 2 ≤ η) : slotBend ε X η ^ 2 = slotRoot ε X η ^ 2 := by
  rcases h with h | h
  · rw [slotBend, mul_pow]
    rcases lt_or_gt_of_ne h with h | h
    · simp [sign_neg h]
    · simp [sign_pos h]
  · rw [slotBend_of_straight (Or.inr h), slotRoot_of_straight (Or.inr h), sq_abs]

theorem slotBend_sq_le (ε X η : ℝ) : slotBend ε X η ^ 2 ≤ slotRoot ε X η ^ 2 := by
  rcases eq_or_ne X 0 with rfl | h
  · simp [slotBend, sq_nonneg]
  · exact (slotBend_sq (Or.inl h)).le

/-! ### The functions of the lines -/

/-- The lines of the page, as functions of the label and the height: the line `rayPos`, bent beside
the holes. -/
def linePos (n : ℕ) (q : ℝ × ℝ) : ℝ :=
  rayPos q + holeRadius n * ∑ k : Fin n, (slotBend (holeRadius n) (slotPos n k (rayPos q))
    (q.2 / holeRadius n) - slotPos n k (rayPos q))

/-- The distance by which the lines are bent, in units of the radius of the holes. -/
def lineDrop (n : ℕ) (q : ℝ × ℝ) : ℝ :=
  ∑ k : Fin n, (|slotPos n k (rayPos q)| -
    slotRoot (holeRadius n) (slotPos n k (rayPos q)) (q.2 / holeRadius n))

/-- A function which is positive before the lines reach a slit. -/
def lineGap (n : ℕ) (q : ℝ × ℝ) : ℝ :=
  1 + ∑ k : Fin n, slotGap (holeRadius n) (slotPos n k (rayPos q)) (q.2 / holeRadius n)

/-- The factor of the coordinate orthogonal to the page. -/
def lineSpread (κ : ℝ) (n : ℕ) (q : ℝ × ℝ) : ℝ :=
  √(discScale ⟨linePos n q, q.2⟩) * (1 - q.2) * Real.exp (κ / 2 * lineDrop n q)

section Near

variable {k : Fin n} {q : ℝ × ℝ} (hq : |slotPos n k (rayPos q)| ≤ 10)

include hq

theorem linePos_of_near : linePos n q = holeCentre n k +
    holeRadius n * slotBend (holeRadius n) (slotPos n k (rayPos q)) (q.2 / holeRadius n) := by
  rw [linePos, sum_slot_of_near (φ := fun X => slotBend (holeRadius n) X (q.2 / holeRadius n) - X)
    (fun X hX => by rw [slotBend_of_straight (Or.inl hX), sub_self]) hq]
  linear_combination eq_add_slotPos k (rayPos q)

theorem slotPos_linePos_of_near : slotPos n k (linePos n q) =
    slotBend (holeRadius n) (slotPos n k (rayPos q)) (q.2 / holeRadius n) := by
  rw [linePos_of_near hq]
  conv_lhs => rw [slotPos, add_sub_cancel_left, mul_div_cancel_left₀ _ (holeRadius_pos n).ne']

theorem lineDrop_of_near : lineDrop n q = |slotPos n k (rayPos q)| -
    slotRoot (holeRadius n) (slotPos n k (rayPos q)) (q.2 / holeRadius n) :=
  sum_slot_of_near (φ := fun X => |X| - slotRoot (holeRadius n) X (q.2 / holeRadius n))
    (fun X hX => by rw [slotRoot_of_straight (Or.inl hX), sub_self]) hq

theorem lineGap_of_near : lineGap n q =
    1 + slotGap (holeRadius n) (slotPos n k (rayPos q)) (q.2 / holeRadius n) :=
  congrArg (1 + ·) (sum_slot_of_near (φ := fun X => slotGap (holeRadius n) X (q.2 / holeRadius n))
    (fun X hX => by rw [slotGap, slotCut_of_ge hX, zero_mul]) hq)

end Near

/-- The lines are not bent at the point `q`, far from the holes or above their middle. -/
def IsStraight (n : ℕ) (q : ℝ × ℝ) : Prop :=
  (∀ k : Fin n, 9 < |slotPos n k (rayPos q)|) ∨ 1 / 200 < q.2

/-- Every point is near a hole or the lines are straight there. -/
theorem near_or_isStraight (n : ℕ) (q : ℝ × ℝ) :
    (∃ k : Fin n, |slotPos n k (rayPos q)| ≤ 9 ∧ q.2 ≤ 1 / 200) ∨ IsStraight n q := by
  by_cases h : ∃ k : Fin n, |slotPos n k (rayPos q)| ≤ 9
  · obtain ⟨k, hk⟩ := h
    rcases le_or_gt q.2 (1 / 200) with h | h
    · exact Or.inl ⟨k, hk, h⟩
    · exact Or.inr (Or.inr h)
  · push Not at h
    exact Or.inr (Or.inl h)

theorem two_lt_div {y : ℝ} (h : 1 / 200 < y) : 2 < y / holeRadius n := by
  rw [lt_div_iff₀ (holeRadius_pos n)]
  linarith [holeRadius_le n]

namespace IsStraight

variable {q : ℝ × ℝ} (h : IsStraight n q)

include h

theorem slot (k : Fin n) : 9 ≤ |slotPos n k (rayPos q)| ∨ 1 / 2 ≤ q.2 / holeRadius n :=
  h.imp (fun h => (h k).le) fun h => by linarith [two_lt_div (n := n) h]

theorem linePos_eq : linePos n q = rayPos q := by
  rw [linePos, Finset.sum_eq_zero fun k _ => ?_, mul_zero, add_zero]
  rw [slotBend_of_straight (h.slot k), sub_self]

theorem lineDrop_eq : lineDrop n q = 0 :=
  Finset.sum_eq_zero fun k _ => by rw [slotRoot_of_straight (h.slot k), sub_self]

theorem one_le_lineGap : 1 ≤ lineGap n q := by
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => ?_)
  rcases h.slot k with h₁ | h₁
  · rw [slotGap, slotCut_of_ge h₁, zero_mul]
  · rw [slotGap, slotWidth_of_ge h₁, slotSlack_of_ge (by linarith),
      smoothTransition.one_of_one_le (by linarith)]
    exact mul_nonneg (smoothTransition.nonneg _) (by nlinarith [sq_nonneg (slotPos n k (rayPos q))])

/-- Where the lines are straight the holes do not count. -/
theorem sum_holeBump_eq_zero :
    ∑ k : Fin n, holeBump (400 * ‖expand n ⟨linePos n q, q.2⟩ - k.val‖ ^ 2) = 0 := by
  refine Finset.sum_eq_zero fun k _ => holeBump_of_ge ?_
  rw [norm_expand_sub_eq, h.linePos_eq]
  rcases h with h | h
  · nlinarith [h k, sq_abs (slotPos n k (rayPos q)), sq_nonneg (q.2 / holeRadius n)]
  · nlinarith [two_lt_div (n := n) h, sq_nonneg (slotPos n k (rayPos q))]

end IsStraight

/-- **The function which tells when the lines end.** -/
theorem rise_eq (κ : ℝ) {q : ℝ × ℝ} (h : q.2 < 1) :
    -discFun n ⟨linePos n q, q.2⟩ / lineSpread κ n q ^ 2 =
      (1 - linePos n q ^ 2 - q.2 ^ 2) *
        (1 - ∑ k : Fin n, holeBump (400 * ‖expand n ⟨linePos n q, q.2⟩ - k.val‖ ^ 2)) *
          Real.exp (-(κ * lineDrop n q)) / (1 - q.2) ^ 2 := by
  have h₁ := discScale_pos ⟨linePos n q, q.2⟩
  have h₂ : lineSpread κ n q ^ 2 = discScale ⟨linePos n q, q.2⟩ * (1 - q.2) ^ 2 *
      Real.exp (κ * lineDrop n q) := by
    rw [lineSpread, mul_pow, mul_pow, Real.sq_sqrt h₁.le, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have h₃ : ‖(⟨linePos n q, q.2⟩ : ℂ)‖ ^ 2 = linePos n q ^ 2 + q.2 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    ring
  have h₄ : 1 - q.2 ≠ 0 := by linarith
  rw [neg_discFun_eq, h₂, h₃, Real.exp_neg]
  have h₅ := (Real.exp_pos (κ * lineDrop n q)).ne'
  field_simp
  ring

theorem lineSpread_pos (κ : ℝ) {q : ℝ × ℝ} (h : q.2 < 1) : 0 < lineSpread κ n q :=
  mul_pos (mul_pos (Real.sqrt_pos.2 (discScale_pos _)) (sub_pos.2 h)) (Real.exp_pos _)

end FurtherProofs.KuperbergHennings

end
