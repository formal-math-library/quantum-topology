/-
Curves of weights on the boundary of the 4-simplex that run from tetrahedron to tetrahedron.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Curves of weights between the tetrahedra of the boundary of the 4-simplex

A point of the boundary of the 4-simplex is given by five weights, up to a common summand and a
positive factor; it lies in the tetrahedron opposite to the vertex with the least weight.  For two
vertices `m` and `o` this file gives a curve of weights that runs from the middle of the
tetrahedron opposite to `m` through their common triangle to the middle of the one opposite to
`o`, in the plane of a small square at either end.

## Main definitions

* `FurtherTheory.DualSphere.leg m o v`: the curve of weights.
* `FurtherTheory.DualSphere.share m o v`: the share of `o` in the weights along the curve.
* `FurtherTheory.DualSphere.tilt m o`: a direction across the curve, along the common triangle.
* `FurtherTheory.DualSphere.square m q`: the small square in the tetrahedron opposite to `m`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace FurtherTheory.DualSphere

/-- The signs at the vertices, in the tetrahedron opposite to the first argument, of the first
direction of a square in it. -/
def rightSign : Fin 5 → Fin 5 → ℤ :=
  ![![0, -1, 1, 1, -1], ![-1, 0, 1, 1, -1], ![-1, 1, 0, 1, -1], ![-1, 1, 1, 0, -1],
    ![-1, 1, 1, -1, 0]]

/-- The signs at the vertices, in the tetrahedron opposite to the first argument, of the second
direction of a square in it. -/
def upSign : Fin 5 → Fin 5 → ℤ :=
  ![![0, 1, -1, 1, -1], ![1, 0, -1, 1, -1], ![1, -1, 0, 1, -1], ![1, -1, 1, 0, -1],
    ![1, -1, 1, -1, 0]]

theorem rightSign_succAbove (m : Fin 5) (k : Fin 4) :
    rightSign m (m.succAbove k) = ![-1, 1, 1, -1] k := by
  revert m k
  decide

theorem upSign_succAbove (m : Fin 5) (k : Fin 4) :
    upSign m (m.succAbove k) = ![1, -1, 1, -1] k := by
  revert m k
  decide

/-- The signs by which a curve from the square opposite to `m` towards `o` leaves its plane. -/
def turn (m o j : Fin 5) : ℤ := rightSign m o * upSign m o * (rightSign m j * upSign m j)

/-- The place on the square opposite to `m` where the curve towards `o` starts. -/
def start (m o j : Fin 5) : ℤ := rightSign m o * rightSign m j + upSign m o * upSign m j

/-- The correction that puts the curve from the middle opposite to `m` towards `o` into the plane
of the square there. -/
def bend (m o : Fin 5) (v : ℝ) (j : Fin 5) : ℝ := v * turn m o j - start m o j / 400

/-- The curve of weights from the middle of the tetrahedron opposite to `m`, at `v = 0`, to the
middle of the one opposite to `o`, at `v = 1`. -/
def leg (m o : Fin 5) (v : ℝ) (j : Fin 5) : ℝ :=
  (1 - v) ^ 2 * bend m o v j + v ^ 2 * bend o m (1 - v) j -
    (if j = m then 4 * (1 - v) else 0) - if j = o then 4 * v else 0

variable {m o : Fin 5} {v : ℝ}

/-- The curve run backwards is that of the other end. -/
theorem leg_one_sub (m o : Fin 5) (v : ℝ) : leg m o (1 - v) = leg o m v := by
  funext j
  simp only [leg, sub_sub_cancel]
  ring

theorem bend_self (m o : Fin 5) (v : ℝ) : bend m o v m = 0 := by
  have h : ∀ m o, turn m o m = 0 ∧ start m o m = 0 := by decide
  simp [bend, h]

theorem bend_other (h : m ≠ o) (v : ℝ) : bend m o v o = v - 1 / 200 := by
  have h' : ∀ m o, m ≠ o → turn m o o = 1 ∧ start m o o = 2 := by decide
  simp [bend, h' m o h]
  norm_num

theorem sum_bend (m o : Fin 5) (v : ℝ) : ∑ j, bend m o v j = 0 := by
  have h1 : ∀ m o, ∑ j, turn m o j = 0 := by decide
  have h2 : ∀ m o, ∑ j, start m o j = 0 := by decide
  have h1' : ∑ j, (turn m o j : ℝ) = 0 := by exact_mod_cast h1 m o
  have h2' : ∑ j, (start m o j : ℝ) = 0 := by exact_mod_cast h2 m o
  simp only [bend, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, h1', h2']
  ring

theorem abs_bend_le (m o j : Fin 5) (hv : 0 ≤ v) : |bend m o v j| ≤ v + 1 / 200 := by
  have h : ∀ m o j, |turn m o j| ≤ 1 ∧ |start m o j| ≤ 2 := by decide
  have h1 : |(turn m o j : ℝ)| ≤ 1 := by exact_mod_cast (h m o j).1
  have h2 : |(start m o j : ℝ)| ≤ 2 := by exact_mod_cast (h m o j).2
  rw [abs_le] at h1 h2 ⊢
  rw [bend]
  constructor <;> nlinarith

theorem leg_self (h : m ≠ o) (v : ℝ) :
    leg m o v m = v ^ 2 * (1 - v - 1 / 200) - 4 * (1 - v) := by
  simp [leg, bend_self, bend_other h.symm, h]

theorem leg_other (h : m ≠ o) (v : ℝ) :
    leg m o v o = (1 - v) ^ 2 * (v - 1 / 200) - 4 * v := by
  simp [leg, bend_self, bend_other h, h.symm]

theorem sum_leg (m o : Fin 5) (v : ℝ) : ∑ j, leg m o v j = -4 := by
  simp only [leg, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_bend,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- On the half at `m` the other vertices of the common triangle weigh more than `m`. -/
theorem leg_self_add_one_le (h : m ≠ o) {j : Fin 5} (hm : j ≠ m) (ho : j ≠ o) (hv0 : 0 ≤ v)
    (hv : v ≤ 1 / 2) : leg m o v m + 1 ≤ leg m o v j := by
  have h1 := neg_le_of_abs_le (abs_bend_le m o j hv0)
  have h2 := neg_le_of_abs_le (abs_bend_le o m j (show 0 ≤ 1 - v by linarith))
  have h3 : leg m o v j = (1 - v) ^ 2 * bend m o v j + v ^ 2 * bend o m (1 - v) j := by
    simp [leg, hm, ho]
  rw [leg_self h, h3]
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (1 - v)),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg v), mul_nonneg hv0 (sub_nonneg.2 hv),
    mul_nonneg (mul_nonneg hv0 hv0) (sub_nonneg.2 hv)]

/-- The weights of `m` and `o` differ by a positive multiple of `1 - 2 v`. -/
theorem leg_other_sub (h : m ≠ o) (v : ℝ) :
    leg m o v o - leg m o v m = (1 - 2 * v) * (4 + v * (1 - v) - 1 / 200) := by
  rw [leg_self h, leg_other h]
  ring

theorem leg_self_le_other (h : m ≠ o) (hv0 : 0 ≤ v) (hv : v ≤ 1 / 2) :
    leg m o v m ≤ leg m o v o := by
  rw [← sub_nonneg, leg_other_sub h]
  exact mul_nonneg (by linarith) (by nlinarith)

theorem leg_self_le (h : m ≠ o) (hv : v ∈ Icc (0 : ℝ) (1 / 2)) (j : Fin 5) :
    leg m o v m ≤ leg m o v j := by
  by_cases h1 : j = m
  · rw [h1]
  by_cases h2 : j = o
  · rw [h2]
    exact leg_self_le_other h hv.1 hv.2
  linarith [leg_self_add_one_le h h1 h2 hv.1 hv.2]

theorem leg_self_add_one_le_zero (h : m ≠ o) (hv0 : 0 ≤ v) (hv : v ≤ 1 / 2) :
    leg m o v m + 1 ≤ 0 := by
  rw [leg_self h]
  nlinarith [mul_nonneg (sq_nonneg v) hv0, sq_nonneg v]

/-- The weights stay in an interval of length `5`. -/
theorem leg_sub_le (h : m ≠ o) (hv0 : 0 ≤ v) (hv : v ≤ 1) (i j : Fin 5) :
    leg m o v i - leg m o v j ≤ 5 := by
  have key : ∀ j, |(1 - v) ^ 2 * bend m o v j + v ^ 2 * bend o m (1 - v) j| ≤ 3 / 10 := fun j => by
    have h1 := abs_le.1 (abs_bend_le m o j hv0)
    have h2 := abs_le.1 (abs_bend_le o m j (sub_nonneg.2 hv))
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1.1 (sq_nonneg (1 - v)),
      mul_le_mul_of_nonneg_left h2.1 (sq_nonneg v), mul_le_mul_of_nonneg_left h1.2
      (sq_nonneg (1 - v)), mul_le_mul_of_nonneg_left h2.2 (sq_nonneg v), sq_nonneg (v - 1 / 2),
      mul_nonneg hv0 (sub_nonneg.2 hv)]
  have hi := abs_le.1 (key i)
  have hj := abs_le.1 (key j)
  have e : (if j = m then 4 * (1 - v) else 0) + (if j = o then 4 * v else 0) ≤ 4 := by
    split_ifs with a b b
    · exact absurd (a.symm.trans b) h
    all_goals linarith
  have e' : 0 ≤ (if i = m then 4 * (1 - v) else 0) + (if i = o then 4 * v else 0) := by
    split_ifs <;> linarith
  simp only [leg]
  linarith

/-- A pairing of the curve of weights with signs, when these are those of a direction of the
square. -/
theorem sum_sign_leg_le {σ : Fin 5 → ℤ} (hv0 : 0 ≤ v) (hv : v ≤ 1 / 2)
    (h : ∑ j, σ j * turn m o j = 0 ∧ ∑ j, σ j * start m o j = 4 ∧ ∑ j, σ j * turn o m j ≤ 3 ∧
      -2 ≤ ∑ j, σ j * start o m j ∧ σ m = 0 ∧ σ o = 1) :
    ∑ j, σ j * leg m o v j ≤ -(1 / 100) - 2 * v := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h
  have f1 : ∑ j, (σ j : ℝ) * turn m o j = 0 := by exact_mod_cast e1
  have f2 : ∑ j, (σ j : ℝ) * start m o j = 4 := by exact_mod_cast e2
  have f3 : ∑ j, (σ j : ℝ) * turn o m j ≤ 3 := by exact_mod_cast e3
  have f4 : -2 ≤ ∑ j, (σ j : ℝ) * start o m j := by exact_mod_cast e4
  have key : ∑ j, (σ j : ℝ) * leg m o v j =
      (1 - v) ^ 2 * (v * ∑ j, (σ j : ℝ) * turn m o j - (∑ j, (σ j : ℝ) * start m o j) / 400) +
      v ^ 2 * ((1 - v) * ∑ j, (σ j : ℝ) * turn o m j - (∑ j, (σ j : ℝ) * start o m j) / 400) -
      σ m * (4 * (1 - v)) - σ o * (4 * v) := by
    simp only [leg, bend, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum,
      Finset.sum_div]
    congr 2
    congr 1 <;> congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
  rw [key, f1, f2, e5, e6]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left f3 (mul_nonneg (sq_nonneg v) (show 0 ≤ 1 - v by linarith)),
    mul_le_mul_of_nonneg_left f4 (sq_nonneg v), mul_nonneg hv0 (sub_nonneg.2 hv),
    mul_nonneg (mul_nonneg hv0 hv0) (sub_nonneg.2 hv)]

/-- On the half at `m` the curve lies in the quarter of the tetrahedron that faces `o`, to the
right or to the left of the middle. -/
theorem sum_rightSign_leg_le (h : m ≠ o) (hv0 : 0 ≤ v) (hv : v ≤ 1 / 2) :
    ∑ j, ((rightSign m o * rightSign m j : ℤ) : ℝ) * leg m o v j ≤ -(1 / 100) - 2 * v :=
  sum_sign_leg_le hv0 hv ((by decide : ∀ m o, m ≠ o →
    ∑ j, rightSign m o * rightSign m j * turn m o j = 0 ∧
      ∑ j, rightSign m o * rightSign m j * start m o j = 4 ∧
      ∑ j, rightSign m o * rightSign m j * turn o m j ≤ 3 ∧
      -2 ≤ ∑ j, rightSign m o * rightSign m j * start o m j ∧
      rightSign m o * rightSign m m = 0 ∧ rightSign m o * rightSign m o = 1) m o h)

/-- On the half at `m` the curve lies in the quarter of the tetrahedron that faces `o`, above or
below the middle, and it moves away from the square. -/
theorem sum_upSign_leg_le (h : m ≠ o) (hv0 : 0 ≤ v) (hv : v ≤ 1 / 2) :
    ∑ j, ((upSign m o * upSign m j : ℤ) : ℝ) * leg m o v j ≤ -(1 / 100) - 2 * v :=
  sum_sign_leg_le hv0 hv ((by decide : ∀ m o, m ≠ o →
    ∑ j, upSign m o * upSign m j * turn m o j = 0 ∧
      ∑ j, upSign m o * upSign m j * start m o j = 4 ∧
      ∑ j, upSign m o * upSign m j * turn o m j ≤ 3 ∧
      -2 ≤ ∑ j, upSign m o * upSign m j * start o m j ∧
      upSign m o * upSign m m = 0 ∧ upSign m o * upSign m o = 1) m o h)

theorem contDiff_leg (m o : Fin 5) : ContDiff ℝ ∞ (leg m o) := by
  refine contDiff_pi.2 fun j => ?_
  have h1 : ContDiff ℝ ∞ fun v : ℝ => if j = m then 4 * (1 - v) else 0 := by
    split_ifs <;> fun_prop
  have h2 : ContDiff ℝ ∞ fun v : ℝ => if j = o then 4 * v else 0 := by
    split_ifs <;> fun_prop
  unfold leg bend
  exact ContDiff.sub (ContDiff.sub (by fun_prop) h1) h2

/-- The velocity of the curve of weights. -/
def legVelocity (m o : Fin 5) (v : ℝ) (j : Fin 5) : ℝ :=
  (1 - v) ^ 2 * turn m o j - 2 * (1 - v) * bend m o v j - v ^ 2 * turn o m j +
    2 * v * bend o m (1 - v) j + (if j = m then 4 else 0) - if j = o then 4 else 0

theorem hasDerivAt_leg (m o : Fin 5) (v : ℝ) (j : Fin 5) :
    HasDerivAt (fun v => leg m o v j) (legVelocity m o v j) v := by
  have h1 : HasDerivAt (fun v : ℝ => 1 - v) (-1) v := by
    simpa using (hasDerivAt_id v).const_sub 1
  have hb : ∀ (a b : Fin 5) (x : ℝ), HasDerivAt (fun x => bend a b x j) (turn a b j) x :=
    fun a b x => by simpa [bend] using
      ((hasDerivAt_id x).mul_const (turn a b j : ℝ)).sub_const (start a b j / 400 : ℝ)
  have h2 := ((h1.pow 2).mul (hb m o v)).add (((hasDerivAt_id v).pow 2).mul
    ((hb o m (1 - v)).comp v h1))
  have h3 : HasDerivAt (fun v : ℝ => if j = m then 4 * (1 - v) else 0)
      (if j = m then -4 else 0) v := by
    split_ifs
    · simpa using h1.const_mul 4
    · exact hasDerivAt_const _ _
  have h4 : HasDerivAt (fun v : ℝ => if j = o then 4 * v else 0) (if j = o then 4 else 0) v := by
    split_ifs
    · simpa using (hasDerivAt_id v).const_mul 4
    · exact hasDerivAt_const _ _
  refine ((h2.sub h3).sub h4).congr_deriv ?_
  simp [legVelocity]
  split_ifs <;> ring

theorem hasDerivAt_leg_pi (m o : Fin 5) (v : ℝ) : HasDerivAt (leg m o) (legVelocity m o v) v :=
  hasDerivAt_pi.2 fun j => hasDerivAt_leg m o v j

theorem legVelocity_one_sub (m o : Fin 5) (v : ℝ) (j : Fin 5) :
    legVelocity m o (1 - v) j = -legVelocity o m v j := by
  simp only [legVelocity, sub_sub_cancel]
  ring

theorem sum_legVelocity (m o : Fin 5) (v : ℝ) : ∑ j, legVelocity m o v j = 0 :=
  (HasDerivAt.fun_sum fun j _ => hasDerivAt_leg m o v j).unique
    (by simpa only [sum_leg] using hasDerivAt_const v (-4 : ℝ))

/-- Towards the common triangle the share of `o` in the weights falls. -/
theorem legVelocity_falls (h : m ≠ o) (hv0 : 0 ≤ v) (hv : v ≤ 1 / 2) :
    (legVelocity m o v o - legVelocity m o v m) * (-4 - 5 * leg m o v m) +
      5 * legVelocity m o v m * (leg m o v o - leg m o v m) < 0 := by
  have e : ∀ m o, m ≠ o → turn m o m = 0 ∧ turn m o o = 1 := by decide
  have e1 : legVelocity m o v m = 4 - v ^ 2 + 2 * v * (1 - v - 1 / 200) := by
    simp [legVelocity, bend_self, bend_other h.symm, e m o h, e o m h.symm, h]
    ring
  have e2 : legVelocity m o v o = (1 - v) ^ 2 - 2 * (1 - v) * (v - 1 / 200) - 4 := by
    simp [legVelocity, bend_self, bend_other h, e m o h, e o m h.symm, h.symm]
  rw [leg_other_sub h, leg_self h, e1, e2]
  have hw : 0 ≤ 1 / 2 - v := sub_nonneg.2 hv
  nlinarith [mul_nonneg hv0 hw, mul_nonneg (mul_nonneg hv0 hv0) hw,
    mul_nonneg (mul_nonneg hv0 hw) hw, mul_nonneg (mul_nonneg hv0 hv0) (mul_nonneg hv0 hw),
    mul_nonneg (mul_nonneg hv0 hv0) (mul_nonneg hw hw), mul_nonneg (mul_nonneg hv0 hv0)
    (mul_nonneg hv0 hv0)]

/-- The share of `o` in the weights on the half of the curve at `m`. -/
def share (m o : Fin 5) (v : ℝ) : ℝ := (leg m o v o - leg m o v m) / (-4 - 5 * leg m o v m)

theorem share_half (h : m ≠ o) : share m o (1 / 2) = 0 := by
  rw [share, leg_other_sub h]
  norm_num

/-- The velocity of the share. -/
def shareVelocity (m o : Fin 5) (v : ℝ) : ℝ :=
  ((legVelocity m o v o - legVelocity m o v m) * (-4 - 5 * leg m o v m) +
      5 * legVelocity m o v m * (leg m o v o - leg m o v m)) / (-4 - 5 * leg m o v m) ^ 2

theorem hasDerivAt_share (h : m ≠ o) (hv0 : 0 ≤ v) (hv : v ≤ 1 / 2) :
    HasDerivAt (share m o) (shareVelocity m o v) v := by
  have hp : -4 - 5 * leg m o v m ≠ 0 := by linarith [leg_self_add_one_le_zero h hv0 hv]
  refine (((hasDerivAt_leg m o v o).fun_sub (hasDerivAt_leg m o v m)).fun_div
    (((hasDerivAt_leg m o v m).const_mul 5).const_sub (-4)) hp).congr_deriv ?_
  rw [shareVelocity]
  ring

theorem shareVelocity_neg (h : m ≠ o) (hv0 : 0 ≤ v) (hv : v ≤ 1 / 2) : shareVelocity m o v < 0 :=
  div_neg_of_neg_of_pos (legVelocity_falls h hv0 hv)
    (pow_pos (by linarith [leg_self_add_one_le_zero h hv0 hv]) _)

theorem strictAntiOn_share (h : m ≠ o) : StrictAntiOn (share m o) (Icc 0 (1 / 2)) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun _ hv => (hasDerivAt_share h hv.1 hv.2).continuousAt.continuousWithinAt) fun v hv => by
      rw [interior_Icc] at hv
      rw [(hasDerivAt_share h hv.1.le hv.2.le).deriv]
      exact shareVelocity_neg h hv.1.le hv.2.le

theorem share_eq_zero_iff (h : m ≠ o) (hv : v ∈ Icc (0 : ℝ) (1 / 2)) :
    share m o v = 0 ↔ v = 1 / 2 := by
  rw [← share_half h]
  exact (strictAntiOn_share h).injOn.eq_iff hv (by norm_num)

/-- The direction across the curves between `m` and `o`: from the least to the greatest vertex of
the common triangle. -/
def tilt (m o j : Fin 5) : ℤ :=
  if j = m ∨ j = o then 0 else (Finset.univ.filter fun k => k ≠ m ∧ k ≠ o ∧ k < j).card - 1

theorem tilt_comm (m o : Fin 5) : tilt m o = tilt o m := by
  revert m o
  decide

/-- The directions of the square opposite to `m`, in weights. -/
def side (m : Fin 5) (z : ℝ × ℝ) (j : Fin 5) : ℝ :=
  rightSign m j * (z.1 / 100) + (-1) ^ (m : ℕ) * upSign m j * (z.2 / 200)

theorem side_self (m : Fin 5) (z : ℝ × ℝ) : side m z m = 0 := by
  have h := (by decide : ∀ m, rightSign m m = 0 ∧ upSign m m = 0) m
  simp [side, h]

theorem side_sub (m : Fin 5) (z z' : ℝ × ℝ) (j : Fin 5) :
    side m (z - z') j = side m z j - side m z' j := by
  simp only [side, Prod.fst_sub, Prod.snd_sub]
  ring

theorem sum_side (m : Fin 5) (z : ℝ × ℝ) : ∑ j, side m z j = 0 := by
  have h := (by decide : ∀ m, ∑ j, rightSign m j = 0 ∧ ∑ j, upSign m j = 0) m
  have h1 : ∑ j, (rightSign m j : ℝ) = 0 := by exact_mod_cast h.1
  have h2 : ∑ j, (upSign m j : ℝ) = 0 := by exact_mod_cast h.2
  simp only [side, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h1, h2]
  ring

theorem side_eq_zero {z : ℝ × ℝ} (h : side m z = 0) : z = 0 := by
  obtain ⟨j, k, hj, hk⟩ := (by decide : ∀ m, ∃ j k, rightSign m j = 1 ∧ rightSign m k = 1 ∧
    upSign m j = 1 ∧ upSign m k = -1) m
  have e1 := congrFun h j
  have e2 := congrFun h k
  have hs : ((-1 : ℝ) ^ (m : ℕ)) * (-1) ^ (m : ℕ) = 1 := by
    rw [← mul_pow]
    norm_num
  simp only [side, hj, hk, Pi.zero_apply] at e1 e2
  push_cast at e1 e2
  have h1 : z.1 = 0 := by linarith
  refine Prod.ext h1 ?_
  have h2 : (-1 : ℝ) ^ (m : ℕ) * z.2 = 0 := by linarith
  calc z.2 = (-1 : ℝ) ^ (m : ℕ) * ((-1) ^ (m : ℕ) * z.2) := by rw [← mul_assoc, hs, one_mul]
    _ = 0 := by rw [h2, mul_zero]

/-- The weights of the points of the small square in the tetrahedron opposite to `m`. -/
def square (m : Fin 5) (q : ℝ × ℝ) (j : Fin 5) : ℝ :=
  rightSign m j * ((q.1 - 1 / 2) / 100) + (-1) ^ (m : ℕ) * upSign m j * ((q.2 - 1 / 2) / 200) -
    if j = m then 4 else 0

theorem square_eq (m : Fin 5) (q : ℝ × ℝ) (j : Fin 5) :
    square m q j = side m (q - (1 / 2, 1 / 2)) j - if j = m then 4 else 0 := rfl

theorem square_self (m : Fin 5) (q : ℝ × ℝ) : square m q m = -4 := by
  simp [square_eq, side_self]

theorem sum_square (m : Fin 5) (q : ℝ × ℝ) : ∑ j, square m q j = -4 := by
  simp [square_eq, Finset.sum_sub_distrib, sum_side]

theorem contDiff_square (m : Fin 5) : ContDiff ℝ ∞ (square m) := by
  refine contDiff_pi.2 fun j => ?_
  unfold square
  fun_prop

/-- The curve from `m` towards `o` starts on the side of the square. -/
theorem leg_zero (m o : Fin 5) : leg m o 0 = square m
    (1 / 2 - rightSign m o / 4, 1 / 2 - (-1) ^ (m : ℕ) * upSign m o / 2) := by
  funext j
  have h : ((-1 : ℝ) ^ (m : ℕ)) * (-1) ^ (m : ℕ) = 1 := by
    rw [← mul_pow]
    norm_num
  simp only [leg, square, bend, start]
  push_cast
  rw [show (-1 : ℝ) ^ (m : ℕ) * upSign m j * ((1 / 2 - (-1) ^ (m : ℕ) * upSign m o / 2 - 1 / 2) /
    200) = -((-1 : ℝ) ^ (m : ℕ) * (-1) ^ (m : ℕ)) * (upSign m o * upSign m j / 400) by ring, h]
  simp
  ring

/-- The initial velocity of the curve lies in the plane of the square. -/
theorem legVelocity_zero (h : m ≠ o) (j : Fin 5) : legVelocity m o 0 j =
    -(1597 / 1600) * start m o j - 5 / 4 * leg m o 0 j - 1 := by
  have e : ∀ m o, m ≠ o → ∀ j, (if j = o then 4 else 0) = (if j = m then 0 else 1) +
      turn m o j + start m o j := by decide
  have e' : (if j = o then 4 else 0 : ℝ) = (if j = m then 0 else 1) + turn m o j + start m o j := by
    exact_mod_cast e m o h j
  simp only [legVelocity, leg, bend]
  rw [e']
  split_ifs <;> ring

/-- The square is small. -/
theorem abs_square_add_le (m : Fin 5) {q : ℝ × ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (j : Fin 5) : |square m q j + if j = m then 4 else 0| ≤ 1 / 100 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  have hs : ∀ m j, |rightSign m j| ≤ 1 ∧ |upSign m j| ≤ 1 := by decide
  have ha : |(rightSign m j : ℝ)| ≤ 1 := by exact_mod_cast (hs m j).1
  have hb : |(-1 : ℝ) ^ (m : ℕ) * upSign m j| ≤ 1 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact_mod_cast (hs m j).2
  have hx : |(q.1 - 1 / 2) / 100| ≤ 1 / 200 := abs_le.2 ⟨by linarith, by linarith⟩
  have hy : |(q.2 - 1 / 2) / 200| ≤ 1 / 400 := abs_le.2 ⟨by linarith, by linarith⟩
  rw [square, sub_add_cancel]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  linarith [mul_le_mul ha hx (abs_nonneg _) zero_le_one,
    mul_le_mul hb hy (abs_nonneg _) zero_le_one]

/-- The weights of the square are least at `m`. -/
theorem square_self_add_one_le (m : Fin 5) {q : ℝ × ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) {j : Fin 5} (hj : j ≠ m) :
    square m q m + 1 ≤ square m q j := by
  have h1 := abs_le.1 (abs_square_add_le m hq m)
  have h2 := abs_le.1 (abs_square_add_le m hq j)
  rw [if_pos rfl] at h1
  rw [if_neg hj] at h2
  linarith

theorem square_sub_le (m : Fin 5) {q : ℝ × ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (i j : Fin 5) : square m q i - square m q j ≤ 5 := by
  have h1 := abs_le.1 (abs_square_add_le m hq i)
  have h2 := abs_le.1 (abs_square_add_le m hq j)
  have e1 : 0 ≤ if i = m then (4 : ℝ) else 0 := by split_ifs <;> norm_num
  have e2 : (if j = m then (4 : ℝ) else 0) ≤ 4 := by split_ifs <;> norm_num
  linarith

end FurtherTheory.DualSphere
