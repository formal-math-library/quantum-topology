/-
A line of slope one over the lines of slope `-1/d`, on top at some of their crossings.
-/
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Lines
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Stack

/-!
# Sweeping the crossings of two lines

The line of slope `(1, 1)` meets the line of slope `(d, -1)` at the angles `2π m / (d + 1)`.  In
the loop `sweep d l r` it is above exactly at the crossings of numbers `l < m ≤ r` modulo `d + 1`.

## Main results

* `Homfly.TorusLoop.element_sweep_empty`, `Homfly.TorusLoop.element_sweep_full`: the two products.
* `Homfly.TorusLoop.element_sweep_succ`: rotation moves the interval by one.
-/

noncomputable section

namespace Homfly.TorusLoop

open Braid Braid.ClosedBraid Skein Set
open scoped Manifold ContDiff

variable (d : ℕ) [NeZero d] (l r : ℤ)

/-- The monodromy of the lines of slope `(d, -1)` with the line of slope `(1, 1)`. -/
def sweepPerm : Equiv.Perm (Fin (d + 1)) := stackPerm (linePerm d (-1)) (linePerm 1 1)

/-- The angles of the lines of slope `(d, -1)` with the line of slope `(1, 1)`. -/
def sweepY : Fin (d + 1) → ℝ → ℝ := Fin.append (lineY d (-1)) (lineY 1 1)

/-- The height of the sweeping line: positive at the crossings `l < m ≤ r`. -/
def sweepHeight (θ : ℝ) : ℝ :=
  -(Real.sin (θ / 2 - Real.pi * (l + 1 / 2) / (d + 1)) *
    Real.sin (θ / 2 - Real.pi * (r + 1 / 2) / (d + 1)))

/-- The heights: the sweeping line has the height `sweepHeight`, the others `0`. -/
def sweepH : Fin (d + 1) → ℝ → ℝ := Fin.append (fun _ _ => 0) fun _ => sweepHeight d l r

variable {d l r}

omit [NeZero d] in
/-- The height is periodic. -/
theorem sweepHeight_periodic : Function.Periodic (sweepHeight d l r) (2 * Real.pi) := fun θ => by
  have e : ∀ x, Real.sin ((θ + 2 * Real.pi) / 2 - x) = -Real.sin (θ / 2 - x) := fun x => by
    rw [← Real.sin_add_pi]; ring_nf
  simp only [sweepHeight, e, neg_mul_neg]

omit [NeZero d] in
/-- The height is smooth. -/
theorem contDiff_sweepHeight : ContDiff ℝ ∞ (sweepHeight d l r) :=
  ((Real.contDiff_sin.comp ((contDiff_id.div_const 2).sub contDiff_const)).mul
    (Real.contDiff_sin.comp ((contDiff_id.div_const 2).sub contDiff_const))).neg

omit [NeZero d] in
/-- **The sign of the height at the crossings.** -/
theorem sweepHeight_crossing (hlr : l ≤ r) (hr : r ≤ l + (d + 1)) {m : ℤ} (hm : l < m)
    (hm' : m ≤ l + (d + 1)) :
    if m ≤ r then 0 < sweepHeight d l r (2 * Real.pi * m / (d + 1))
    else sweepHeight d l r (2 * Real.pi * m / (d + 1)) < 0 := by
  have hk : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hx : ∀ x : ℤ, 2 * Real.pi * m / (d + 1) / 2 - Real.pi * (x + 1 / 2) / (d + 1) =
      Real.pi * ((m - x) - 1 / 2) / (d + 1) := fun x => by
    field_simp; ring
  simp only [sweepHeight, hx]
  have hpi := Real.pi_pos
  have c1 : (1 : ℝ) ≤ (m : ℝ) - l := by exact_mod_cast show (1 : ℤ) ≤ m - l by omega
  have c2 : (m : ℝ) - l ≤ d + 1 := by exact_mod_cast show m - l ≤ (d : ℤ) + 1 by omega
  have hs : 0 < Real.sin (Real.pi * ((m - l : ℝ) - 1 / 2) / (d + 1)) := by
    refine Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos hpi (by linarith)) hk) ?_
    rw [div_lt_iff₀ hk]
    exact mul_lt_mul_of_pos_left (by linarith) hpi
  by_cases h : m ≤ r
  · rw [if_pos h]
    have c3 : (m : ℝ) - r ≤ 0 := by exact_mod_cast show m - r ≤ (0 : ℤ) by omega
    have c4 : -(d : ℝ) ≤ (m : ℝ) - r := by exact_mod_cast show -(d : ℤ) ≤ m - r by omega
    have hs' : Real.sin (Real.pi * ((m - r : ℝ) - 1 / 2) / (d + 1)) < 0 := by
      refine Real.sin_neg_of_neg_of_neg_pi_lt (div_neg_of_neg_of_pos (by nlinarith) hk) ?_
      rw [lt_div_iff₀ hk]
      nlinarith
    nlinarith [mul_neg_of_pos_of_neg hs hs']
  · rw [if_neg h]
    have c3 : (1 : ℝ) ≤ (m : ℝ) - r := by exact_mod_cast show (1 : ℤ) ≤ m - r by omega
    have c4 : (m : ℝ) - r ≤ d + 1 := by exact_mod_cast show m - r ≤ (d : ℤ) + 1 by omega
    have hs' : 0 < Real.sin (Real.pi * ((m - r : ℝ) - 1 / 2) / (d + 1)) := by
      refine Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos hpi (by linarith)) hk) ?_
      rw [div_lt_iff₀ hk]
      exact mul_lt_mul_of_pos_left (by linarith) hpi
    nlinarith [mul_pos hs hs']

omit [NeZero d] in
/-- The value of the height does not see turns in the number of a crossing. -/
theorem sweepHeight_turns (m t : ℤ) :
    sweepHeight d l r (2 * Real.pi * (m + t * (d + 1) : ℤ) / (d + 1)) =
      sweepHeight d l r (2 * Real.pi * m / (d + 1)) := by
  have hk : ((d : ℝ) + 1) ≠ 0 := by positivity
  rw [show 2 * Real.pi * ((m + t * (d + 1) : ℤ) : ℝ) / (d + 1) =
    2 * Real.pi * m / (d + 1) + t * (2 * Real.pi) by push_cast; field_simp,
    sweepHeight_periodic.int_mul t]

omit [NeZero d] in
/-- The height does not vanish at a crossing. -/
theorem sweepHeight_ne_zero (hlr : l ≤ r) (hr : r ≤ l + (d + 1)) (m : ℤ) :
    sweepHeight d l r (2 * Real.pi * m / (d + 1)) ≠ 0 := by
  have hk : (0 : ℤ) < (d : ℤ) + 1 := by positivity
  have h1 := Int.emod_nonneg (m - l - 1) hk.ne'
  have h2 := Int.emod_lt_of_pos (m - l - 1) hk
  have h3 := Int.emod_add_mul_ediv (m - l - 1) ((d : ℤ) + 1)
  set u := l + 1 + (m - l - 1) % ((d : ℤ) + 1) with hu
  set t := (m - l - 1) / ((d : ℤ) + 1) with ht
  rw [show m = u + t * (d + 1) by linarith, sweepHeight_turns]
  have h := sweepHeight_crossing hlr hr (m := u) (by omega) (by omega)
  split_ifs at h
  exacts [h.ne', h.ne]

omit [NeZero d] in
/-- The line of slope one at a slot of the lines. -/
theorem sweepY_natAdd (b : Fin 1) (θ : ℝ) : sweepY d (Fin.natAdd d b) θ = θ := by
  simp [sweepY, lineY, Subsingleton.elim b 0]

/-- Where the sweeping line meets a line is a crossing, and where they meet at `0` it is the
line of the slot `0`. -/
theorem exists_crossing {j : Fin d} {θ : ℝ}
    (he : Circle.exp (lineY d (-1) j θ) = Circle.exp θ) :
    ∃ m : ℤ, θ = 2 * Real.pi * m / (d + 1) ∧ (θ = 0 → j.val = 0) := by
  obtain ⟨t, ht⟩ := Circle.exp_eq_exp.1 he
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have e : ((d : ℝ) + 1) * θ = 2 * Real.pi * (((j.val : ℤ) - t * d : ℤ) : ℝ) := by
    simp only [lineY, Int.cast_neg, Int.cast_one] at ht
    field_simp at ht
    push_cast
    linarith
  refine ⟨(j.val : ℤ) - t * d, by field_simp; linarith, fun h => ?_⟩
  rw [h, mul_zero, zero_eq_mul] at e
  have e' : (j.val : ℤ) = t * d := by
    have := e.resolve_left Real.two_pi_pos.ne'
    exact sub_eq_zero.1 (Int.cast_eq_zero.1 this)
  have : ((j.val : ℤ)) % d = 0 := by rw [e', Int.mul_emod_left]
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at this
  exact_mod_cast this

/-- **The sweeping loop.** -/
theorem isLoop_sweep (hlr : l ≤ r) (hr : r ≤ l + (d + 1)) :
    IsLoop (sweepPerm d) (sweepY d) (sweepH d l r) := by
  refine isLoop_append (isLoop_line d (-1) 0)
    { contDiff_y := (isLoop_line 1 1 0).contDiff_y
      contDiff_h := fun _ => contDiff_sweepHeight
      inj := fun _ a b _ _ => Subsingleton.elim a b
      shift_y := (isLoop_line 1 1 0).shift_y
      shift_h := fun _ θ => sweepHeight_periodic θ }
    fun θ j b he => ?_
  rw [show lineY 1 1 b θ = θ by simp [lineY, Subsingleton.elim b 0]] at he
  obtain ⟨m, rfl, -⟩ := exists_crossing he
  exact (sweepHeight_ne_zero hlr hr m).symm

omit [NeZero d] in
/-- The angles by the numbers of the slots. -/
theorem sweepY_eq (k : Fin (d + 1)) (θ : ℝ) :
    sweepY d k θ = if k.val = d then θ else (2 * Real.pi * k.val - θ) / d := by
  induction k using Fin.addCases with
  | left j => simp [sweepY, lineY, j.isLt.ne]; ring
  | right b => rw [if_pos (by simp [Subsingleton.elim b 0]), sweepY_natAdd]

omit [NeZero d] in
/-- The heights by the numbers of the slots. -/
theorem sweepH_eq (k : Fin (d + 1)) (θ : ℝ) :
    sweepH d l r k θ = if k.val = d then sweepHeight d l r θ else 0 := by
  induction k using Fin.addCases with
  | left j => simp [sweepH, j.isLt.ne]
  | right b => simp [sweepH, Subsingleton.elim b 0]

/-- The monodromy by the numbers of the slots. -/
theorem sweepPerm_val (k : Fin (d + 1)) :
    (sweepPerm d k).val = if k.val = d then d else if k.val = 0 then d - 1 else k.val - 1 := by
  induction k using Fin.addCases with
  | left j =>
    have h := coe_slot d ((j.val : ℤ) + -1)
    rw [sweepPerm, stackPerm_castAdd, Fin.val_castAdd, Fin.val_castAdd, if_neg j.isLt.ne,
      show linePerm d (-1) j = slot d ((j.val : ℤ) + -1) from rfl]
    split_ifs with h0
    · rw [h0] at h ⊢
      have e : ((0 : ℕ) : ℤ) + -1 = (d - 1 : ℤ) + (-1) * d := by ring
      rw [e, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by have := NeZero.pos d; omega)
        (by omega)] at h
      rw [e]
      omega
    · rw [Int.emod_eq_of_lt (by omega) (by omega)] at h
      omega
  | right b => simp [sweepPerm, stackPerm_natAdd, Subsingleton.elim b 0]

variable {R : Type*} [CommRing R] {a z δ : R}

/-- **The sweeping line below everywhere**: the product of the two lines. -/
theorem element_sweep_empty (m : ℤ) :
    element a z δ (isLoop_sweep (d := d) (l := m) (r := m) le_rfl (by omega)) =
      (element a z δ (isLoop_line d (-1) 0) * element a z δ (isLoop_line 1 1 (-1)) :
        FramedSkeinAlgebra Surface.torusOrientation a z δ) := by
  rw [element_mul _ _ fun _ _ _ => neg_one_lt_zero]
  refine element_congr (loopClass_eq_of_homotopic (Homotopic.of_heights (σ := 0)
    (isLoop_sweep (d := d) (l := m) (r := m) le_rfl (by omega))
    (isLoop_append (isLoop_line d (-1) 0) (isLoop_line 1 1 (-1)) fun _ _ _ _ => by norm_num)
    fun θ _ k k' _ _ hlt => ?_) _ _)
  have hle : sweepHeight d m m θ ≤ 0 := neg_nonpos.2 (mul_self_nonneg _)
  induction k using Fin.addCases <;> induction k' using Fin.addCases <;>
    simp only [sweepH, Fin.append_left, Fin.append_right] at hlt ⊢ <;> linarith

/-- **The sweeping line above everywhere**: the product in the other order. -/
theorem element_sweep_full (m : ℤ) :
    element a z δ (isLoop_sweep (d := d) (l := m) (r := m + (d + 1)) (by omega) le_rfl) =
      (element a z δ (isLoop_line 1 1 1) * element a z δ (isLoop_line d (-1) 0) :
        FramedSkeinAlgebra Surface.torusOrientation a z δ) := by
  rw [element_mul' _ _ fun _ _ _ => zero_lt_one]
  refine element_congr (loopClass_eq_of_homotopic (Homotopic.of_heights (σ := 0)
    (isLoop_sweep (d := d) (l := m) (r := m + (d + 1)) (by omega) le_rfl)
    (isLoop_append (isLoop_line d (-1) 0) (isLoop_line 1 1 1) fun _ _ _ _ => by norm_num)
    fun θ _ k k' _ _ hlt => ?_) _ _)
  have hk : ((d : ℝ) + 1) ≠ 0 := by positivity
  have hge : 0 ≤ sweepHeight d m (m + (d + 1)) θ := by
    rw [sweepHeight, show θ / 2 - Real.pi * (((m + (d + 1) : ℤ) : ℝ) + 1 / 2) / (d + 1) =
      θ / 2 - Real.pi * ((m : ℝ) + 1 / 2) / (d + 1) - Real.pi by push_cast; field_simp; ring,
      Real.sin_sub_pi, mul_neg, neg_neg]
    exact mul_self_nonneg _
  induction k using Fin.addCases <;> induction k' using Fin.addCases <;>
    simp only [sweepH, Fin.append_left, Fin.append_right] at hlt ⊢ <;> linarith

/-- **Rotation** moves the interval of crossings by one. -/
theorem element_sweep_succ (hlr : l ≤ r) (hr : r ≤ l + (d + 1)) :
    element a z δ (isLoop_sweep hlr hr) =
      element a z δ (isLoop_sweep (d := d) (l := l + 1) (r := r + 1) (by omega) (by omega)) := by
  set c := 2 * Real.pi / ((d : ℝ) + 1) with hc
  have hk : ((d : ℝ) + 1) ≠ 0 := by positivity
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  obtain ⟨Y, Z, -, -, hYZ, -, -, e1, e2⟩ := Homotopic.comp_add (isLoop_sweep hlr hr)
    (g := fun _ => -c) contDiff_const fun _ => rfl
  have H₁ : IsLoop (sweepPerm d) (fun k θ => sweepY d k (θ + -c))
      (fun k θ => sweepH d l r k (θ + -c)) := by
    rw [← e1, ← e2]; exact hYZ 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨Y', Z', -, -, hYZ', -, -, e1', e2'⟩ := Homotopic.add_const H₁ c
  have H₂ : IsLoop (sweepPerm d) (fun k θ => sweepY d k (θ + -c) + c)
      (fun k θ => sweepH d l r k (θ + -c)) := by
    rw [← e1', ← e2']; exact hYZ' 1 (right_mem_Icc.2 zero_le_one)
  refine element_congr ?_
  rw [loopClass_eq_of_homotopic (Homotopic.comp_add (isLoop_sweep hlr hr)
      (g := fun _ => -c) contDiff_const fun _ => rfl) _ H₁,
    loopClass_eq_of_homotopic (Homotopic.add_const H₁ c) H₁ H₂]
  refine (loopClass_relabel H₂ (sweepPerm d) _ (fun k θ => ?_) fun k θ => ?_).symm
  · induction k using Fin.addCases with
    | left j =>
      rw [sweepPerm, stackPerm_castAdd, sweepY, Fin.append_left, Fin.append_left,
        show linePerm d (-1) j = slot d ((j.val : ℤ) + -1) from rfl,
        Circle.exp_add (lineY d (-1) _ _), exp_lineY_slot, ← Circle.exp_add, lineY]
      congr 1
      rw [hc]
      push_cast
      field_simp
      ring
    | right b =>
      simp only [sweepPerm, stackPerm_natAdd, sweepY_natAdd]
      congr 1
      ring
  · induction k using Fin.addCases with
    | left j => simp [sweepPerm, stackPerm_castAdd, sweepH]
    | right b =>
      simp only [sweepPerm, stackPerm_natAdd, sweepH, Fin.append_right, sweepHeight]
      rw [hc]
      congr 2
      all_goals congr 1; push_cast; field_simp; ring

end Homfly.TorusLoop
