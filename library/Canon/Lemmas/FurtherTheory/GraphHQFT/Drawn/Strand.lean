/-
The strands of a drawn closed braid.
-/
import Canon.Lemmas.Braid.ClosedBraid.Link
import Canon.Lemmas.Braid.ClosedBraid.Strand
import Canon.FieldTheoryResults.SurgeryHQFT.Presentation

/-!
# The strands of a drawn closed braid

A drawn strand stands in a slot about the angle `0`, follows the word over the middle half of a
turn, and goes on from the next slot.  Distinct strands keep the distance `1`.

## Main results

* `FieldTheoryResults.SurgeryHQFT.eq_of_spacePoint_eq`: points of space over points of pages.
* `FieldTheoryResults.SurgeryHQFT.Exact.contDiff_drawnPoint`: drawn strands are smooth.
* `FieldTheoryResults.SurgeryHQFT.Exact.one_le_norm_drawnPoint_sub`: different strands keep apart.
-/

open Set Function
open Braid Braid.ClosedBraid
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {n : ℕ}

/-- The point of space over a point of a page does not change after full turns. -/
theorem spacePoint_add_int_mul (p : ℂ) (θ : ℝ) (j : ℤ) :
    spacePoint n p (θ + j * (2 * Real.pi)) = spacePoint n p θ :=
  cyl_add_int_mul_two_pi _ _ _

/-- The height of a point of space over a point of a page. -/
theorem spacePoint_apply_two (p : ℂ) (θ : ℝ) : spacePoint n p θ 2 = -p.im := by
  simp [spacePoint, cyl, pagePos]

/-- The squared distance from the origin of a point over a point of a page. -/
theorem norm_sq_spacePoint (p : ℂ) (θ : ℝ) :
    ‖spacePoint n p θ‖ ^ 2 = ((n : ℝ) - p.re) ^ 2 + p.im ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, spacePoint, cyl, pagePos]
  linear_combination ((n : ℝ) - p.re) ^ 2 * Real.cos_sq_add_sin_sq θ

/-- **Points over pages** agree only over the same point, the second being off the axis. -/
theorem eq_of_spacePoint_eq {p q : ℂ} {θ θ' : ℝ} (hp : p.re ≤ n) (hq : q.re < n)
    (h : spacePoint n p θ = spacePoint n q θ') :
    p = q ∧ ∃ j : ℤ, θ = θ' + j * (2 * Real.pi) := by
  have hn := congrArg (fun y => ‖y‖ ^ 2) h
  have h2 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) h
  simp only [norm_sq_spacePoint, spacePoint_apply_two, neg_inj] at hn h2
  rw [h2, add_left_inj] at hn
  have hre : p.re = q.re := by
    have := (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).1 hn
    linarith
  obtain ⟨-, j, hj⟩ := cyl_eq_cyl (show 0 < (pagePos n p).1 by simp [pagePos]; linarith)
    (show 0 < (pagePos n q).1 by simp [pagePos]; linarith) h
  exact ⟨Complex.ext hre h2, j, by linarith⟩

/-- The imaginary parts of drawn strands. -/
theorem abs_im_drawnPoint_le (w : List (Fin (n - 1) × Bool)) (k : Fin n) (θ : ℝ) :
    |(drawnPoint w k θ).im| ≤ 1 / 2 :=
  strand_abs_im_le w _ _

namespace Exact

/-- The two halves of a turning pair and the points beside them keep a distance of one. -/
theorem one_le_norm_halfTurn_sub (a : Fin (n - 1) × Bool) {k k' : Fin n} (h : k ≠ k') (s : ℝ) :
    1 ≤ ‖halfTurn a k s - halfTurn a k' s‖ := by
  have hexp : ‖Complex.exp (turnAngle a.2 s * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hv : k.val ≠ k'.val := fun e => h (Fin.ext e)
  by_cases hk : k.val = a.1.val <;> by_cases hk1 : k.val = a.1.val + 1 <;>
    by_cases hl : k'.val = a.1.val <;> by_cases hl1 : k'.val = a.1.val + 1 <;> try omega
  · rw [halfTurn_left a hk, halfTurn_right a hl1]
    rw [show ∀ x y : ℂ, x - 1 / 2 * y - (x + 1 / 2 * y) = -y from fun x y => by ring,
      norm_neg, hexp]
  · rw [halfTurn_other a hl hl1]
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, Complex.natCast_re]
    obtain ⟨h1, h2⟩ := halfTurn_left_re a hk s
    rcases Nat.lt_or_ge k'.val a.1.val with h' | h'
    · have : (k'.val : ℝ) + 1 ≤ a.1.val := by exact_mod_cast h'
      exact le_trans (by linarith) (le_abs_self _)
    · have : (a.1.val : ℝ) + 2 ≤ k'.val := by exact_mod_cast (show a.1.val + 2 ≤ k'.val by omega)
      exact le_trans (by linarith) (neg_le_abs _)
  · rw [halfTurn_right a hk1, halfTurn_left a hl]
    rw [show ∀ x y : ℂ, x + 1 / 2 * y - (x - 1 / 2 * y) = y from fun x y => by ring, hexp]
  · rw [halfTurn_other a hl hl1]
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, Complex.natCast_re]
    obtain ⟨h1, h2⟩ := halfTurn_right_re a hk1 s
    rcases Nat.lt_or_ge k'.val a.1.val with h' | h'
    · have : (k'.val : ℝ) + 1 ≤ a.1.val := by exact_mod_cast h'
      exact le_trans (by linarith) (le_abs_self _)
    · have : (a.1.val : ℝ) + 2 ≤ k'.val := by exact_mod_cast (show a.1.val + 2 ≤ k'.val by omega)
      exact le_trans (by linarith) (neg_le_abs _)
  · rw [halfTurn_other a hk hk1]
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, Complex.natCast_re]
    obtain ⟨h1, h2⟩ := halfTurn_left_re a hl s
    rcases Nat.lt_or_ge k.val a.1.val with h' | h'
    · have : (k.val : ℝ) + 1 ≤ a.1.val := by exact_mod_cast h'
      exact le_trans (by linarith) (neg_le_abs _)
    · have : (a.1.val : ℝ) + 2 ≤ k.val := by exact_mod_cast (show a.1.val + 2 ≤ k.val by omega)
      exact le_trans (by linarith) (le_abs_self _)
  · rw [halfTurn_other a hk hk1]
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, Complex.natCast_re]
    obtain ⟨h1, h2⟩ := halfTurn_right_re a hl1 s
    rcases Nat.lt_or_ge k.val a.1.val with h' | h'
    · have : (k.val : ℝ) + 1 ≤ a.1.val := by exact_mod_cast h'
      exact le_trans (by linarith) (neg_le_abs _)
    · have : (a.1.val : ℝ) + 2 ≤ k.val := by exact_mod_cast (show a.1.val + 2 ≤ k.val by omega)
      exact le_trans (by linarith) (le_abs_self _)
  · rw [halfTurn_other a hk hk1, halfTurn_other a hl hl1]
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, Complex.natCast_re, Complex.natCast_re]
    rcases Nat.lt_or_ge k.val k'.val with h' | h'
    · have : (k.val : ℝ) + 1 ≤ k'.val := by exact_mod_cast h'
      exact le_trans (by linarith) (neg_le_abs _)
    · have : (k'.val : ℝ) + 1 ≤ k.val := by exact_mod_cast (show k'.val + 1 ≤ k.val by omega)
      exact le_trans (by linarith) (le_abs_self _)

/-- The strands keep a distance of one. -/
theorem one_le_norm_strand_sub (w : List (Fin (n - 1) × Bool)) {k k' : Fin n} (h : k ≠ k') (t : ℝ) :
    1 ≤ ‖strand w k t - strand w k' t‖ := by
  induction w generalizing k k' t with
  | nil =>
    rw [strand_nil, strand_nil]
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, Complex.natCast_re, Complex.natCast_re]
    rcases Nat.lt_or_gt_of_ne (fun e => h (Fin.ext e)) with h' | h'
    · have : (k.val : ℝ) + 1 ≤ k'.val := by exact_mod_cast h'
      exact le_trans (by linarith) (neg_le_abs _)
    · have : (k'.val : ℝ) + 1 ≤ k.val := by exact_mod_cast h'
      exact le_trans (by linarith) (le_abs_self _)
  | cons a w ih =>
    rcases le_or_gt t 1 with ht | ht
    · rw [strand_cons_of_le a w k ht, strand_cons_of_le a w k' ht]
      exact one_le_norm_halfTurn_sub a h t
    · rw [strand_cons_of_one_le a w k ht.le, strand_cons_of_one_le a w k' ht.le]
      exact ih (fun e => h ((BraidGroup.adjSwap n a.1).injective e)) _

variable (w : List (Fin (n - 1) × Bool))

/-- After full turns a drawn strand is the strand through the slot it has reached. -/
theorem drawnPoint_add_int_mul (k : Fin n) (θ : ℝ) (j : ℤ) :
    drawnPoint w k (θ + j * (2 * Real.pi)) = drawnPoint w ((strandPerm w ^ j) k) θ := by
  have e : (θ + j * (2 * Real.pi)) / (2 * Real.pi) = θ / (2 * Real.pi) + j := by
    field_simp
  simp only [drawnPoint, e, Int.floor_add_intCast, Int.fract_add_intCast, zpow_add,
    Equiv.Perm.mul_apply]

/-- A drawn strand stands in its slot up to a quarter turn from the angle `0`. -/
theorem drawnPoint_of_abs_le (k : Fin n) {θ : ℝ} (hθ : |θ| ≤ Real.pi / 2) :
    drawnPoint w k θ = (k.val : ℂ) := by
  have hpi := Real.two_pi_pos
  obtain ⟨hl, hr⟩ := abs_le.1 hθ
  have hr' : θ / (2 * Real.pi) ≤ 1 / 4 := (div_le_iff₀ hpi).2 (by linarith)
  rcases le_or_gt 0 θ with h | h
  · have hf : ⌊θ / (2 * Real.pi)⌋ = 0 :=
      Int.floor_eq_zero_iff.2 ⟨div_nonneg h hpi.le, by linarith⟩
    rw [drawnPoint, Int.fract, hf, zpow_zero, Equiv.Perm.one_apply, strand_of_nonpos]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by push_cast; linarith)
  · have hl' : -(1 / 4) ≤ θ / (2 * Real.pi) := (le_div_iff₀ hpi).2 (by linarith)
    have hf : ⌊θ / (2 * Real.pi)⌋ = -1 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith,
        by push_cast; linarith [div_neg_of_neg_of_pos h hpi]⟩
    rw [drawnPoint, Int.fract, hf, strand_of_length_le, ← Equiv.Perm.mul_apply, zpow_neg_one,
      mul_inv_cancel, Equiv.Perm.one_apply]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by push_cast; linarith)

/-- A drawn strand is smooth. -/
theorem contDiff_drawnPoint (k : Fin n) : ContDiff ℝ ∞ (drawnPoint w k) := by
  have hpi := Real.two_pi_pos
  refine contDiff_iff_contDiffAt.2 fun θ => ?_
  rcases eq_or_ne (Int.fract (θ / (2 * Real.pi))) 0 with h | h
  · -- about a whole number of turns the strand stands still
    have hθ : θ = ⌊θ / (2 * Real.pi)⌋ * (2 * Real.pi) := by
      rw [← sub_eq_zero.1 h, div_mul_cancel₀ _ hpi.ne']
    refine (contDiffAt_const (c := (((strandPerm w ^ ⌊θ / (2 * Real.pi)⌋) k).val : ℂ)))
      |>.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds θ (half_pos Real.pi_pos)] with s hs
    rw [← drawnPoint_of_abs_le w _ (θ := s - θ) hs.le, ← drawnPoint_add_int_mul, ← hθ,
      sub_add_cancel]
  · -- elsewhere the number of turns is constant
    have h0 : (⌊θ / (2 * Real.pi)⌋ : ℝ) < θ / (2 * Real.pi) :=
      sub_pos.1 ((Int.fract_nonneg _).lt_of_ne' h)
    refine ((contDiff_strand w ((strandPerm w ^ ⌊θ / (2 * Real.pi)⌋) k)).comp
      (f := fun s : ℝ => w.length * (2 * (s / (2 * Real.pi) - ⌊θ / (2 * Real.pi)⌋) - 1 / 2))
      (by fun_prop)).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_id.div_const (2 * Real.pi)).continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds h0 (Int.lt_floor_add_one _))] with s hs
    have hf : ⌊s / (2 * Real.pi)⌋ = ⌊θ / (2 * Real.pi)⌋ := Int.floor_eq_iff.2 ⟨hs.1.le, hs.2⟩
    simp only [drawnPoint, Int.fract, hf, Function.comp_apply]

/-- A drawn strand stays at the radii of the slots. -/
theorem drawnPoint_re_mem (k : Fin n) (θ : ℝ) :
    0 ≤ (drawnPoint w k θ).re ∧ (drawnPoint w k θ).re ≤ (n : ℝ) - 1 :=
  strand_re_mem w _ _

/-- Different drawn strands keep a distance of one. -/
theorem one_le_norm_drawnPoint_sub {k k' : Fin n} (h : k ≠ k') (θ : ℝ) :
    1 ≤ ‖drawnPoint w k θ - drawnPoint w k' θ‖ :=
  one_le_norm_strand_sub w (fun e => h (Equiv.injective _ e)) _

/-- Drawn strands within a half of each other in both coordinates are one. -/
theorem eq_of_drawnPoint_near {k k' : Fin n} {θ : ℝ}
    (hre : |(drawnPoint w k θ).re - (drawnPoint w k' θ).re| < 1 / 2)
    (him : |(drawnPoint w k θ).im - (drawnPoint w k' θ).im| ≤ 1 / 2) : k = k' := by
  by_contra h
  have h1 := one_le_norm_drawnPoint_sub w h θ
  have h2 := Complex.norm_le_abs_re_add_abs_im (drawnPoint w k θ - drawnPoint w k' θ)
  rw [Complex.sub_re, Complex.sub_im] at h2
  linarith

end Exact

end FieldTheoryResults.SurgeryHQFT

end
