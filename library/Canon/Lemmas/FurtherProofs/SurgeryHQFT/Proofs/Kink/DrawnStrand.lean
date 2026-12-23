/-
The strands of a drawing as curves in space.
-/
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Present.BoxLoop

/-!
# Drawn strands

The strand through the slot `k` at the angle `0`, as a curve of space parametrised by its angle,
and the change of parameters of a drawn arc.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.drawnStrand w k`: the curve.

## Main results

* `FieldTheoryResults.SurgeryHQFT.drawnStrand_eq_iff`: when two points of strands coincide.
* `FieldTheoryResults.SurgeryHQFT.exists_drawnAngle_inverse`: the angle of a drawn arc has a smooth inverse.
-/

open Set Function
open Braid Braid.ClosedBraid FieldTheoryResults.Orbifold
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {M : ℕ} (w : List (Fin (M - 1) × Bool))

/-- The point at the angle `θ` of the drawn strand through the slot `k`. -/
def drawnStrand (k : Fin M) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  spacePoint M (drawnPoint w k θ) θ

/-- A drawn loop runs along a drawn strand. -/
theorem drawnLoop_eq_drawnStrand (k : Fin M) (t : ℝ) :
    drawnLoop w k t = drawnStrand w k (minimalPeriod (strandPerm w) k * t) :=
  rfl

/-- The middle line of a drawn arc runs along a drawn strand. -/
theorem drawnArc_mid (k : Fin M) (r : ℕ) (t : ℝ) :
    drawnArc w k r (1 / 2, t, 0) = drawnStrand w k (drawnAngle r (1 - t)) := by
  simp [drawnArc, drawnStrand]

/-- The drawn strands are smooth. -/
theorem contDiff_drawnStrand (k : Fin M) : ContDiff ℝ ∞ (drawnStrand w k) :=
  contDiff_cyl (((isConfLoop_drawnPoint w).contDiff_r k).prodMk
    ((isConfLoop_drawnPoint w).contDiff_z k)) contDiff_id

/-- A point of a drawn strand has nonzero velocity. -/
theorem deriv_drawnStrand_ne_zero (k : Fin M) (θ : ℝ) : deriv (drawnStrand w k) θ ≠ 0 := by
  have h := deriv_cyl_ne_zero (P := fun θ => pagePos M (drawnPoint w k θ))
    (((isConfLoop_drawnPoint w).contDiff_r k).prodMk ((isConfLoop_drawnPoint w).contDiff_z k))
    (fun θ => (isConfLoop_drawnPoint w).pos k θ) one_pos θ
  simp only [one_mul] at h
  exact h

/-- Whole turns move a strand to the slot in which it has arrived. -/
theorem drawnStrand_add_int (k : Fin M) (θ : ℝ) (i : ℤ) :
    drawnStrand w k (θ + i * (2 * Real.pi)) = drawnStrand w ((strandPerm w ^ i) k) θ := by
  have h1 := (isConfLoop_drawnPoint w).shift_r_int i k θ
  have h2 := (isConfLoop_drawnPoint w).shift_z_int i k θ
  simp only [drawnStrand, spacePoint]
  rw [show pagePos M (drawnPoint w k (θ + i * (2 * Real.pi))) =
    pagePos M (drawnPoint w ((strandPerm w ^ i) k) θ) from Prod.ext h1 h2,
    cyl_add_int_mul_two_pi]

/-- Near the angle `0` a strand stands in its slot. -/
theorem drawnStrand_of_abs_le (k : Fin M) {θ : ℝ} (hθ : |θ| ≤ Real.pi / 2) :
    drawnStrand w k θ = cyl ((M : ℝ) - k.val, 0) θ := by
  rw [drawnStrand, spacePoint, pagePos_drawnPoint_of_abs_le w k hθ]

/-- **Coinciding points of strands.** -/
theorem drawnStrand_eq_iff {k l : Fin M} {θ θ' : ℝ} :
    drawnStrand w k θ = drawnStrand w l θ' ↔
      ∃ i : ℤ, θ = θ' + i * (2 * Real.pi) ∧ (strandPerm w ^ i) k = l := by
  refine ⟨fun h => ?_, fun ⟨i, hθ, hk⟩ => by rw [hθ, drawnStrand_add_int, hk]⟩
  have hc := isConfLoop_drawnPoint w
  obtain ⟨e, i, hi⟩ := cyl_eq_cyl (p := pagePos M (drawnPoint w k θ))
    (p' := pagePos M (drawnPoint w l θ')) (hc.pos k θ) (hc.pos l θ') h
  have hθ : θ = θ' + i * (2 * Real.pi) := by linarith
  refine ⟨i, hθ, hc.inj θ' _ _ ?_ ?_⟩
  · rw [← hc.shift_r_int i k θ', ← hθ]
    exact congrArg Prod.fst e
  · rw [← hc.shift_z_int i k θ', ← hθ]
    exact congrArg Prod.snd e

/-- A drawn coupon has the middles of its inputs and outputs in the slots. -/
theorem drawnCoupon_port {p i r : ℕ} (hi : i < r) (k : Fin M) (hk : (k : ℕ) = p + i) (t : ℝ) :
    drawnCoupon M p r (portPlace r i (1 / 2), t, 0) =
      cyl ((M : ℝ) - k.val, 0) (Real.pi / 4 * (1 - 2 * t)) := by
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hne : 4 * (r : ℝ) - 1 ≠ 0 := by linarith
  have hk' : (k.val : ℝ) = p + i := by exact_mod_cast hk
  have e : (p : ℝ) - 3 / 8 + portPlace r i (1 / 2) * ((r : ℝ) - 1 / 4) = k.val := by
    rw [hk', portPlace]
    field_simp
    ring
  simp only [drawnCoupon, spacePoint, e, zero_div, Complex.ofReal_zero, zero_mul, sub_zero,
    pagePos, Complex.ofReal_re, Complex.ofReal_im, neg_zero]

/-- A drawn arc sets out at the angle `π / 4`. -/
theorem drawnAngle_zero (r : ℕ) : drawnAngle r 0 = Real.pi / 4 := by
  simp [drawnAngle, Real.smoothTransition.zero_of_nonpos]

/-- A drawn arc arrives an eighth of a turn before its `r` turns are full. -/
theorem drawnAngle_one (r : ℕ) : drawnAngle r 1 = -(Real.pi / 4) + 2 * Real.pi * r := by
  rw [drawnAngle, Real.smoothTransition.one_of_one_le (by norm_num)]
  ring

/-- **The inverse of the angle of a drawn arc.** -/
theorem exists_drawnAngle_inverse {r : ℕ} (hr : 0 < r) :
    (∀ s, 0 < deriv (drawnAngle r) s) ∧ ContDiff ℝ ∞ (drawnAngle r) ∧
      ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ θ, 0 < deriv g θ) ∧ (∀ s, g (drawnAngle r s) = s) ∧
        ∀ θ, drawnAngle r (g θ) = θ := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hs : ContDiff ℝ ∞ (drawnAngle r) := by
    unfold drawnAngle
    exact (contDiff_const.add (contDiff_const.mul contDiff_id)).add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  let T : ℝ → ℝ := fun s => Real.smoothTransition (3 * s - 1)
  have hT : ContDiff ℝ ∞ T :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hTd : ∀ s, 0 ≤ deriv T s := fun s => (Real.smoothTransition.monotone.comp
    (fun a b h => by linarith : Monotone fun s : ℝ => 3 * s - 1)).deriv_nonneg
  have hd : ∀ s, HasDerivAt (drawnAngle r)
      (3 * Real.pi / 2 + 2 * Real.pi * ((r : ℝ) - 1) * deriv T s) s := fun s => by
    have h1 : HasDerivAt T (deriv T s) s := ((hT.differentiable (by simp)) s).hasDerivAt
    exact ((((hasDerivAt_id' s).const_mul (3 * Real.pi / 2)).const_add (Real.pi / 4)).add
      (h1.const_mul _)).congr_deriv (by ring)
  have hpos : ∀ s, 0 < deriv (drawnAngle r) s := fun s => by
    rw [(hd s).deriv]
    have := mul_nonneg (mul_nonneg (mul_nonneg (zero_le_two (α := ℝ)) Real.pi_pos.le)
      (show (0 : ℝ) ≤ (r : ℝ) - 1 by linarith)) (hTd s)
    linarith [Real.pi_pos]
  -- rescaled to a bounded change of the identity
  set c : ℝ := 3 * Real.pi / 2 with hc
  have hc0 : 0 < c := by positivity
  let h : ℝ → ℝ := fun s => (drawnAngle r s - Real.pi / 4) / c
  have hhd : ∀ s, 0 < deriv h s := fun s => by
    rw [(((hd s).sub_const (Real.pi / 4)).div_const c).deriv]
    exact div_pos (by have := hpos s; rwa [(hd s).deriv] at this) hc0
  have hC : ∀ s, |h s - s| ≤ 2 * Real.pi * ((r : ℝ) - 1) / c := fun s => by
    have e : h s - s = 2 * Real.pi * ((r : ℝ) - 1) * T s / c := by
      simp only [h, drawnAngle, T, ← hc]
      field_simp
      ring
    have hn : (0 : ℝ) ≤ 2 * Real.pi * ((r : ℝ) - 1) := by
      have := Real.pi_pos
      nlinarith
    rw [e, abs_of_nonneg (div_nonneg (mul_nonneg hn (Real.smoothTransition.nonneg _)) hc0.le)]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hn (Real.smoothTransition.le_one _)) hc0.le
  obtain ⟨g, hgs, -, hgl, hgr⟩ :=
    exists_smooth_inverse ((hs.sub contDiff_const).div_const c) hhd hC
  let G : ℝ → ℝ := fun θ => g ((θ - Real.pi / 4) / c)
  have hGs : ContDiff ℝ ∞ G := hgs.comp ((contDiff_id.sub contDiff_const).div_const c)
  have hl : ∀ s, G (drawnAngle r s) = s := fun s => hgl s
  have hri : ∀ θ, drawnAngle r (G θ) = θ := fun θ => by
    have e : (drawnAngle r (G θ) - Real.pi / 4) / c = (θ - Real.pi / 4) / c :=
      hgr ((θ - Real.pi / 4) / c)
    field_simp at e
    linarith
  refine ⟨hpos, hs, G, hGs, fun θ => ?_, hl, hri⟩
  have h1 := (hd (G θ)).comp θ ((hGs.differentiable (by simp)) θ).hasDerivAt
  have h2 : HasDerivAt (drawnAngle r ∘ G) 1 θ := by
    rw [show drawnAngle r ∘ G = id from funext hri]
    exact hasDerivAt_id θ
  have h3 := h1.unique h2
  have h4 := hpos (G θ)
  rw [(hd (G θ)).deriv] at h4
  exact pos_of_mul_pos_right (h3.symm ▸ one_pos) h4.le

end FieldTheoryResults.SurgeryHQFT

end
