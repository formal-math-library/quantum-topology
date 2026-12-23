/-
The fields of a triple sheet before and after a half turn of its lanes.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.HalfTurn

/-!
# Fields for the half turn

The field of given turns may be made constant on the lanes up to the radius at which the half
turn ends.  The field which the half turn carries to it is explicit on the three lanes and is the
turned one from the middle on; it has the angle that joins the given turns to exchanged ones, the
middle lane turning once more.

## Main definitions and results

* `Lasagna.TwistModel.wideField`: the field with a constant part next to the outer sphere.
* `Lasagna.TwistModel.halfField`: the field before the half turn.
* `Lasagna.TwistModel.exists_halfAngle`: its angle.
-/

open scoped ContDiff Topology
open Set Filter Metric Function
open Lasagna.LevelSheet

noncomputable section

namespace Lasagna.TwistModel

variable {H : Slice → ℝ} {Φ : ℂ → ℂ}

/-- A triple sheet turned in `w` is one. -/
theorem IsTriple.rotate (hH : IsTriple H) (c : ℝ) :
    IsTriple fun q : Slice => H (turnUnit c * q.1, q.2) where
  contDiff := hH.contDiff.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  low_eq q hq := hH.low_eq (turnUnit c * q.1, q.2) (by
    simpa [norm_turnUnit] using hq)
  high_eq q hq := hH.high_eq (turnUnit c * q.1, q.2) (by
    simpa [norm_turnUnit] using hq)
  regular q hq h0 := by
    set Q : Slice →L[ℝ] Slice := (turnUnit c • ContinuousLinearMap.fst ℝ ℂ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℂ ℝ) with hQ
    intro h
    refine hH.regular (turnUnit c * q.1, q.2) (by simpa [norm_turnUnit] using hq) h0
      (ContinuousLinearMap.ext fun v => ?_)
    have hd : HasFDerivAt (fun y : Slice => H (turnUnit c * y.1, y.2))
        ((fderiv ℝ H (Q q)).comp Q) q :=
      ((hH.contDiff.differentiable (by simp)) (Q q)).hasFDerivAt.comp q Q.hasFDerivAt
    have h1 := DFunLike.congr_fun (hd.fderiv.symm.trans h) ((turnUnit c)⁻¹ * v.1, v.2)
    simpa [hQ, turnUnit_ne_zero] using h1
  bounded q hq := hH.bounded (turnUnit c * q.1, q.2) hq

/-- The switch is odd. -/
theorem isOdd_cubicSheet {p t : ℝ → ℝ} : IsOdd (cubicSheet p t fun u => -t u) := fun q => by
  simp only [cubicSheet, norm_neg, Complex.neg_re]
  ring

/-- Next to the outer sphere the vector of a lane has the angle of the given turns. -/
theorem IsTriple.code_laneField_low (hH : IsTriple H) (hΦ : ∀ z, (fderiv ℝ Φ z).det ≠ 0)
    (p q r s : ℤ) {y : Slice} (hy : tripleFn H y = 0) (hu : ‖y.1‖ ^ 2 < 21 / 20) :
    ∃ c : ℝ, 0 < c ∧ code (tripleFn H) y ((0 : ℂ), laneField Φ y.2) =
      c • angleDir (tripleAngle Φ p q r s y) := by
  have hv : ∀ x : ℝ, laneVec Φ x ≠ 0 := fun x e => by
    have h := fderiv_laneVec hΦ x
    rw [e, map_zero] at h
    exact Complex.I_ne_zero h.symm
  obtain ⟨w, x⟩ := y
  obtain ⟨hz, hd⟩ := hH.low_zero (q := (w, x)) hu
  have hcode : code (tripleFn H) (w, x) ((0 : ℂ), laneField Φ x) =
      ⟨fderiv ℝ (tripleFn H) (w, x) ((0 : ℂ), (laneField Φ x).re), (laneField Φ x).im⟩ :=
    code_apply _ _ _
  obtain ⟨a, b, c⟩ := threePoint_values (laneAngle 2 (laneVec Φ (-1)) + 2 * Real.pi * q)
    (laneAngle (-1) (laneVec Φ 0) + 2 * Real.pi * r) (laneAngle 2 (laneVec Φ 1) + 2 * Real.pi * s)
  simp only [hcode, hd, tripleAngle,
    fall_eq_one (by norm_num : (0 : ℝ) < 1 / 4) (show ‖w‖ ^ 2 ≤ 3 / 2 - 1 / 4 by linarith),
    one_mul, sub_self, zero_mul, add_zero]
  rcases hz.1 hy with e | e | e <;> obtain rfl : x = _ := e
  · rw [a, laneField_apply Φ (Or.inl rfl), show (3 * (-1 : ℝ) ^ 2 - 1) = 2 by norm_num]
    exact exists_eq_smul_angleDir two_ne_zero (hv _) q
  · rw [b, laneField_apply Φ (Or.inr (Or.inl rfl)),
      show (3 * (0 : ℝ) ^ 2 - 1) = -1 by norm_num]
    exact exists_eq_smul_angleDir (by norm_num) (hv _) r
  · rw [c, laneField_apply Φ (Or.inr (Or.inr rfl)), show (3 * (1 : ℝ) ^ 2 - 1) = 2 by norm_num]
    exact exists_eq_smul_angleDir two_ne_zero (hv _) s

/-- The weight of the part of the lanes in which the field is constant. -/
def wideWeight (u : ℝ) : ℝ := fall (209 / 200) (1 / 500) u

/-- The field of given turns, constant on the lanes up to the parameter `1.043`. -/
def wideField (Φ : ℂ → ℂ) (H : Slice → ℝ) (p q r s : ℤ) (y : Slice) : ℂ × ℂ :=
  (1 - wideWeight (‖y.1‖ ^ 2)) • tripleField Φ H p q r s y +
    wideWeight (‖y.1‖ ^ 2) • ((0 : ℂ), laneField Φ y.2)

theorem wideField_of_le {p q r s : ℤ} {y : Slice} (h : ‖y.1‖ ^ 2 ≤ 1043 / 1000) :
    wideField Φ H p q r s y = ((0 : ℂ), laneField Φ y.2) := by
  rw [wideField, wideWeight, fall_eq_one (by norm_num) (by linarith), sub_self, zero_smul,
    zero_add, one_smul]

theorem wideField_edge {p q r s : ℤ} {y : Slice} (h : windowFun y = 0) :
    wideField Φ H p q r s y = ((0 : ℂ), laneField Φ y.2) := by
  rcases norm_sq_eq_of_windowFun_eq_zero h with e | e
  · exact wideField_of_le (by rw [e]; norm_num)
  · rw [wideField, wideWeight, fall_eq_zero (by norm_num) (by rw [e]; norm_num), sub_zero, one_smul,
      zero_smul, add_zero, tripleField_edge' h]
where
  tripleField_edge' {p q r s : ℤ} {y : Slice} (h : windowFun y = 0) :
      tripleField Φ H p q r s y = ((0 : ℂ), laneField Φ y.2) := sheetField_edge h

theorem IsTriple.contDiff_wideField (hH : IsTriple H) (Φ : ℂ → ℂ) (p q r s : ℤ) :
    ContDiff ℝ ∞ (wideField Φ H p q r s) := by
  have hw : ContDiff ℝ ∞ fun y : Slice => wideWeight (‖y.1‖ ^ 2) :=
    contDiff_fall.comp ((contDiff_norm_sq ℝ).comp contDiff_fst)
  exact ((contDiff_const.sub hw).smul (hH.contDiff_tripleField Φ p q r s)).add
    (hw.smul (contDiff_const.prodMk ((contDiff_laneField Φ).comp contDiff_snd)))

/-- The wide field has the angle of the given turns. -/
theorem IsTriple.hasAngle_wideField (hH : IsTriple H) (hΦ : ∀ z, (fderiv ℝ Φ z).det ≠ 0)
    (p q r s : ℤ) :
    HasAngle (tripleFn H) (wideField Φ H p q r s) (tripleAngle Φ p q r s) := by
  obtain ⟨hc, hcode⟩ := hH.hasAngle_tripleField hΦ p q r s
  refine ⟨hc, fun y hy => ?_⟩
  obtain ⟨c, hc0, e⟩ := hcode y hy
  obtain ⟨w0, w1⟩ := fall_mem_Icc (b := 209 / 200) (w := 1 / 500) (u := ‖y.1‖ ^ 2)
  rcases eq_or_ne (wideWeight (‖y.1‖ ^ 2)) 0 with h | h
  · exact ⟨c, hc0, by simp [wideField, h, e]⟩
  · have hu : ‖y.1‖ ^ 2 < 21 / 20 := by
      by_contra hu
      exact h (fall_eq_zero (by norm_num) (by linarith [not_lt.1 hu]))
    obtain ⟨c', hc', e'⟩ := hH.code_laneField_low hΦ p q r s hy.1 hu
    refine ⟨(1 - wideWeight (‖y.1‖ ^ 2)) * c + wideWeight (‖y.1‖ ^ 2) * c', ?_, ?_⟩
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 w1) hc0.le)
        (mul_pos (lt_of_le_of_ne w0 (Ne.symm h)) hc')
    · rw [wideField, map_add, map_smul, map_smul, e, e', smul_smul, smul_smul, ← add_smul]

/-- The vector of a lane before the half turn, continued to all `x`. -/
def halfLaneField (Φ : ℂ → ℂ) (c x : ℝ) : ℂ :=
  threePoint (halfTurnVec Φ (-1) c) (halfTurnVec Φ 0 c) (halfTurnVec Φ 1 c) x

theorem halfLaneField_apply (Φ : ℂ → ℂ) (c : ℝ) {x : ℝ} (hx : x = -1 ∨ x = 0 ∨ x = 1) :
    halfLaneField Φ c x = halfTurnVec Φ x c := by
  obtain ⟨a, b, d⟩ :=
    threePoint_values (halfTurnVec Φ (-1) c) (halfTurnVec Φ 0 c) (halfTurnVec Φ 1 c)
  rcases hx with rfl | rfl | rfl
  exacts [a, b, d]

theorem halfLaneField_zero (Φ : ℂ → ℂ) (x : ℝ) : halfLaneField Φ 0 x = laneField Φ x := by
  simp only [halfLaneField, halfTurnVec_zero, laneField]

theorem halfLaneField_one (Φ : ℂ → ℂ) (x : ℝ) : halfLaneField Φ 1 x = -laneField Φ (-x) := by
  simp only [halfLaneField, halfTurnVec_one, laneField, threePoint, neg_zero, neg_neg,
    Complex.real_smul]
  push_cast
  ring

/-- The field which the half turn carries to `N`. -/
def halfField (Φ : ℂ → ℂ) (N : Slice → ℂ × ℂ) (y : Slice) : ℂ × ℂ :=
  if ‖y.1‖ ^ 2 < 104 / 100 then ((0 : ℂ), halfLaneField Φ (turnShare (‖y.1‖ ^ 2)) y.2)
  else flipField N y

/-- Where the share is one the two descriptions agree, if `N` is constant on the lanes there. -/
theorem halfField_eq_flipField {N : Slice → ℂ × ℂ}
    (hN : ∀ y : Slice, ‖y.1‖ ^ 2 ≤ 1043 / 1000 → N y = ((0 : ℂ), laneField Φ y.2)) {y : Slice}
    (h₁ : 207 / 200 ≤ ‖y.1‖ ^ 2) (h₂ : ‖y.1‖ ^ 2 ≤ 1043 / 1000) :
    ((0 : ℂ), halfLaneField Φ (turnShare (‖y.1‖ ^ 2)) y.2) = flipField N y := by
  have h := turnShare_eq_one h₁ (show ‖y.1‖ ^ 2 ≤ 217 / 100 by linarith)
  rw [flipField, flipPoint_of_share_one h, hN _ (by simpa using h₂), h, halfLaneField_one,
    turnUnit_one]
  simp

theorem contDiff_halfField (hΦs : ContDiff ℝ ∞ Φ) (hΦ : ∀ z, (fderiv ℝ Φ z).det ≠ 0)
    {N : Slice → ℂ × ℂ} (hNs : ContDiff ℝ ∞ N)
    (hN : ∀ y : Slice, ‖y.1‖ ^ 2 ≤ 1043 / 1000 → N y = ((0 : ℂ), laneField Φ y.2)) :
    ContDiff ℝ ∞ (halfField Φ N) := by
  have hu : Continuous fun y : Slice => ‖y.1‖ ^ 2 := continuous_fst.norm.pow 2
  have hv : ∀ x : ℝ, ContDiff ℝ ∞ fun y : Slice => halfTurnVec Φ x (turnShare (‖y.1‖ ^ 2)) :=
    fun x => (contDiff_halfTurnVec hΦs hΦ x).comp
      (contDiff_turnShare.comp ((contDiff_norm_sq ℝ).comp contDiff_fst))
  have hlow : ContDiff ℝ ∞ fun y : Slice =>
      ((0 : ℂ), halfLaneField Φ (turnShare (‖y.1‖ ^ 2)) y.2) := by
    have hx : ContDiff ℝ ∞ fun y : Slice => y.2 := contDiff_snd
    refine contDiff_const.prodMk ?_
    exact ((((hx.mul (hx.sub contDiff_const)).div_const 2).smul (hv (-1))).add
      ((contDiff_const.sub (hx.pow 2)).smul (hv 0))).add
        (((hx.mul (hx.add contDiff_const)).div_const 2).smul (hv 1))
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  rcases lt_or_ge (‖y.1‖ ^ 2) (1043 / 1000) with h | h
  · refine hlow.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hu.continuousAt.preimage_mem_nhds (Iio_mem_nhds h)] with z hz
    rcases lt_or_ge (‖z.1‖ ^ 2) (104 / 100) with h' | h'
    · rw [halfField, if_pos h']
    · rw [halfField, if_neg (not_lt.2 h'), halfField_eq_flipField hN (by linarith) (le_of_lt hz)]
  · refine (contDiff_flipField hNs).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hu.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (show (104 / 100 : ℝ) < ‖y.1‖ ^ 2 by linarith))] with z hz
    rw [halfField, if_neg (not_lt.2 (le_of_lt hz))]

theorem halfField_edge {N : Slice → ℂ × ℂ}
    (hN : ∀ y : Slice, windowFun y = 0 → N y = ((0 : ℂ), laneField Φ y.2)) {y : Slice}
    (h : windowFun y = 0) : halfField Φ N y = ((0 : ℂ), laneField Φ y.2) := by
  rcases norm_sq_eq_of_windowFun_eq_zero h with e | e
  · rw [halfField, if_pos (by rw [e]; norm_num), turnShare_eq_zero (Or.inl (by rw [e]; norm_num)),
      halfLaneField_zero]
  · have hs : turnShare (‖y.1‖ ^ 2) = 0 := turnShare_eq_zero (Or.inr (by rw [e]; norm_num))
    rw [halfField, if_neg (by rw [e]; norm_num), flipField, flipPoint_of_share_zero hs, hN y h, hs,
      turnUnit_zero]
    simp

/-- **The angle before the half turn.**  The turns `p`, `s + δ`, `r + 1`, `q - δ` at the edges
become the turns `p`, `q`, `r`, `s`. -/
theorem exists_halfAngle (hΦs : ContDiff ℝ ∞ Φ) (hΦ : ∀ z, (fderiv ℝ Φ z).det ≠ 0) :
    ∃ δ : ℤ, ∀ (H : Slice → ℝ), IsTriple H → IsOdd H → ∀ p q r s : ℤ,
      ∃ θ : Slice → ℝ, HasAngle (tripleFn (mirrorFn H))
        (halfField Φ (wideField Φ H p q r s)) θ ∧
        ∀ y ∈ window (tripleFn (mirrorFn H)), windowFun y = 0 →
          θ y = tripleAngle Φ p (s + δ) (r + 1) (q - δ) y := by
  obtain ⟨δ, φm, φ0, φp, hm, h0, hp, cm, c0, cp, em0, em1, e00, e01, ep0, ep1⟩ :=
    exists_halfTurnAngles hΦs hΦ
  refine ⟨δ, fun H hH ho p q r s => ?_⟩
  set c : Slice → ℝ := fun y => turnShare (‖y.1‖ ^ 2) with hc
  have hcc : Continuous c :=
    contDiff_turnShare.continuous.comp (continuous_fst.norm.pow 2)
  have hu : Continuous fun y : Slice => ‖y.1‖ ^ 2 := continuous_fst.norm.pow 2
  let θ₁ : Slice → ℝ := fun y => threePoint (φm (c y) + 2 * Real.pi * s)
    (φ0 (c y) + 2 * Real.pi * r) (φp (c y) + 2 * Real.pi * q) y.2
  let θ₂ : Slice → ℝ := fun y => tripleAngle Φ p q r s (flipPoint y) + Real.pi * c y
  let θ : Slice → ℝ := fun y => if ‖y.1‖ ^ 2 < 104 / 100 then θ₁ y else θ₂ y
  have hN : ∀ y : Slice, ‖y.1‖ ^ 2 ≤ 1043 / 1000 →
      wideField Φ H p q r s y = ((0 : ℂ), laneField Φ y.2) := fun y h => wideField_of_le h
  have hθ₁c : Continuous θ₁ := by
    have hx : Continuous fun y : Slice => y.2 := continuous_snd
    exact ((((hx.mul (hx.sub continuous_const)).div_const 2).smul
      ((hm.comp hcc).add continuous_const)).add ((continuous_const.sub (hx.pow 2)).smul
        ((h0.comp hcc).add continuous_const))).add
      (((hx.mul (hx.add continuous_const)).div_const 2).smul ((hp.comp hcc).add continuous_const))
  have hθ₂c : Continuous θ₂ :=
    ((contDiff_tripleAngle Φ p q r s).continuous.comp (continuous_fst.prodMk
      ((Real.continuous_cos.comp (continuous_const.mul hcc)).mul continuous_snd))).add
        (continuous_const.mul hcc)
  have hval : ∀ y : Slice, ‖y.1‖ ^ 2 < 21 / 20 → tripleFn (mirrorFn H) y = 0 →
      (y.2 = -1 ∧ θ₁ y = φm (c y) + 2 * Real.pi * s) ∨
      (y.2 = 0 ∧ θ₁ y = φ0 (c y) + 2 * Real.pi * r) ∨
      (y.2 = 1 ∧ θ₁ y = φp (c y) + 2 * Real.pi * q) := fun y hy h => by
    obtain ⟨a, b, d⟩ := threePoint_values (φm (c y) + 2 * Real.pi * s)
      (φ0 (c y) + 2 * Real.pi * r) (φp (c y) + 2 * Real.pi * q)
    rcases ((hH.mirror.low_zero hy).1).1 h with e | e | e
    · exact Or.inl ⟨e, by simp only [θ₁, e, a]⟩
    · exact Or.inr (Or.inl ⟨e, by simp only [θ₁, e, b]⟩)
    · exact Or.inr (Or.inr ⟨e, by simp only [θ₁, e, d]⟩)
  have hagree : ∀ y : Slice, 207 / 200 ≤ ‖y.1‖ ^ 2 → ‖y.1‖ ^ 2 < 21 / 20 →
      tripleFn (mirrorFn H) y = 0 → θ₁ y = θ₂ y := fun y h1 h2 h => by
    have hs : c y = 1 := turnShare_eq_one h1 (by linarith)
    obtain ⟨a, b, d⟩ := threePoint_values (laneAngle 2 (laneVec Φ (-1)) + 2 * Real.pi * q)
      (laneAngle (-1) (laneVec Φ 0) + 2 * Real.pi * r) (laneAngle 2 (laneVec Φ 1) + 2 * Real.pi * s)
    have hf : flipPoint y = (y.1, -y.2) := flipPoint_of_share_one hs
    have hfall : fall (3 / 2) (1 / 4) (‖y.1‖ ^ 2) = 1 := fall_eq_one (by norm_num) (by linarith)
    simp only [θ₂, hs, mul_one, tripleAngle, hf, hfall, one_mul, sub_self, zero_mul, add_zero]
    rcases hval y h2 h with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;>
      simp only [e', hs, em1, e01, ep1, e, neg_neg, neg_zero, a, b, d] <;> ring
  refine ⟨θ, ⟨fun y hy => ?_, fun y hy => ?_⟩, fun y hy hw => ?_⟩
  · rcases lt_or_ge (‖y.1‖ ^ 2) (1043 / 1000) with h | h
    · refine hθ₁c.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (hu.continuousAt.preimage_mem_nhds (Iio_mem_nhds h))] with z hz hz'
        rcases lt_or_ge (‖z.1‖ ^ 2) (104 / 100) with h' | h'
        · simp only [θ, if_pos h']
        · simp only [θ, if_neg (not_lt.2 h')]
          exact (hagree z (by linarith) (by linarith [show ‖z.1‖ ^ 2 < 1043 / 1000 from hz'])
            hz.1).symm
      · rcases lt_or_ge (‖y.1‖ ^ 2) (104 / 100) with h' | h'
        · simp only [θ, if_pos h']
        · simp only [θ, if_neg (not_lt.2 h')]
          exact (hagree y (by linarith) (by linarith) hy.1).symm
    · refine hθ₂c.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [mem_nhdsWithin_of_mem_nhds
          (hu.continuousAt.preimage_mem_nhds
            (Ioi_mem_nhds (show (104 / 100 : ℝ) < ‖y.1‖ ^ 2 by linarith)))] with z hz
        have hz' : 104 / 100 < ‖z.1‖ ^ 2 := hz
        simp only [θ, if_neg (not_lt.2 hz'.le)]
      · simp only [θ, if_neg (show ¬‖y.1‖ ^ 2 < 104 / 100 by linarith)]
  · rcases lt_or_ge (‖y.1‖ ^ 2) (104 / 100) with h | h
    · have hy2 : ‖y.1‖ ^ 2 < 21 / 20 := by linarith
      obtain ⟨-, hd⟩ := hH.mirror.low_zero hy2
      rw [halfField, if_pos h]
      simp only [θ, if_pos h, code_apply]
      have hh : ∀ X : ℂ, height ((0 : ℂ), X) = X.im := fun X => rfl
      have hpr : ∀ X : ℂ, proj ((0 : ℂ), X) = ((0 : ℂ), X.re) := fun X => rfl
      have hshift : ∀ (α : ℝ) (n : ℤ), angleDir (α + 2 * Real.pi * n) = angleDir α := fun α n => by
        rw [angleDir, angleDir, show 2 * Real.pi * (n : ℝ) = n * (2 * Real.pi) by ring,
          Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
      rw [hd]
      simp only [hpr, hh]
      rcases hval y hy2 hy.1 with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩
      · rw [e', hshift, e, halfLaneField_apply Φ _ (Or.inl rfl),
          show (3 * (-1 : ℝ) ^ 2 - 1) = 2 by norm_num]
        exact cm _
      · rw [e', hshift, e, halfLaneField_apply Φ _ (Or.inr (Or.inl rfl)),
          show (3 * (0 : ℝ) ^ 2 - 1) = -1 by norm_num]
        exact c0 _
      · rw [e', hshift, e, halfLaneField_apply Φ _ (Or.inr (Or.inr rfl)),
          show (3 * (1 : ℝ) ^ 2 - 1) = 2 by norm_num]
        exact cp _
    · rw [halfField, if_neg (not_lt.2 h)]
      obtain ⟨hw', -, -⟩ := hH.flip_window ho h hy
      obtain ⟨κ, hκ, e⟩ := (hH.hasAngle_wideField hΦ p q r s).code_eq _ hw'
      refine ⟨κ, hκ, ?_⟩
      simp only [θ, if_neg (not_lt.2 h)]
      exact hH.code_flipField ho h hy.1 e
  · rcases norm_sq_eq_of_windowFun_eq_zero hw with e | e
    · have hs : c y = 0 := turnShare_eq_zero (Or.inl (by rw [e]; norm_num))
      obtain ⟨a, b, d⟩ := threePoint_values (laneAngle 2 (laneVec Φ (-1)) + 2 * Real.pi * (s + δ : ℤ))
        (laneAngle (-1) (laneVec Φ 0) + 2 * Real.pi * (r + 1 : ℤ))
        (laneAngle 2 (laneVec Φ 1) + 2 * Real.pi * (q - δ : ℤ))
      have hy2 : ‖y.1‖ ^ 2 < 21 / 20 := by rw [e]; norm_num
      simp only [θ, if_pos (show ‖y.1‖ ^ 2 < 104 / 100 by rw [e]; norm_num), tripleAngle,
        fall_eq_one (by norm_num : (0 : ℝ) < 1 / 4) (show ‖y.1‖ ^ 2 ≤ 3 / 2 - 1 / 4 by linarith),
        one_mul, sub_self, zero_mul, add_zero]
      rcases hval y hy2 hy.1 with ⟨e1, e'⟩ | ⟨e1, e'⟩ | ⟨e1, e'⟩ <;>
        simp only [e', hs, em0, e00, ep0, e1, a, b, d] <;> push_cast <;> ring
    · have hs : c y = 0 := turnShare_eq_zero (Or.inr (by rw [e]; norm_num))
      simp only [θ, if_neg (show ¬‖y.1‖ ^ 2 < 104 / 100 by rw [e]; norm_num), θ₂, hs, mul_zero,
        add_zero, flipPoint_of_share_zero hs, tripleAngle,
        fall_eq_zero (by norm_num : (0 : ℝ) < 1 / 4) (show 3 / 2 ≤ ‖y.1‖ ^ 2 by rw [e]; norm_num)]
      ring

end Lasagna.TwistModel

end
