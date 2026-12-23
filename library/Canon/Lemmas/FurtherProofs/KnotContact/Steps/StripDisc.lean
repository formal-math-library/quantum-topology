/-
Discs with one finite puncture as maps of the strip.
-/
import Canon.Lemmas.KnotContact.LongAxisRegular
import Canon.Lemmas.FurtherProofs.KnotContact.Data

/-!
# Discs with one finite puncture

In the coordinate `w` with `z = x + exp w` a disc with one finite puncture `x` is a holomorphic map
of the strip `0 ≤ im w ≤ π` with its edges on the cone.

## Main results

* `KnotContact.isDisc_of_strip`: maps of the strip are discs.
* `KnotContact.IsDisc.strip`: discs are maps of the strip.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

variable {L : Set Phase} {J : Phase → Phase →L[ℝ] Phase}

/-- The equation of holomorphic curves in another coordinate. -/
theorem add_apply_mul_eq_zero {A : Phase →L[ℝ] Phase} (hA : ∀ v, A (A v) = -v) {D : ℂ →L[ℝ] Phase}
    (h : D 1 + A (D Complex.I) = 0) (c : ℂ) : D c + A (D (c * Complex.I)) = 0 := by
  have h1 : D c = c.re • D 1 + c.im • D Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have h2 : D (c * Complex.I) = c.re • D Complex.I - c.im • D 1 := by
    rw [← map_smul, ← map_smul, ← map_sub]
    congr 1
    apply Complex.ext <;> simp
  have h3 : A (D 1) = D Complex.I := by
    rw [eq_neg_of_add_eq_zero_left h, map_neg, hA, neg_neg]
  rw [h1, h2, map_sub, map_smul, map_smul, h3, eq_neg_of_add_eq_zero_left h, smul_neg]
  abel

theorem halfLog_mem_endStrip {z : ℂ} (hz : z ∈ upperHalf) : halfLog z ∈ endStrip := by
  have h1 : |Complex.arg (-Complex.I * z)| ≤ Real.pi / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.2 (by simpa [upperHalf] using hz)
  rw [neg_mul, abs_le] at h1
  constructor <;> simp [halfLog, Complex.log_im] <;> linarith

/-- A limit at an end depends on the map of the strip only. -/
theorem isAsymptoticToCylinder_congr {u V U : ℂ → Phase} {x σ : ℝ}
    (h : ∀ w ∈ endStrip, u (x + Complex.exp w) = V w) :
    IsAsymptoticToCylinder u x σ U ↔ ∃ a : ℝ, 0 < a ∧ IsExpDecaying σ fun w =>
      ((V w).1 - (U w).1, ‖(U w).2‖⁻¹ • ((V w).2 - a • (U w).2)) := by
  refine exists_congr fun a => and_congr_right fun _ => forall_congr' fun n => ?_
  refine exists_congr fun δ => and_congr_right fun _ => exists₂_congr fun C R =>
    forall₂_congr fun w hw => ?_
  rw [iteratedFDerivWithin_congr (f := fun w => ((V w).1 - (U w).1, ‖(U w).2‖⁻¹ •
    ((V w).2 - a • (U w).2))) (fun w hw => by simp only [h w hw]) hw]

/-- **Maps of the strip are discs.** -/
theorem isDisc_of_strip (hJ : ∀ x : Phase, x.2 ≠ 0 → ∀ v, J x (J x v) = -v) {V : ℂ → Phase}
    (hV : ContDiffOn ℝ ∞ V endStrip) (h0 : ∀ w ∈ endStrip, (V w).2 ≠ 0)
    (hol : ∀ w ∈ endStrip, fderivWithin ℝ V endStrip w 1 +
      J (V w) (fderivWithin ℝ V endStrip w Complex.I) = 0)
    (hlow : ∀ x : ℝ, V x ∈ L) (hup : ∀ x : ℝ, V (x + Real.pi * Complex.I) ∈ L) {U U' : ℂ → Phase}
    (htop : ∃ a : ℝ, 0 < a ∧ IsExpDecaying 1 fun w =>
      ((V w).1 - (U w).1, ‖(U w).2‖⁻¹ • ((V w).2 - a • (U w).2)))
    (hbot : ∃ a : ℝ, 0 < a ∧ IsExpDecaying (-1) fun w =>
      ((V w).1 - (U' w).1, ‖(U' w).2‖⁻¹ • ((V w).2 - a • (U' w).2))) :
    IsDisc L J (fun _ : Fin 1 => 0) (fun z => V (halfLog z)) U fun _ => U' where
  strictMono := Subsingleton.strictMono _
  contDiffOn := hV.comp (fun z hz => (LongAxisCapping.contDiffAt_halfLog hz.1
    (by simpa using hz.2 0)).contDiffWithinAt) fun z hz => halfLog_mem_endStrip hz.1
  fibre_ne_zero z hz := h0 _ (halfLog_mem_endStrip hz.1)
  holomorphic z hz := by
    have hw := halfLog_mem_endStrip hz.1
    have h1 : HasFDerivWithinAt (fun z => V (halfLog z)) _ upperHalf z :=
      ((hV _ hw).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp z
        ((hasDerivAt_halfLog hz.1 (by simpa using hz.2 0)).hasFDerivAt.restrictScalars
          ℝ).hasFDerivWithinAt fun z => halfLog_mem_endStrip
    have h2 := add_apply_mul_eq_zero (hJ _ (h0 _ hw)) (hol _ hw) z⁻¹
    rw [mul_comm] at h2
    rw [h1.fderivWithin (uniqueDiffOn_upperHalf z hz.1)]
    simpa using h2
  boundary s hs := by
    rcases lt_or_gt_of_ne (hs 0) with h | h
    · have h1 : (s : ℂ) = Complex.exp (Real.log (-s) + Real.pi * Complex.I) := by
        rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log (by linarith)]
        simp
      rw [h1, halfLog_exp (by simp [Real.pi_pos.le]) (by simp)]
      exact hup _
    · have h1 : (s : ℂ) = Complex.exp (Real.log s) := by
        rw [← Complex.ofReal_exp, Real.exp_log h]
      rw [h1, halfLog_exp (by simp) (by simp [Real.pi_pos.le])]
      exact hlow _
  asymptotic_top := (isAsymptoticToCylinder_congr fun w hw => by
    rw [Complex.ofReal_zero, zero_add, halfLog_exp hw.1 hw.2]).2 htop
  asymptotic _ := (isAsymptoticToCylinder_congr fun w hw => by
    rw [Complex.ofReal_zero, zero_add, halfLog_exp hw.1 hw.2]).2 hbot

/-- **Discs with one finite puncture are maps of the strip.** -/
theorem IsDisc.strip (hJ : ∀ x : Phase, x.2 ≠ 0 → ∀ v, J x (J x v) = -v) {x : ℝ} {u : ℂ → Phase}
    {U : ℂ → Phase} {U' : Fin 1 → ℂ → Phase} (hu : IsDisc L J (fun _ : Fin 1 => x) u U U') :
    ContDiffOn ℝ ∞ (fun w => u (x + Complex.exp w)) endStrip ∧
      (∀ w ∈ endStrip, fderivWithin ℝ (fun w => u (x + Complex.exp w)) endStrip w 1 +
        J (u (x + Complex.exp w)) (fderivWithin ℝ (fun w => u (x + Complex.exp w)) endStrip w
          Complex.I) = 0) ∧
      (∀ y : ℝ, u (x + Complex.exp y) ∈ L) ∧
      ∀ y : ℝ, u (x + Complex.exp (y + Real.pi * Complex.I)) ∈ L := by
  have hm {w : ℂ} (hw : w ∈ endStrip) : (x + Complex.exp w : ℂ) ∈
      puncturedHalf fun _ : Fin 1 => x :=
    ⟨by simpa [upperHalf] using mapsTo_exp_upperHalf hw, fun _ h => by simp at h⟩
  have he : ContDiff ℝ ∞ fun w : ℂ => (x : ℂ) + Complex.exp w :=
    contDiff_const.add Complex.contDiff_exp
  refine ⟨hu.contDiffOn.comp he.contDiffOn fun w => hm, fun w hw => ?_, fun y => ?_, fun y => ?_⟩
  · have h1 : HasFDerivWithinAt u (fderivWithin ℝ u upperHalf (x + Complex.exp w)) upperHalf
        (x + Complex.exp w) := by
      refine DifferentiableWithinAt.hasFDerivWithinAt (((hu.contDiffOn _
        (hm hw)).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin ?_)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (isOpen_ne.mem_nhds ((hm hw).2 0))] with z hz hz' using ⟨hz, fun _ => hz'⟩
    have h2 : HasFDerivWithinAt (fun w => u (x + Complex.exp w)) _ endStrip w :=
      h1.comp w (((Complex.hasDerivAt_exp w).const_add (x : ℂ)).hasFDerivAt.restrictScalars
        ℝ).hasFDerivWithinAt fun w hw => (hm hw).1
    have h3 := add_apply_mul_eq_zero (hJ _ (hu.fibre_ne_zero _ (hm hw))) (hu.holomorphic _ (hm hw))
      (Complex.exp w)
    rw [mul_comm] at h3
    rw [h2.fderivWithin (uniqueDiffOn_endStrip w hw)]
    simpa using h3
  · have h1 := hu.boundary (x + Real.exp y) fun _ h => by simp at h
    simpa using h1
  · have h1 := hu.boundary (x - Real.exp y) fun _ h => by simp at h
    simpa [Complex.exp_add, sub_eq_add_neg] using h1

end KnotContact

end
