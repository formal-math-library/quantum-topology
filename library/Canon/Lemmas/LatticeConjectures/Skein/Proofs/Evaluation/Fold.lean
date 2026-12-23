/-
The boxes in which the sheet of a state and the sheet of its probe are one plane.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.Core
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Boxes round a state and its probe

The probe of a state runs above it in the layer `z = 3 / 4`, facing downwards. Polar coordinates
round the axis `z = 3 / 8` turn the two layers into one plane. In the box at the middle of an
edge the two strands are the points `1 / 4` and `3 / 4` of a row, so that a ring round both is
the open Hopf link of that row. In the box at a vertex a vertical strand runs from the layer of
the state to the layer of the probe.

## Main definitions

* `LatticeConjectures.Skein.foldAngle`, `LatticeConjectures.Skein.foldRadius`: the angle at a place
  and the distance from the axis at a depth.
* `LatticeConjectures.Skein.foldPoint`: the polar coordinates.
* `LatticeConjectures.Skein.ringBox`, `LatticeConjectures.Skein.foldBox`: the two boxes.

## Main results

* `LatticeConjectures.Skein.isPositiveMap_ringBox`,
  `LatticeConjectures.Skein.isPositiveMap_foldBox`: both boxes are positive maps.
* `LatticeConjectures.Skein.ringBox_strands`: where the state and its probe are in the box of an
  edge.
* `LatticeConjectures.Skein.mapsTo_foldBox`: the cube lands in the chart of the vertex.
-/

open Set RibbonGraphB Real
open scoped ContDiff

noncomputable section

namespace LatticeConjectures.Skein

/-- The angle at a place of the unit interval; it is `-π / 2` at `1 / 4` and `π / 2` at `3 / 4`. -/
def foldAngle (h : ℝ) : ℝ :=
  2 * arctan (4 * h - 2)

/-- The distance from the axis at a depth; it is `3 / 8` in the middle plane. -/
def foldRadius (w : ℝ) : ℝ :=
  3 / 8 * exp (1 / 2 - w)

/-- The point of depth `w` and place `h` in polar coordinates round the axis `z = 3 / 8`. -/
def foldPoint (w h : ℝ) : ℝ × ℝ :=
  (foldRadius w * cos (foldAngle h), 3 / 8 + foldRadius w * sin (foldAngle h))

/-- The box at the middle of an edge, in the chart of the edge. -/
def ringBox (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (3 / 8 + p.2.2 / 4, -(foldPoint p.1 p.2.1).1, (foldPoint p.1 p.2.1).2)

/-- The box at a vertex, in the chart of the vertex. -/
def foldBox (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (3 * p.2.1 - 3 / 2, 1 / 2 + (foldPoint p.1 p.2.2).1, (foldPoint p.1 p.2.2).2)

/-- The distance from the axis is positive. -/
theorem foldRadius_pos (w : ℝ) : 0 < foldRadius w :=
  mul_pos (by norm_num) (exp_pos _)

/-- The angle lies strictly between `-π` and `π`. -/
theorem foldAngle_mem (h : ℝ) : foldAngle h ∈ Ioo (-π) π :=
  ⟨by have := neg_pi_div_two_lt_arctan (4 * h - 2); rw [foldAngle]; linarith,
    by have := arctan_lt_pi_div_two (4 * h - 2); rw [foldAngle]; linarith⟩

/-- The angle increases. -/
theorem foldAngle_strictMono : StrictMono foldAngle := fun a b h =>
  mul_lt_mul_of_pos_left (arctan_strictMono (by linarith)) (by norm_num)

/-- The angles at the two strands. -/
theorem foldAngle_quarter : foldAngle (1 / 4) = -(π / 2) ∧ foldAngle (3 / 4) = π / 2 := by
  constructor
  · rw [foldAngle, show (4 * (1 / 4 : ℝ) - 2) = -1 by norm_num, arctan_neg, arctan_one]; ring
  · rw [foldAngle, show (4 * (3 / 4 : ℝ) - 2) = 1 by norm_num, arctan_one]; ring

/-- The polar coordinates are injective. -/
theorem foldPoint_injective {w w' h h' : ℝ} (e : foldPoint w h = foldPoint w' h') :
    w = w' ∧ h = h' := by
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have hr : foldRadius w = foldRadius w' := by
    have e2' : foldRadius w * sin (foldAngle h) = foldRadius w' * sin (foldAngle h') :=
      add_left_cancel e2
    have hsq : foldRadius w ^ 2 = foldRadius w' ^ 2 := by
      linear_combination
        (foldRadius w * cos (foldAngle h) + foldRadius w' * cos (foldAngle h')) * e1 +
        (foldRadius w * sin (foldAngle h) + foldRadius w' * sin (foldAngle h')) * e2' -
        foldRadius w ^ 2 * cos_sq_add_sin_sq (foldAngle h) +
        foldRadius w' ^ 2 * cos_sq_add_sin_sq (foldAngle h')
    exact (pow_left_inj₀ (foldRadius_pos w).le (foldRadius_pos w').le two_ne_zero).1 hsq
  have hw : w = w' := by
    rw [foldRadius, foldRadius, mul_right_inj' (by norm_num), exp_eq_exp] at hr
    linarith
  subst hw
  have hc : cos (foldAngle h) = cos (foldAngle h') := mul_left_cancel₀ (foldRadius_pos w).ne' e1
  have hs : sin (foldAngle h) = sin (foldAngle h') :=
    mul_left_cancel₀ (foldRadius_pos w).ne' (add_left_cancel e2)
  have ha : (foldAngle h : Angle) = (foldAngle h' : Angle) := Angle.cos_sin_inj hc hs
  have := congrArg Angle.toReal ha
  rw [Angle.toReal_coe_eq_self_iff.2 (Ioo_subset_Ioc_self (foldAngle_mem h)),
    Angle.toReal_coe_eq_self_iff.2 (Ioo_subset_Ioc_self (foldAngle_mem h'))] at this
  exact ⟨rfl, foldAngle_strictMono.injective this⟩

/-- The angle is smooth. -/
theorem contDiff_foldAngle : ContDiff ℝ ∞ foldAngle :=
  contDiff_const.mul (contDiff_arctan.comp (by fun_prop))

/-- The speed of the angle. -/
theorem hasDerivAt_foldAngle (h : ℝ) :
    HasDerivAt foldAngle (8 / (1 + (4 * h - 2) ^ 2)) h :=
  ((((hasDerivAt_id h).const_mul 4).sub_const 2).arctan.const_mul 2).congr_deriv (by simp; ring)

/-- The derivative of the polar coordinates. -/
theorem hasFDerivAt_foldPoint (w h : ℝ) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt (fun p : ℝ × ℝ => foldPoint p.1 p.2) L (w, h) ∧
      ∀ v : ℝ × ℝ, L v =
        (foldRadius w * (-v.1 * cos (foldAngle h) -
            v.2 * (8 / (1 + (4 * h - 2) ^ 2)) * sin (foldAngle h)),
          foldRadius w * (-v.1 * sin (foldAngle h) +
            v.2 * (8 / (1 + (4 * h - 2) ^ 2)) * cos (foldAngle h))) := by
  have hr : HasDerivAt foldRadius (-foldRadius w) w :=
    ((((hasDerivAt_id w).const_sub (1 / 2)).exp).const_mul (3 / 8)).congr_deriv
      (by simp [foldRadius])
  have hR := hr.hasFDerivAt.comp (w, h) (hasFDerivAt_fst (𝕜 := ℝ) (p := (w, h)))
  have hA := (hasDerivAt_foldAngle h).hasFDerivAt.comp (w, h)
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (w, h)))
  refine ⟨_, (hR.mul hA.cos).prodMk ((hR.mul hA.sin).const_add (3 / 8)), fun v => ?_⟩
  ext <;> simp <;> ring

/-- The derivative of the box at the middle of an edge. -/
theorem fderiv_ringBox (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ ringBox p v =
      (v.2.2 / 4,
        foldRadius p.1 * (v.1 * cos (foldAngle p.2.1) +
          v.2.1 * (8 / (1 + (4 * p.2.1 - 2) ^ 2)) * sin (foldAngle p.2.1)),
        foldRadius p.1 * (-v.1 * sin (foldAngle p.2.1) +
          v.2.1 * (8 / (1 + (4 * p.2.1 - 2) ^ 2)) * cos (foldAngle p.2.1))) := by
  obtain ⟨L, hL, hv⟩ := hasFDerivAt_foldPoint p.1 p.2.1
  have hp : HasFDerivAt (fun x : ℝ × ℝ × ℝ => (x.1, x.2.1))
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp p hasFDerivAt_snd)
  have hF := hL.comp p hp
  have ht := (((hasFDerivAt_snd.comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).mul_const
    (4⁻¹ : ℝ)).const_add (3 / 8 : ℝ))
  have hd : HasFDerivAt ringBox _ p :=
    (ht.prodMk (hF.fst.neg.prodMk hF.snd)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by simp [ringBox, div_eq_mul_inv])
  rw [hd.fderiv]
  simp only [hv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    neg_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_apply, smul_eq_mul]
  ext <;> ring

/-- The derivative of the box at a vertex. -/
theorem fderiv_foldBox (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ foldBox p v =
      (3 * v.2.1,
        foldRadius p.1 * (-v.1 * cos (foldAngle p.2.2) -
          v.2.2 * (8 / (1 + (4 * p.2.2 - 2) ^ 2)) * sin (foldAngle p.2.2)),
        foldRadius p.1 * (-v.1 * sin (foldAngle p.2.2) +
          v.2.2 * (8 / (1 + (4 * p.2.2 - 2) ^ 2)) * cos (foldAngle p.2.2))) := by
  obtain ⟨L, hL, hv⟩ := hasFDerivAt_foldPoint p.1 p.2.2
  have hp : HasFDerivAt (fun x : ℝ × ℝ × ℝ => (x.1, x.2.2))
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.comp p hasFDerivAt_snd)
  have hF := hL.comp p hp
  have hx := (((hasFDerivAt_fst.comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).const_mul
    (3 : ℝ)).sub_const (3 / 2 : ℝ))
  have hd : HasFDerivAt foldBox _ p := hx.prodMk ((hF.fst.const_add (1 / 2)).prodMk hF.snd)
  rw [hd.fderiv]
  simp [hv]

/-- The box at the middle of an edge is a positive map of space. -/
theorem isPositiveMap_ringBox : IsPositiveMap ringBox univ where
  contDiffOn := by
    have : ContDiff ℝ ∞ ringBox := by
      have := contDiff_foldAngle
      unfold ringBox foldPoint foldRadius
      fun_prop
    exact this.contDiffOn
  injOn := fun p _ q _ e => by
    simp only [ringBox, Prod.mk.injEq] at e
    obtain ⟨h1, h2⟩ := foldPoint_injective (Prod.ext (neg_injective e.2.1) e.2.2)
    exact Prod.ext h1 (Prod.ext h2 (by linarith [e.1]))
  det_pos := fun p _ => by
    simp only [fderiv_ringBox, det3]
    have h3 : 0 < foldRadius p.1 := foldRadius_pos _
    have h4 : 0 < 8 / (1 + (4 * p.2.1 - 2) ^ 2) := by positivity
    have key := cos_sq_add_sin_sq (foldAngle p.2.1)
    norm_num
    nlinarith [mul_pos (mul_pos h3 h3) h4]

/-- The box at a vertex is a positive map of space. -/
theorem isPositiveMap_foldBox : IsPositiveMap foldBox univ where
  contDiffOn := by
    have : ContDiff ℝ ∞ foldBox := by
      have := contDiff_foldAngle
      unfold foldBox foldPoint foldRadius
      fun_prop
    exact this.contDiffOn
  injOn := fun p _ q _ e => by
    simp only [foldBox, Prod.mk.injEq] at e
    obtain ⟨h1, h2⟩ := foldPoint_injective (Prod.ext (add_left_cancel e.2.1) e.2.2)
    exact Prod.ext h1 (Prod.ext (by linarith [e.1]) h2)
  det_pos := fun p _ => by
    simp only [fderiv_foldBox, det3]
    have h3 : 0 < foldRadius p.1 := foldRadius_pos _
    have h4 : 0 < 8 / (1 + (4 * p.2.2 - 2) ^ 2) := by positivity
    have key := cos_sq_add_sin_sq (foldAngle p.2.2)
    norm_num
    nlinarith [mul_pos (mul_pos h3 h3) h4]

/-- The box of a vertex is a smooth injective map of space with positive Jacobian. -/
theorem foldBox_space :
    ContDiff ℝ ∞ foldBox ∧ Function.Injective foldBox ∧
      ∀ x, 0 < det3 (fderiv ℝ foldBox x (1, 0, 0)) (fderiv ℝ foldBox x (0, 1, 0))
        (fderiv ℝ foldBox x (0, 0, 1)) :=
  ⟨contDiffOn_univ.1 isPositiveMap_foldBox.contDiffOn,
    fun x y h => isPositiveMap_foldBox.injOn (mem_univ x) (mem_univ y) h,
    fun x => isPositiveMap_foldBox.det_pos x (mem_univ x)⟩

/-- In the box of an edge the strand is the point `1 / 4` of the middle plane, facing up, and its
probe is the point `3 / 4`, facing down. -/
theorem ringBox_strands (t : ℝ) :
    ringBox (1 / 2, 1 / 4, t) = (3 / 8 + t / 4, 0, 0) ∧
      ringBox (1 / 2, 3 / 4, t) = (3 / 8 + t / 4, 0, 3 / 4) ∧
      fderiv ℝ ringBox (1 / 2, 1 / 4, t) (1, 0, 0) = (0, 0, 3 / 8) ∧
      fderiv ℝ ringBox (1 / 2, 3 / 4, t) (1, 0, 0) = (0, 0, -(3 / 8)) := by
  simp only [fderiv_ringBox, ringBox, foldPoint, foldRadius, foldAngle_quarter.1,
    foldAngle_quarter.2]
  norm_num

/-- The size of the boxes. -/
theorem foldPoint_mem {w h : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    |(foldPoint w h).1| < 3 / 4 ∧ |(foldPoint w h).2 - 3 / 8| < 5 / 8 := by
  have he : exp (1 / 2 - w) < 5 / 3 :=
    lt_of_le_of_lt (exp_le_exp.2 (by linarith [hw.1]))
      ((pow_lt_pow_iff_left₀ (exp_pos (1 / 2)).le (by norm_num) two_ne_zero).1 (by
        rw [← exp_nat_mul]
        norm_num
        linarith [exp_one_lt_d9]))
  have hr : foldRadius w < 5 / 8 := by rw [foldRadius]; linarith
  constructor
  · rw [foldPoint, abs_mul, abs_of_pos (foldRadius_pos w)]
    nlinarith [abs_cos_le_one (foldAngle h), foldRadius_pos w]
  · simp only [foldPoint, add_sub_cancel_left]
    rw [abs_mul, abs_of_pos (foldRadius_pos w)]
    nlinarith [abs_sin_le_one (foldAngle h), foldRadius_pos w]

/-- The cube of the box of a vertex lands in the chart of the vertex. -/
theorem mapsTo_foldBox : MapsTo foldBox (Icc 0 1) vertexDom := by
  rintro p ⟨h0, h1⟩
  simp only [Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h0 h1
  obtain ⟨hu, hz⟩ := foldPoint_mem (h := p.2.2) ⟨h0.1, h1.1⟩
  rw [abs_lt] at hu hz
  simp only [foldBox, vertexDom, mem_prod, mem_Ioo]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h0.2.1, h1.2.1]

end LatticeConjectures.Skein
