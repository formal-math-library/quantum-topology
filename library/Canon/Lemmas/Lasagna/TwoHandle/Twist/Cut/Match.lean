/-
The sheets before and after the cut match the two models.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Push

/-!
# The models and the sheets

In the chart of the cut a base with the tube is the model of the tube and a base is the model of
the two discs; the fields correspond after the shift of the rims.

## Main results

* `Lasagna.TwistModel.matchesModel_tube`, `Lasagna.TwistModel.matchesModel_base`.
* `Lasagna.TwistModel.cutField_cutSlice`, `Lasagna.TwistModel.cutBaseField_cutSlice`: the fields.
-/

open scoped ContDiff Topology
open Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

variable {B : Slice → ℝ}

/-- In the chart the bump is large. -/
theorem three_quarters_lt_bump {y : Slice} (hy : ‖y.1‖ < 1) : 3 / 4 < bump (cutSlice y).1 := by
  show 3 / 4 < bump (neckPoint y.1)
  rw [bump_neckPoint (by nlinarith [norm_nonneg y.1])]
  nlinarith [norm_nonneg y.1]

/-- A profile takes the value `1` at `±3/8` only. -/
theorem sq_eq_of_profile_eq_one {R : ℝ → ℝ} (hR : IsNeckProfile R) {x : ℝ} (h : R (4 * x) = 1) :
    x ^ 2 = 9 / 64 := by
  have habs : |4 * x| = 3 / 2 := by
    rcases lt_trichotomy |4 * x| (3 / 2) with e | e | e
    · exact absurd h (hR.lt_one_of_lt e).ne
    · exact e
    · exact absurd h (hR.one_lt e).ne'
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 3 / 2)).1 habs with e | e <;>
    rw [show x = (4 * x) / 4 by ring, e] <;> norm_num

/-- Zeros of the model of the tube are fixed by the bend and stay left of `x = 3/8`. -/
theorem modelWindow_tube {y : Slice} (hy : y ∈ modelWindow tubeProfile 1) :
    (y.2 ^ 2 = 9 / 64 ∨ ‖y.1‖ ^ 2 ≤ 3 / 10) ∧ y.2 ≤ 3 / 8 := by
  have h := hy.1
  have hR := isNeckProfile_tubeProfile
  rw [modelFn, capFun] at h
  rcases le_or_gt (1 - 4 * ‖y.1‖ ^ 2) 0 with hc | hc
  · rw [rise_eq_zero (by norm_num) hc] at h
    have hx := sq_eq_of_profile_eq_one hR (x := y.2) (by linarith)
    exact ⟨Or.inl hx, by nlinarith⟩
  · refine ⟨Or.inr (by linarith), not_lt.1 fun hx => ?_⟩
    have h1 := hR.one_lt (X := 4 * y.2) (by rw [abs_of_pos (by linarith)]; linarith)
    have h2 := mul_nonneg hc.le (rise_mem_Icc (a := 0) (w := 3 / 5)
      (u := 1 - 4 * ‖y.1‖ ^ 2)).1
    linarith

/-- **A base with the tube is the model of the tube.** -/
theorem matchesModel_tube (B : Slice → ℝ) :
    MatchesModel (sheetOver B tubeProfile 1) tubeProfile 1 := by
  have key : ∀ y : Slice, ‖y.1‖ < 1 → sheetOver B tubeProfile 1 (cutSlice y) =
      (3 / 2 - 4 / 3 * y.2) * modelFn tubeProfile 1 y := fun y hy => by
    rw [(sheetOver_eventuallyEq_model (three_quarters_lt_bump hy)).self_of_nhds]
    show (1 - (4 / 3 * y.2 - 1 / 2)) * modelFn tubeProfile 1
      (neckCoord (neckPoint y.1), 3 / 4 * (4 / 3 * y.2 - 1 / 2 + 1 / 2)) = _
    rw [neckCoord_neckPoint (hy.trans (by norm_num)),
      show (3 / 4 : ℝ) * (4 / 3 * y.2 - 1 / 2 + 1 / 2) = y.2 by ring]
    ring
  refine ⟨fun y hy hx => ?_, fun y hy => (modelWindow_tube hy).1, fun y hy => ?_⟩
  · have hne : 3 / 2 - 4 / 3 * y.2 ≠ 0 := by
      have : y.2 ≤ 1 := by nlinarith
      linarith
    rw [key y hy, mul_eq_zero]
    exact ⟨fun h => h.resolve_left hne, Or.inr⟩
  · obtain ⟨hfix, hx⟩ := modelWindow_tube hy
    obtain ⟨hy1, -⟩ := window_bounds hy hfix
    have hc : (0 : ℝ) < 3 / 2 - 4 / 3 * y.2 := by linarith
    refine ⟨_, hc, fun v => ?_⟩
    have hM : HasFDerivAt (modelFn tubeProfile 1) (fderiv ℝ (modelFn tubeProfile 1) y) y :=
      ((contDiff_modelFn_tube.differentiable (by simp)) y).hasFDerivAt
    have hl := ((hasFDerivAt_snd (𝕜 := ℝ) (p := y)).const_mul (4 / 3 : ℝ)).const_sub (3 / 2)
    have hr := hl.mul hM
    have hS : HasFDerivAt (sheetOver B tubeProfile 1)
        (fderiv ℝ (sheetOver B tubeProfile 1) (cutSlice y)) (cutSlice y) := by
      refine DifferentiableAt.hasFDerivAt ?_
      refine DifferentiableAt.congr_of_eventuallyEq ?_
        (sheetOver_eventuallyEq_model (three_quarters_lt_bump hy1))
      have hn : DifferentiableAt ℝ (fun z : Slice => ((neckCoord z.1, 3 / 4 * (z.2 + 1 / 2)) :
          Slice)) (cutSlice y) :=
        DifferentiableAt.prodMk (f₁ := fun z : Slice => neckCoord z.1)
          (f₂ := fun z : Slice => 3 / 4 * (z.2 + 1 / 2))
          (((contDiffAt_neckCoord_neckPoint (hy1.trans (by norm_num))).differentiableAt
            (by simp)).comp (cutSlice y) (g := neckCoord) (f := Prod.fst) differentiableAt_fst)
          ((differentiableAt_snd.add_const (1 / 2 : ℝ)).const_mul (3 / 4 : ℝ))
      exact ((differentiableAt_const 1).sub differentiableAt_snd).mul
        (((contDiff_modelFn_tube.differentiable (by simp)) _).comp _ hn)
    have heq := (hS.comp y (hasFDerivAt_cutSlice (hy1.trans (by norm_num)))).unique
      (hr.congr_of_eventuallyEq (eventually_of_mem
        ((continuous_fst.norm).continuousAt.preimage_mem_nhds (Iio_mem_nhds hy1)) key))
    refine (DFunLike.congr_fun heq v).trans ?_
    simp [hy.1]

/-- **A base is the model of the two discs.** -/
theorem matchesModel_base (hB : IsCutBase B) : MatchesModel B capProfile 0 := by
  have hR := isNeckProfile_capProfile
  have hM : ∀ y : Slice, modelFn capProfile 0 y = 1 - capProfile (4 * y.2) := fun y => by
    rw [modelFn, zero_mul, sub_zero]
  have hzero : ∀ y : Slice, modelFn capProfile 0 y = 0 ↔ y.2 ^ 2 = 9 / 64 := fun y => by
    rw [hM]
    refine ⟨fun h => sq_eq_of_profile_eq_one hR (by linarith), fun h => ?_⟩
    rw [hR.eq_one (by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      nlinarith [sq_abs y.2, abs_nonneg y.2]), sub_self]
  have key : ∀ y : Slice, ‖y.1‖ < 1 → B (cutSlice y) =
      (4 / 3 * y.2 - 1 / 2) ^ 3 - (4 / 3 * y.2 - 1 / 2) := fun y hy =>
    hB.eq_cubic _ (by linarith [three_quarters_lt_bump hy])
  refine ⟨fun y hy hx => ?_, fun y hy => Or.inl ((hzero y).1 hy.1), fun y hy => ?_⟩
  · rw [key y hy, hzero]
    constructor
    · intro h
      have h' : (4 / 3 * y.2 - 1 / 2) * ((4 / 3 * y.2 + 1 / 2) * (4 / 3 * y.2 - 3 / 2)) = 0 := by
        linear_combination h
      rcases mul_eq_zero.1 h' with e | e
      · nlinarith
      · rcases mul_eq_zero.1 e with e | e
        · nlinarith
        · nlinarith
    · intro h
      have h' : (4 / 3 * y.2 - 1 / 2) * (4 / 3 * y.2 + 1 / 2) = 0 := by linear_combination 16/9 * h
      linear_combination (4 / 3 * y.2 - 3 / 2) * h'
  · have hx := (hzero y).1 hy.1
    obtain ⟨hy1, -⟩ := window_bounds hy (Or.inl hx)
    obtain ⟨c, hc, hcx⟩ : ∃ c : ℝ, 0 < c ∧
        (3 * (4 / 3 * y.2 - 1 / 2) ^ 2 - 1) * (4 / 3) =
          c * -((2 * |4 * y.2| - 1) * |4 * y.2| / (4 * y.2) * 4) := by
      rcases lt_trichotomy y.2 0 with h | h | h
      · refine ⟨1 / 3, by norm_num, ?_⟩
        rw [show y.2 = -(3 / 8) by nlinarith]
        norm_num
      · rw [h] at hx; norm_num at hx
      · refine ⟨1 / 6, by norm_num, ?_⟩
        rw [show y.2 = 3 / 8 by nlinarith]
        norm_num
    refine ⟨c, hc, fun v => ?_⟩
    have habs : 29 / 50 < |4 * y.2| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      nlinarith [sq_abs y.2, abs_nonneg y.2]
    rw [fderiv_of_eventuallyEq_snd (f := fun t => 1 - capProfile (4 * t)) (Eventually.of_forall hM)
      (((hR.hasDerivAt habs).comp y.2 ((hasDerivAt_id y.2).const_mul 4)).const_sub 1)]
    have hb := three_quarters_lt_bump hy1
    have e : B =ᶠ[𝓝 (cutSlice y)] fun z => z.2 ^ 3 - z.2 :=
      eventually_of_mem ((contDiff_bump.continuous.comp continuous_fst).continuousAt
        |>.preimage_mem_nhds (Ioi_mem_nhds hb)) fun z hz =>
          hB.eq_cubic z (lt_trans (by norm_num) hz)
    rw [fderiv_of_eventuallyEq_snd (f := fun t => t ^ 3 - t) e
      ((hasDerivAt_pow 3 _).sub (hasDerivAt_id _))]
    show (↑3 * (4 / 3 * y.2 - 1 / 2) ^ (3 - 1) - 1) * (4 / 3 * v.2) = _
    norm_num [abs_mul] at hcx ⊢
    linear_combination v.2 * hcx

variable {Φ : ℂ → ℂ} {ε : ℝ} {θ : Bool → ℝ} {p n : ℤ}

/-- **The field on the tube** is that of the model. -/
theorem cutField_cutSlice {y : Slice} (hy : y ∈ modelWindow tubeProfile 1) :
    cutField Φ ε θ p n (cutSlice y) =
      (fderiv ℝ neckPoint y.1 (fderiv ℝ cutBend (lift y)
          (modelField θ (cutVec Φ ε) y + rimShift (cutVec Φ ε) y)).1,
        ⟨4 / 3 * (fderiv ℝ cutBend (lift y)
            (modelField θ (cutVec Φ ε) y + rimShift (cutVec Φ ε) y)).2.re,
          ε * (fderiv ℝ cutBend (lift y)
            (modelField θ (cutVec Φ ε) y + rimShift (cutVec Φ ε) y)).2.im⟩) := by
  obtain ⟨hfix, hx⟩ := modelWindow_tube hy
  obtain ⟨hy1, -⟩ := window_bounds hy hfix
  rw [fderiv_cutBend_rimShift hfix _ fun hu => by
    rw [modelField, rise_eq_one (a := 1 / 4) (w := 1 / 20) (by norm_num)
      (show (1 / 4 : ℝ) + 1 / 20 ≤ ‖y.1‖ ^ 2 by linarith)]
    simp]
  have hμ : cutWeight (cutSlice y).1 * fall (9 / 10) (1 / 5) (cutSlice y).2 = 1 := by
    rw [cutWeight_eq_one (three_quarters_lt_bump hy1).le, fall_eq_one (u := (cutSlice y).2)
      (by norm_num) (show 4 / 3 * y.2 - 1 / 2 ≤ 9 / 10 - 1 / 5 by linarith), mul_one]
  have hq : ((neckCoord (cutSlice y).1, 3 / 4 * ((cutSlice y).2 + 1 / 2)) : Slice) = y :=
    Prod.ext (neckCoord_neckPoint (hy1.trans (by norm_num)))
      (show 3 / 4 * (4 / 3 * y.2 - 1 / 2 + 1 / 2) = y.2 by ring)
  rw [cutField, hμ, sub_self, zero_smul, zero_add, one_smul]
  simp only [pushModel]
  rw [hq, show neckCoord (cutSlice y).1 = y.1 from neckCoord_neckPoint (hy1.trans (by norm_num))]

/-- **The field of a base on the discs** is the given one on each side. -/
theorem cutBaseField_cutSlice (hε : ε = 1 ∨ ε = -1) {y : Slice}
    (hy : y ∈ modelWindow capProfile 0) :
    cutBaseField Φ p n (cutSlice y) =
      (fderiv ℝ neckPoint y.1 (fderiv ℝ cutBend (lift y)
          (((0 : ℂ), cutVec Φ ε (decide (0 < y.2))) + rimShift (cutVec Φ ε) y)).1,
        ⟨4 / 3 * (fderiv ℝ cutBend (lift y)
            (((0 : ℂ), cutVec Φ ε (decide (0 < y.2))) + rimShift (cutVec Φ ε) y)).2.re,
          ε * (fderiv ℝ cutBend (lift y)
            (((0 : ℂ), cutVec Φ ε (decide (0 < y.2))) + rimShift (cutVec Φ ε) y)).2.im⟩) := by
  have hx : y.2 = 3 / 8 ∨ y.2 = -(3 / 8) := by
    have h := sq_eq_of_profile_eq_one isNeckProfile_capProfile (x := y.2)
      (by have := hy.1; rw [modelFn, zero_mul, sub_zero] at this; linarith)
    exact sq_eq_sq_iff_eq_or_eq_neg.1 (h.trans (by norm_num))
  have hfix : y.2 ^ 2 = 9 / 64 ∨ ‖y.1‖ ^ 2 ≤ 3 / 10 :=
    Or.inl (by rcases hx with h | h <;> rw [h] <;> norm_num)
  obtain ⟨hy1, -⟩ := window_bounds hy hfix
  have hside : sideVec (cutVec Φ ε) y.2 = cutVec Φ ε (decide (0 < y.2)) := by
    rcases hx with h | h <;> rw [h] <;> norm_num [sideVec]
  rw [fderiv_cutBend_rimShift hfix _ fun _ => by rw [hside]]
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hb := three_quarters_lt_bump hy1
  simp only [map_zero, cutBaseField]
  refine Prod.ext rfl ?_
  rcases hx with e | e
  · rw [show (cutSlice y).2 = 0 by simp [cutSlice, e]; norm_num, e,
      rise_eq_one (by norm_num) (by norm_num), sub_self, zero_smul, zero_add, one_smul]
    apply Complex.ext <;> norm_num [cutVec]
    · ring
    · rw [← mul_assoc, hεε, one_mul]
  · rw [show (cutSlice y).2 = -1 by simp [cutSlice, e]; norm_num, e,
      rise_eq_zero (by norm_num) (by norm_num), sub_zero, one_smul, zero_smul, add_zero,
      strandVec, rise_eq_one (by norm_num) (by linarith)]
    apply Complex.ext <;> norm_num [cutVec, angleDir, hεε]

end Lasagna.TwistModel

end
