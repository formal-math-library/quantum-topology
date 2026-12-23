/-
The inverse of the map that glues at a cone point.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.Glued
import Canon.Lemmas.Lasagna.GlTwo.Reading.Basic

/-!
# The inverse of the gluing map

For a positive size and a ratio in `(0, 1]` the spreading is positive, so the gluing map is a
diffeomorphism of space-time.  Below height `1/4` it is a similarity, and above `3/4` the slope of
an image from the cone point is the horizontal coordinate.

## Main definitions and results

* `Lasagna.GlTwo.glueInv`: the inverse, with `glueInv_glueMap` and `glueMap_glueInv`.
* `Lasagna.GlTwo.slopeFrom_glueMap`: slopes above `3/4`.
* `Lasagna.GlTwo.dist_glueMap_le`: the images of bounded pieces are small.
-/

open Set Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo

theorem glueSpread_pos {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (t : ℝ) : 0 < glueSpread δ t := by
  rcases le_or_gt t (1 / 4) with ht | ht
  · rw [glueSpread_of_le ht]
    exact one_pos
  · have ha : 1 ≤ (1 + δ * t) / δ := by
      rw [le_div_iff₀ hδ]
      nlinarith
    rw [glueSpread]
    nlinarith [Real.smoothTransition.nonneg (2 * t - 1 / 2), mul_nonneg
      (Real.smoothTransition.nonneg (2 * t - 1 / 2)) (sub_nonneg.2 ha)]

theorem mul_glueSpread_le {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ 1) : δ * glueSpread δ t ≤ 1 + δ := by
  have e : δ * ((1 + δ * t) / δ - 1) = 1 + δ * t - δ := by
    rw [mul_sub, mul_div_cancel₀ _ hδ.ne', mul_one]
  rw [glueSpread, mul_add, mul_one, ← mul_assoc, mul_comm δ, mul_assoc, e]
  nlinarith [Real.smoothTransition.nonneg (2 * t - 1 / 2),
    Real.smoothTransition.le_one (2 * t - 1 / 2), mul_le_mul_of_nonneg_left ht hδ.le]

/-- The point of the inner surface under a point of the cap at `c` of size `b`. -/
def glueInv (c : R3 × ℝ) (b δ : ℝ) (z : R3 × ℝ) : R3 × ℝ :=
  ((b * δ * glueSpread δ (((z.2 - c.2) / b - 1) / δ))⁻¹ • (z.1 - c.1),
    ((z.2 - c.2) / b - 1) / δ)

variable {c : R3 × ℝ} {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)

include hb hδ in
theorem glueInv_glueMap (hδ1 : δ ≤ 1) (w : R3 × ℝ) :
    glueInv c b δ (glueMap c b δ w) = w := by
  have ht : ((glueMap c b δ w).2 - c.2) / b - 1 = δ * w.2 := by
    simp only [glueMap]
    field_simp
    ring
  have hne : b * δ * glueSpread δ w.2 ≠ 0 :=
    (mul_pos (mul_pos hb hδ) (glueSpread_pos hδ hδ1 w.2)).ne'
  rw [glueInv, ht, mul_div_cancel_left₀ _ hδ.ne']
  refine Prod.ext ?_ rfl
  show (b * δ * glueSpread δ w.2)⁻¹ • (c.1 + (b * δ * glueSpread δ w.2) • w.1 - c.1) = w.1
  rw [add_sub_cancel_left, inv_smul_smul₀ hne]

include hb hδ in
theorem glueMap_glueInv (hδ1 : δ ≤ 1) (z : R3 × ℝ) :
    glueMap c b δ (glueInv c b δ z) = z := by
  have hne : b * δ * glueSpread δ (((z.2 - c.2) / b - 1) / δ) ≠ 0 :=
    (mul_pos (mul_pos hb hδ) (glueSpread_pos hδ hδ1 _)).ne'
  refine Prod.ext ?_ ?_
  · simp only [glueMap, glueInv, smul_inv_smul₀ hne, add_sub_cancel]
  · simp only [glueMap, glueInv]
    field_simp
    ring

include hb hδ in
theorem lt_glueInv_snd {z : R3 × ℝ} {a : ℝ} :
    a < (glueInv c b δ z).2 ↔ b * (1 + δ * a) < z.2 - c.2 := by
  simp only [glueInv]
  rw [lt_div_iff₀ hδ, lt_sub_iff_add_lt, lt_div_iff₀ hb]
  constructor <;> intro h <;> linarith

/-- Below height `1/4` the gluing map is a similarity. -/
theorem glueMap_sub (c : R3 × ℝ) (b δ : ℝ) {w w' : R3 × ℝ} (hw : w.2 ≤ 1 / 4)
    (hw' : w'.2 ≤ 1 / 4) :
    glueMap c b δ w - glueMap c b δ w' = (b * δ) • (w - w') := by
  refine Prod.ext ?_ ?_
  · simp [glueMap, glueSpread_of_le hw, glueSpread_of_le hw', smul_sub]
  · simp [glueMap]
    ring

include hb hδ in
theorem dist_glueMap {w w' : R3 × ℝ} (hw : w.2 ≤ 1 / 4) (hw' : w'.2 ≤ 1 / 4) :
    dist (glueMap c b δ w) (glueMap c b δ w') = b * δ * dist w w' := by
  rw [dist_eq_norm, dist_eq_norm, glueMap_sub c b δ hw hw', norm_smul,
    Real.norm_of_nonneg (mul_pos hb hδ).le]

include hb hδ in
/-- Above height `3/4` the slope of an image from the cone point is the horizontal coordinate. -/
theorem slopeFrom_glueMap {w : R3 × ℝ} (hw : 3 / 4 ≤ w.2) :
    slopeFrom c (glueMap c b δ w) = w.1 := by
  have hpos : 0 < 1 + δ * w.2 := by nlinarith
  simp only [slopeFrom, glueMap, glueSpread_of_ge hw, add_sub_cancel_left, smul_smul]
  rw [show (b * (1 + δ * w.2))⁻¹ * (b * δ * ((1 + δ * w.2) / δ)) = 1 by field_simp, one_smul]

include hb hδ in
/-- Below height `1/4` slopes are kept. -/
theorem slopeFrom_glueMap_of_le {w w' : R3 × ℝ} (hw : w.2 ≤ 1 / 4) (hw' : w'.2 ≤ 1 / 4) :
    slopeFrom (glueMap c b δ w') (glueMap c b δ w) = slopeFrom w' w := by
  simp only [slopeFrom, ← Prod.fst_sub, ← Prod.snd_sub, glueMap_sub c b δ hw hw', Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, smul_smul]
  congr 1
  rw [mul_inv, mul_comm (b * δ)⁻¹, mul_assoc, inv_mul_cancel₀ (mul_pos hb hδ).ne', mul_one]

include hb hδ in
/-- A point below height `1` and above the cone point has its image close to that point. -/
theorem dist_glueMap_le (hδ1 : δ ≤ 1) {w : R3 × ℝ} (hw : w.2 ≤ 1) (hpos : 0 < 1 + δ * w.2) :
    dist (glueMap c b δ w) c ≤ 2 * b * max ‖w.1‖ 1 := by
  have hs := mul_glueSpread_le hδ hw
  have h0 := (mul_pos hδ (glueSpread_pos hδ hδ1 w.2)).le
  rw [dist_eq_norm, Prod.norm_def]
  refine max_le ?_ ?_
  · simp only [glueMap, Prod.fst_sub, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_assoc b]
    rw [abs_of_nonneg (mul_nonneg hb.le h0)]
    calc b * (δ * glueSpread δ w.2) * ‖w.1‖
        ≤ b * 2 * max ‖w.1‖ 1 := mul_le_mul
          (mul_le_mul_of_nonneg_left (by linarith) hb.le) (le_max_left _ _) (norm_nonneg _)
          (by positivity)
      _ = 2 * b * max ‖w.1‖ 1 := by ring
  · simp only [glueMap, Prod.snd_sub, add_sub_cancel_left, Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg hb.le hpos.le)]
    calc b * (1 + δ * w.2) ≤ b * 2 * 1 := by
          nlinarith [mul_le_mul_of_nonneg_left (show δ * w.2 ≤ 1 by nlinarith) hb.le]
      _ ≤ b * 2 * max ‖w.1‖ 1 := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      _ = 2 * b * max ‖w.1‖ 1 := by ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : E → R3 × ℝ} {b δ : E → ℝ}
  {f : E → R3 × ℝ}

theorem contDiff_glueSpread {t : E → ℝ} (hδs : ContDiff ℝ ∞ δ) (hδ0 : ∀ x, δ x ≠ 0)
    (ht : ContDiff ℝ ∞ t) : ContDiff ℝ ∞ fun x => glueSpread (δ x) (t x) :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul ht).sub contDiff_const)).mul
      (((contDiff_const.add (hδs.mul ht)).div hδs hδ0).sub contDiff_const))

theorem contDiff_glueMap (hc : ContDiff ℝ ∞ c) (hbs : ContDiff ℝ ∞ b) (hδs : ContDiff ℝ ∞ δ)
    (hδ0 : ∀ x, δ x ≠ 0) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun x => glueMap (c x) (b x) (δ x) (f x) :=
  ((contDiff_fst.comp hc).add (((hbs.mul hδs).mul
    (contDiff_glueSpread hδs hδ0 (contDiff_snd.comp hf))).smul (contDiff_fst.comp hf))).prodMk
    ((contDiff_snd.comp hc).add (hbs.mul (contDiff_const.add (hδs.mul (contDiff_snd.comp hf)))))

theorem contDiff_glueInv (hc : ContDiff ℝ ∞ c) (hbs : ContDiff ℝ ∞ b) (hδs : ContDiff ℝ ∞ δ)
    (hb : ∀ x, 0 < b x) (hδ : ∀ x, 0 < δ x ∧ δ x ≤ 1) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun x => glueInv (c x) (b x) (δ x) (f x) := by
  have ht : ContDiff ℝ ∞ fun x => (((f x).2 - (c x).2) / b x - 1) / δ x :=
    ((((contDiff_snd.comp hf).sub (contDiff_snd.comp hc)).div hbs fun x => (hb x).ne').sub
      contDiff_const).div hδs fun x => (hδ x).1.ne'
  exact ((((hbs.mul hδs).mul (contDiff_glueSpread hδs (fun x => (hδ x).1.ne') ht)).inv fun x =>
    (mul_pos (mul_pos (hb x) (hδ x).1) (glueSpread_pos (hδ x).1 (hδ x).2 _)).ne').smul
      ((contDiff_fst.comp hf).sub (contDiff_fst.comp hc))).prodMk ht

end Lasagna.GlTwo

end
