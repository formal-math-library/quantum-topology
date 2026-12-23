/-
Linear maps of space that fix the direction of the middle line of a box.
-/
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Exact.SmallMoves
import Mathlib.Analysis.Complex.Basic

/-!
# Maps of cross-sections

A linear map of space that fixes the direction of the middle line is given by the images of the
two directions across it, each a complex number for its part in the cross-section, the height being
the real part, and a shift along the line.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.Exact.sectionMap`: the map.
* `FieldTheoryResults.SurgeryHQFT.Exact.sectionMinor`: its determinant on the cross-sections.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT.Exact

/-- The linear map that fixes the middle direction, sends the framing direction to the height
`w.re`, the place `w.im` and the shift `c`, and the direction across to those of `w'` and `b`. -/
def sectionMap (w w' : ℂ) (b c : ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight (w'.im, b, w'.re) +
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight
      (0, 1, 0) +
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight
      (w.im, c, w.re)

/-- The determinant on the cross-sections. -/
def sectionMinor (w w' : ℂ) : ℝ :=
  w.re * w'.im - w.im * w'.re

/-- The value of the map. -/
theorem sectionMap_apply (w w' : ℂ) (b c : ℝ) (v : ℝ × ℝ × ℝ) :
    sectionMap w w' b c v = (v.1 * w'.im + v.2.2 * w.im, v.1 * b + v.2.1 + v.2.2 * c,
      v.1 * w'.re + v.2.2 * w.re) := by
  simp [sectionMap]

/-- The identity as a map of cross-sections. -/
theorem sectionMap_one : sectionMap 1 Complex.I 0 0 = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) :=
  ContinuousLinearMap.ext fun v => by simp [sectionMap_apply]

/-- A linear map that fixes the middle direction is a map of cross-sections. -/
theorem eq_sectionMap {L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ} (h : L (0, 1, 0) = (0, 1, 0)) :
    L = sectionMap ⟨(L (0, 0, 1)).2.2, (L (0, 0, 1)).1⟩ ⟨(L (1, 0, 0)).2.2, (L (1, 0, 0)).1⟩
      (L (1, 0, 0)).2.1 (L (0, 0, 1)).2.1 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have e : v = v.1 • ((1, 0, 0) : ℝ × ℝ × ℝ) + v.2.1 • ((0, 1, 0) : ℝ × ℝ × ℝ) +
      v.2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    ext <;> simp
  conv_lhs => rw [e, map_add, map_add, map_smul, map_smul, map_smul, h]
  rw [sectionMap_apply]
  ext <;> simp

/-- The inverse of a map of cross-sections. -/
def sectionInv (w w' : ℂ) (b c : ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  sectionMap ⟨w'.im / sectionMinor w w', -w.im / sectionMinor w w'⟩
    ⟨-w'.re / sectionMinor w w', w.re / sectionMinor w w'⟩
    (-(b * w.re - c * w'.re) / sectionMinor w w') (-(c * w'.im - b * w.im) / sectionMinor w w')

/-- The inverse undoes the map. -/
theorem sectionMap_sectionInv {w w' : ℂ} (h : sectionMinor w w' ≠ 0) (b c : ℝ)
    (v : ℝ × ℝ × ℝ) : sectionMap w w' b c (sectionInv w w' b c v) = v ∧
      sectionInv w w' b c (sectionMap w w' b c v) = v := by
  obtain ⟨D, hD⟩ : ∃ D, D = sectionMinor w w' := ⟨_, rfl⟩
  rw [← hD] at h
  constructor <;>
  · simp only [sectionInv, sectionMap_apply, ← hD]
    ext <;> · field_simp; rw [hD, sectionMinor]; ring

/-- The map depends smoothly on its entries. -/
theorem contDiff_sectionMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {w w' : E → ℂ} {b c : E → ℝ} (hw : ContDiff ℝ n w) (hw' : ContDiff ℝ n w')
    (hb : ContDiff ℝ n b) (hc : ContDiff ℝ n c) :
    ContDiff ℝ n fun x => sectionMap (w x) (w' x) (b x) (c x) := by
  have hre : ∀ {f : E → ℂ}, ContDiff ℝ n f → ContDiff ℝ n fun x => (f x).re :=
    fun hf => Complex.reCLM.contDiff.comp hf
  have him : ∀ {f : E → ℂ}, ContDiff ℝ n f → ContDiff ℝ n fun x => (f x).im :=
    fun hf => Complex.imCLM.contDiff.comp hf
  refine ContDiff.add (ContDiff.add ?_ contDiff_const) ?_
  · exact ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))).contDiff).comp ((him hw').prodMk (hb.prodMk (hre hw')))
  · exact ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).contDiff).comp
      ((him hw).prodMk (hc.prodMk (hre hw)))

/-- The inverse depends smoothly on the entries. -/
theorem contDiff_sectionInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {w w' : E → ℂ} {b c : E → ℝ} (hw : ContDiff ℝ n w) (hw' : ContDiff ℝ n w')
    (hb : ContDiff ℝ n b) (hc : ContDiff ℝ n c) (h : ∀ x, sectionMinor (w x) (w' x) ≠ 0) :
    ContDiff ℝ n fun x => sectionInv (w x) (w' x) (b x) (c x) := by
  have hr := Complex.reCLM.contDiff.comp hw
  have hi := Complex.imCLM.contDiff.comp hw
  have hr' := Complex.reCLM.contDiff.comp hw'
  have hi' := Complex.imCLM.contDiff.comp hw'
  have hm : ContDiff ℝ n fun x => sectionMinor (w x) (w' x) := (hr.mul hi').sub (hi.mul hr')
  have hmk : ∀ {f g : E → ℝ}, ContDiff ℝ n f → ContDiff ℝ n g →
      ContDiff ℝ n fun x => (⟨f x, g x⟩ : ℂ) := fun hf hg =>
    Complex.equivRealProdCLM.symm.contDiff.comp (hf.prodMk hg)
  exact contDiff_sectionMap (hmk (hi'.div hm h) (hi.neg.div hm h))
    (hmk (hr'.neg.div hm h) (hr.div hm h))
    (((hb.mul hr).sub (hc.mul hr')).neg.div hm h) (((hc.mul hi').sub (hb.mul hi)).neg.div hm h)

end FieldTheoryResults.SurgeryHQFT.Exact

end
