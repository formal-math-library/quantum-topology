/-
The formula of Stokes on the closed orthant.
-/
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The formula of Stokes on the closed orthant

For a compactly supported function, the integral over the orthant of its derivative along a
coordinate axis is minus the integral over the wall on which this coordinate vanishes.

## Main definitions

* `Jacobi.Invariance.insertAt`: a point of a wall in the whole space.

## Main results

* `Jacobi.Invariance.integral_orthant_fderiv`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace Jacobi.Invariance

variable {H : Type*} [DecidableEq H]

/-- The closed orthant. -/
def orthant (H : Type*) : Set (H → ℝ) := {x | ∀ i, 0 ≤ x i}

/-- The point with the coordinate `r` at `j` and the coordinates `y` elsewhere. -/
def insertAt (j : H) (r : ℝ) (y : {i // i ≠ j} → ℝ) : H → ℝ := fun i =>
  if h : i = j then r else y ⟨i, h⟩

@[simp] theorem insertAt_self (j : H) (r : ℝ) (y : {i // i ≠ j} → ℝ) : insertAt j r y j = r :=
  dif_pos rfl

@[simp] theorem insertAt_of_ne (j : H) (r : ℝ) (y : {i // i ≠ j} → ℝ) (i : {i // i ≠ j}) :
    insertAt j r y i = y i :=
  dif_neg i.2

theorem insertAt_eq_add (j : H) (r : ℝ) (y : {i // i ≠ j} → ℝ) :
    insertAt j r y = insertAt j 0 y + r • Pi.single j 1 := by
  funext i
  by_cases h : i = j <;> simp [insertAt, h]

theorem insertAt_mem_orthant (j : H) (r : ℝ) (y : {i // i ≠ j} → ℝ) :
    insertAt j r y ∈ orthant H ↔ 0 ≤ r ∧ y ∈ orthant {i // i ≠ j} := by
  refine ⟨fun h => ⟨by simpa using h j, fun i => by simpa using h i.1⟩, fun h i => ?_⟩
  by_cases hi : i = j
  · simpa [insertAt, hi] using h.1
  · simpa [insertAt, hi] using h.2 ⟨i, hi⟩

theorem continuous_insertAt (j : H) :
    Continuous fun q : ℝ × ({i // i ≠ j} → ℝ) => insertAt j q.1 q.2 :=
  continuous_pi fun i => by
    by_cases h : i = j
    · simpa [insertAt, h] using continuous_fst
    · simp only [insertAt, dif_neg h]
      fun_prop

/-- The splitting off of one coordinate. -/
def coordSplit (j : H) : (H → ℝ) ≃ᵐ ℝ × ({i // i ≠ j} → ℝ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) fun i => i = j).trans
    ((MeasurableEquiv.funUnique {i // i = j} ℝ).prodCongr (MeasurableEquiv.refl _))

theorem coordSplit_apply (j : H) (x : H → ℝ) : coordSplit j x = (x j, fun i => x i.1) := rfl

theorem coordSplit_symm_apply (j : H) (q : ℝ × ({i // i ≠ j} → ℝ)) :
    (coordSplit j).symm q = insertAt j q.1 q.2 := by
  apply (coordSplit j).injective
  rw [MeasurableEquiv.apply_symm_apply, coordSplit_apply]
  simp

variable [Fintype H]

theorem measurePreserving_coordSplit (j : H) : MeasurePreserving (coordSplit j) := by
  have h₁ := volume_preserving_piEquivPiSubtypeProd (fun _ : H => ℝ) fun i => i = j
  rw [Measure.volume_eq_prod] at h₁
  have hu := volume_preserving_funUnique {i // i = j} ℝ
  rw [Subsingleton.elim (Unique.fintype : Fintype {i // i = j}) (Subtype.fintype fun i => i = j)]
    at hu
  have h := (hu.prod (MeasurePreserving.id (volume : Measure ({i // i ≠ j} → ℝ)))).comp h₁
  rw [← Measure.volume_eq_prod] at h
  exact h

omit [DecidableEq H] in
theorem measurableSet_orthant : MeasurableSet (orthant H) := by
  simp only [orthant, ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le measurable_const (measurable_pi_apply i)

/-- An integral over the orthant, one coordinate first. -/
theorem integral_orthant_split (j : H) {g : (H → ℝ) → ℝ} (hg : IntegrableOn g (orthant H)) :
    ∫ x in orthant H, g x =
      ∫ y in orthant {i // i ≠ j}, ∫ r in Ioi (0 : ℝ), g (insertAt j r y) := by
  have hpre : (coordSplit j).symm ⁻¹' orthant H = Ici (0 : ℝ) ×ˢ orthant {i // i ≠ j} := by
    ext q
    simp [coordSplit_symm_apply, insertAt_mem_orthant]
  have hmp := (measurePreserving_coordSplit j).symm (coordSplit j)
  rw [← hmp.setIntegral_preimage_emb (coordSplit j).symm.measurableEmbedding, hpre]
  have hi : IntegrableOn (fun q => g ((coordSplit j).symm q))
      (Ici (0 : ℝ) ×ˢ orthant {i // i ≠ j}) := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage (coordSplit j).symm.measurableEmbedding).2 hg
  simp only [coordSplit_symm_apply] at hi ⊢
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm]
  · exact integral_congr_ae (ae_of_all _ fun y => integral_Ici_eq_integral_Ioi)
  · rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi

/-- **Stokes on the orthant.** -/
theorem integral_orthant_fderiv (j : H) {f : (H → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) :
    ∫ x in orthant H, fderiv ℝ f x (Pi.single j 1) =
      -∫ y in orthant {i // i ≠ j}, f (insertAt j 0 y) := by
  have hd : Continuous fun x => fderiv ℝ f x (Pi.single j 1) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi : IntegrableOn (fun x => fderiv ℝ f x (Pi.single j 1)) (orthant H) :=
    (hd.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ _)).integrableOn
  rw [integral_orthant_split j hi, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only []
  set g : ℝ → ℝ := fun r => f (insertAt j r y) with hg
  have hgd : ∀ r, HasDerivAt g (fderiv ℝ f (insertAt j r y) (Pi.single j 1)) r := fun r => by
    have hl : HasDerivAt (fun r : ℝ => insertAt j r y) (Pi.single j 1) r := by
      have h := (((hasDerivAt_id r).smul_const (Pi.single j (1 : ℝ))).const_add (insertAt j 0 y))
      rw [one_smul] at h
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun a => insertAt_eq_add j a y)
    exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r hl
  have hgs : ContDiff ℝ 1 g := by
    rw [show g = fun r => f (insertAt j 0 y + r • Pi.single j 1) from
      funext fun r => congrArg f (insertAt_eq_add j r y)]
    exact hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro ((hc.isCompact.image (continuous_apply j))) fun r hr => ?_
    show f (insertAt j r y) = 0
    exact image_eq_zero_of_notMem_tsupport fun h => hr ⟨insertAt j r y, h, insertAt_self j r y⟩
  have h := hgc.integral_Ioi_deriv_eq hgs 0
  rw [show deriv g = fun r => fderiv ℝ f (insertAt j r y) (Pi.single j 1) from
    funext fun r => (hgd r).deriv] at h
  exact h

end Jacobi.Invariance
