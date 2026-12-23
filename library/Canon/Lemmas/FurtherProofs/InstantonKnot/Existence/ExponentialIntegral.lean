/-
An exponential function is integrable.
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# An exponential function is integrable

* `FurtherProofs.InstantonKnot.integrable_exp_neg_mul_abs`: the function `exp (-δ |t|)`.
-/

open Set MeasureTheory

namespace FurtherProofs.InstantonKnot

/-- The function `exp (-δ |t|)` is integrable. -/
theorem integrable_exp_neg_mul_abs {δ : ℝ} (hδ : 0 < δ) :
    Integrable fun t : ℝ => Real.exp (-δ * |t|) := by
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-δ * |t|)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_iff_pos.2 hδ) 0).congr_fun
      (fun t ht => by simp only [abs_of_pos (mem_Ioi.1 ht)]) measurableSet_Ioi
  have h2 : IntegrableOn (fun t : ℝ => Real.exp (-δ * |t|)) (Iic 0) :=
    (integrableOn_exp_mul_Iic hδ 0).congr_fun
      (fun t ht => by simp only [abs_of_nonpos (mem_Iic.1 ht), neg_mul_neg]) measurableSet_Iic
  simpa using h2.union h1

end FurtherProofs.InstantonKnot
