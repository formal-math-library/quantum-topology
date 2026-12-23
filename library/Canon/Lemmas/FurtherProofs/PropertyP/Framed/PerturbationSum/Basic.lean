/-
Sums and multiples of majorants.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Perturbation

/-!
# Sums and multiples of majorants

* `FurtherProofs.PropertyP.formSize_add_le`: the size of a sum of forms.
* `FurtherProofs.PropertyP.formSize_smul`: the size of a multiple of a form.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Majorant

variable {M : Type*} [MeasurableSpace M] {μ : Measure M}

/-- Sums of majorants. -/
instance : Add (Majorant μ) where
  add m n :=
    { toFun := fun f => m.toFun f + n.toFun f
      bound := m.bound + n.bound
      mono := fun h => add_le_add (m.mono h) (n.mono h)
      add_le := fun hf hh => (add_le_add (m.add_le hf hh) (n.add_le hf hh)).trans_eq
        (add_add_add_comm _ _ _ _)
      smul := fun c f hf => by
        rw [m.smul c hf, n.smul c hf]
        exact funext fun x => (mul_add _ _ _).symm
      measurable := fun hf => (m.measurable hf).add (n.measurable hf)
      eLpNorm_le := fun {f p} hf hp => by
        refine (eLpNorm_add_le (m.measurable hf).aestronglyMeasurable
          (n.measurable hf).aestronglyMeasurable hp).trans ?_
        rw [ENNReal.coe_add, add_mul]
        exact add_le_add (m.eLpNorm_le hf hp) (n.eLpNorm_le hf hp) }

/-- The values of a sum of majorants. -/
theorem Majorant.add_toFun (m n : Majorant μ) (f : M → ℝ≥0∞) (x : M) :
    (m + n).toFun f x = m.toFun f x + n.toFun f x := rfl

/-- Multiples of majorants. -/
instance : SMul ℝ≥0 (Majorant μ) where
  smul c m :=
    { toFun := fun f x => c * m.toFun f x
      bound := c * m.bound
      mono := fun h x => mul_le_mul_right (m.mono h x) _
      add_le := fun hf hh x => (mul_le_mul_right (m.add_le hf hh x) _).trans_eq (mul_add _ _ _)
      smul := fun a f hf => by
        rw [m.smul a hf]
        exact funext fun x => mul_left_comm _ _ _
      measurable := fun hf => (m.measurable hf).const_mul _
      eLpNorm_le := fun {f p} hf hp => by
        refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := c) (g := m.toFun f)
          (ae_of_all _ fun x => le_rfl) p).trans ?_
        rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, mul_assoc]
        exact mul_le_mul_right (m.eLpNorm_le hf hp) _ }

/-- The values of a multiple of a majorant. -/
theorem Majorant.smul_toFun (c : ℝ≥0) (m : Majorant μ) (f : M → ℝ≥0∞) (x : M) :
    (c • m).toFun f x = c * m.toFun f x := rfl

end Majorant

section FormSize

variable {M ι : Type*} [Fintype ι]

/-- The size of a sum of forms. -/
theorem formSize_add_le (a b : ι → M → ℍ[ℝ]) (x : M) :
    formSize (a + b) x ≤ formSize a x + formSize b x := by
  rw [formSize, formSize, formSize, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => enorm_add_le _ _

/-- The size of a multiple of a form. -/
theorem formSize_smul (c : ℝ) (a : ι → M → ℍ[ℝ]) (x : M) :
    formSize (c • a) x = ‖c‖ₑ * formSize a x := by
  simp only [formSize, Finset.mul_sum, Pi.smul_apply, enorm_smul]

end FormSize

end FurtherProofs.PropertyP
