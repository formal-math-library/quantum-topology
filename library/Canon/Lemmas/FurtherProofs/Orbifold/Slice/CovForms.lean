/-
Covariant derivatives of test sections in the space of square integrable forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Test

/-!
# Covariant derivatives as square integrable forms

The covariant derivatives of smooth imaginary sections with compact support are the directions of
the gauge group.  Their closure does not depend on the metric.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.covForms F A`: the covariant derivatives of test
  sections for the connection `A`.
-/

open scoped Quaternion
open MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm toForm)

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  {T : MetricFrame I M n}

/-- The covariant derivatives of test sections, as square integrable forms. -/
def QuaternionBundle.covForms (F : QuaternionBundle T) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    Submodule ℝ (Lp (ImaginaryForm n) 2 T.volume) where
  carrier := {f | ∃ φ, F.IsTest φ ∧ ∀ᵐ x ∂T.volume, toForm (f x) = F.covForm A φ x}
  add_mem' := by
    rintro f g ⟨φ, hφ, hf⟩ ⟨ψ, hψ, hg⟩
    refine ⟨φ + ψ, hφ.add hψ, ?_⟩
    filter_upwards [hf, hg, Lp.coeFn_add f g] with x h1 h2 h3
    rw [h3, Pi.add_apply, map_add, h1, h2, covForm_add A hφ.isSmooth hψ.isSmooth, Pi.add_apply]
  zero_mem' := ⟨0, isTest_zero, by
    filter_upwards [Lp.coeFn_zero (ImaginaryForm n) 2 T.volume] with x h1
    rw [h1, Pi.zero_apply, map_zero, covForm_eq_zero_of_notMem_tsupport A (by simp [tsupport])]⟩
  smul_mem' c := by
    rintro f ⟨φ, hφ, hf⟩
    refine ⟨c • φ, hφ.smul c, ?_⟩
    filter_upwards [hf, Lp.coeFn_smul c f] with x h1 h2
    rw [h2, Pi.smul_apply, map_smul, h1, covForm_smul A hφ.isSmooth, Pi.smul_apply]

end FurtherProofs.Orbifold
