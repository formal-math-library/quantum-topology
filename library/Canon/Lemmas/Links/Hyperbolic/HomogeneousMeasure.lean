/-
Invariant measures of transitive actions.
-/
import Mathlib.MeasureTheory.Group.Measure

/-!
# Invariant measures of transitive actions

Let a group with a measure that is invariant on both sides act transitively on a space with an
invariant measure. The measure of the set of the group elements whose inverse carries a given point
to a set `B` is then proportional to the measure of `B`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory

variable {G X : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [MeasurableSpace X] [MulAction G X] [MeasurableSMul₂ G X] [MulAction.IsPretransitive G X]

/-- For a transitive action, the measures of the set of the group elements whose inverse carries a
point to `B` and of the set `B` are proportional. -/
theorem measure_mul_measure_setOf_inv_smul_mem (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] (ν : Measure X) [SFinite ν] [SMulInvariantMeasure G X ν] (o : X)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ν A * μ {g | g⁻¹ • o ∈ B} = ν B * μ {g | g • o ∈ A} := by
  have h1 : ∀ x, μ {g | g⁻¹ • x ∈ B} = μ {g | g⁻¹ • o ∈ B} := fun x => by
    obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq G o x
    rw [← measure_preimage_mul μ h⁻¹ {g | g⁻¹ • o ∈ B}]
    congr 1
    ext g
    simp [mul_smul]
  have h2 : ∀ x, μ {g | g • x ∈ A} = μ {g | g • o ∈ A} := fun x => by
    obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq G o x
    rw [← measure_preimage_mul_right μ h {g | g • o ∈ A}]
    congr 1
    ext g
    simp [mul_smul]
  have hS : MeasurableSet {p : G × X | p.2 ∈ A ∧ p.1⁻¹ • p.2 ∈ B} :=
    (measurable_snd hA).inter ((measurable_fst.inv.smul measurable_snd) hB)
  have hT : MeasurableSet {p : G × X | p.2 ∈ B ∧ p.1 • p.2 ∈ A} :=
    (measurable_snd hB).inter ((measurable_fst.smul measurable_snd) hA)
  have h3 : μ.prod ν {p : G × X | p.2 ∈ A ∧ p.1⁻¹ • p.2 ∈ B} =
      μ.prod ν {p : G × X | p.2 ∈ B ∧ p.1 • p.2 ∈ A} := by
    rw [Measure.prod_apply hS, Measure.prod_apply hT]
    refine lintegral_congr fun g => ?_
    rw [← measure_preimage_smul ν g]
    congr 1
    ext x
    simp [and_comm]
  have h4 : ∀ {C : Set X} (_ : MeasurableSet C) (E : X → Set G) {c : ℝ≥0∞},
      (∀ x, μ (E x) = c) → ∫⁻ x, μ {g | x ∈ C ∧ g ∈ E x} ∂ν = ν C * c := fun {C} hC E c h => by
    rw [mul_comm, ← lintegral_indicator_const hC]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ C
    · simp [hx, h]
    · simp [hx]
  rw [Measure.prod_apply_symm hS, Measure.prod_apply_symm hT] at h3
  exact (h4 hA _ h1).symm.trans (h3.trans (h4 hB _ h2))

end MeasureTheory
