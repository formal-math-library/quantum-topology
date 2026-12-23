/-
Lemmas only: the volume of slabs over boxes.
-/
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Slabs

A set of pairs whose first entry stays within `a` of a function of the second has volume at most
`2a` times the volume allowed to the second
(`FloerLinks.Sampling.measure_slab_le`); the same for one chosen coordinate of a vector
(`FloerLinks.Sampling.volume_coord_slab_le`).
-/

open MeasureTheory Set

namespace FloerLinks.Sampling

/-- A slab of half width `a` over a set has at most `2a` times its measure. -/
theorem measure_slab_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {S : Set X}
    (hS : MeasurableSet S) {c : X → ℝ} (hc : Measurable c) (a : ℝ) {T : Set (ℝ × X)}
    (hT : ∀ q ∈ T, q.2 ∈ S ∧ |q.1 - c q.2| ≤ a) :
    (volume.prod μ) T ≤ ENNReal.ofReal (2 * a) * μ S := by
  set T' : Set (ℝ × X) := {q | q.2 ∈ S ∧ |q.1 - c q.2| ≤ a} with hT'
  have hm : MeasurableSet T' :=
    (measurable_snd hS).inter (measurableSet_le
      (continuous_abs.measurable.comp (measurable_fst.sub (hc.comp measurable_snd)))
      measurable_const)
  refine (measure_mono (t := T') hT).trans ?_
  rw [Measure.prod_apply_symm hm]
  calc ∫⁻ x, volume ((fun t => (t, x)) ⁻¹' T') ∂μ
      ≤ ∫⁻ x, S.indicator (fun _ => ENNReal.ofReal (2 * a)) x ∂μ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ S
        · have e : (fun t => (t, x)) ⁻¹' T' = Icc (c x - a) (c x + a) := by
            ext t
            simp only [hT', mem_preimage, mem_ofPred_eq, hx, true_and, mem_Icc, abs_le]
            constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
          rw [indicator_of_mem hx, e, Real.volume_Icc,
            show c x + a - (c x - a) = 2 * a by ring]
        · have e : (fun t => (t, x)) ⁻¹' T' = ∅ := eq_empty_of_forall_notMem fun t ht => hx ht.1
          simp [e, hx]
    _ = ENNReal.ofReal (2 * a) * μ S := lintegral_indicator_const hS _

/-- A slab in the `j`th coordinate over a set of the others. -/
theorem volume_coord_slab_le {n : ℕ} (j : Fin (n + 1)) {S : Set (Fin n → ℝ)}
    (hS : MeasurableSet S) {c : (Fin n → ℝ) → ℝ} (hc : Measurable c) (a : ℝ)
    {T : Set (Fin (n + 1) → ℝ)}
    (hT : ∀ x ∈ T, (fun m => x (j.succAbove m)) ∈ S ∧
      |x j - c fun m => x (j.succAbove m)| ≤ a) :
    volume T ≤ ENNReal.ofReal (2 * a) * volume S := by
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j
  have h : volume T = volume (e '' T) := by
    rw [← he.measure_preimage_emb e.measurableEmbedding, e.injective.preimage_image]
  rw [h, Measure.volume_eq_prod]
  refine measure_slab_le hS hc a ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hT x hx

end FloerLinks.Sampling
