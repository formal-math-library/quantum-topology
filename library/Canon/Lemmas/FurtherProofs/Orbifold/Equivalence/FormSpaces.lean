/-
One-forms with values in equivalent bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Spaces

/-!
# One-forms under equivalences over orbifolds

Let two orbifolds with bundles of quaternion algebras be equivalent, by a homeomorphism and an
isomorphism of the bundles which is an isometry off a compact set.  Then the one-forms with values
in the bundles which are in a Lebesgue space correspond.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.exists_norm_formMap_le`: one-forms at a
  point.
* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.exists_eLpNorm_le`: norms in Lebesgue
  spaces.
-/

open scoped ENNReal NNReal Quaternion
open MeasureTheory
open FurtherProofs.InstantonKnot (formMap formMap_formMap)

namespace FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence

/-- Bounded fields of linear maps along a map act on functions in Lebesgue spaces. -/
private theorem eLpNorm_apply_le {X X' V W : Type*} [MeasurableSpace X] [MeasurableSpace X']
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {μ : Measure X} {ν : Measure X'} {j : X' → X} {C b : ℝ≥0} (hj : Measurable j)
    (hν : ν.map j ≤ (C : ℝ≥0∞) • μ) (hC : 1 ≤ C) {L : X' → V →L[ℝ] W}
    (hL : AEStronglyMeasurable L ν) (hb : ∀ x, ‖L x‖ ≤ b) {f : X → V}
    (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun x => L x (f (j x))) ν ∧ ∀ p : ℝ≥0∞, 1 ≤ p →
      eLpNorm (fun x => L x (f (j x))) p ν ≤ (b * C : ℝ≥0) * eLpNorm f p μ := by
  have hf' := hf.mono_ac (Measure.absolutelyContinuous_of_le_smul hν)
  refine ⟨isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
    (hL.prodMk (hf'.comp_measurable hj)), fun p hp => ?_⟩
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := b) (g := f ∘ j)
    (ae_of_all _ fun x => (L x).le_of_opNorm_le (hb x) _) p).trans ?_
  rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, mul_assoc,
    ← eLpNorm_map_measure hf' hj.aemeasurable]
  exact mul_le_mul_right (PropertyP.eLpNorm_le_mul_of_le_smul hν hC hp f) _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph X' X} {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set X'}
  (h : F'.IsEquivalence F j U K) [I.Boundaryless] [I'.Boundaryless] [T2Space X] [T2Space X']
include h

omit [I.Boundaryless] [T2Space X] in
/-- The way back. -/
private theorem formMap_inv_apply (x : X') (a : PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    formMap (h.matrix x)⁻¹ (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (formMap (h.matrix x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) a) = a := by
  rw [formMap_formMap, Matrix.nonsing_inv_mul _ (h.det_matrix_pos x).ne'.isUnit]
  simp

/-- The one-forms the other way are bounded. -/
private theorem exists_opNorm_inv_le :
    ∃ C : ℝ≥0, ∀ x, ‖formMap (h.matrix x)⁻¹ (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ])‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.symm.exists_opNorm_formMap_le (h.isBundleMap.symm h.isPositive)
  refine ⟨C, fun x => ?_⟩
  simpa only [h.symm_apply_apply, LinearIsometryEquiv.symm_symm] using hC (j x)

/-- **One-forms which correspond are of about the same size.** -/
theorem exists_norm_formMap_le : ∃ C : ℝ, ∀ x a,
    ‖formMap (h.matrix x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) a‖ ≤ C * ‖a‖ ∧
      ‖a‖ ≤ C * ‖formMap (h.matrix x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) a‖ := by
  obtain ⟨C, hC⟩ := h.exists_opNorm_formMap_le h.isBundleMap
  obtain ⟨C', hC'⟩ := h.exists_opNorm_inv_le
  refine ⟨max C C', fun x a => ⟨ContinuousLinearMap.le_of_opNorm_le _
    ((hC x).trans (le_max_left _ _)) a, ?_⟩⟩
  conv_lhs => rw [← h.formMap_inv_apply x a]
  exact ContinuousLinearMap.le_of_opNorm_le _ ((hC' x).trans (le_max_right _ _)) _

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace X'] [BorelSpace X']

/-- **The norms of one-forms which correspond** in Lebesgue spaces. -/
theorem exists_eLpNorm_le : ∃ C : ℝ≥0, ∀ f : X → PiLp 2 fun _ : Fin n => ℍ[ℝ],
    let g (x : X') := formMap (h.matrix x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (f (j x))
    (AEStronglyMeasurable f T.volume → AEStronglyMeasurable g T'.volume ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → eLpNorm g p T'.volume ≤ C * eLpNorm f p T.volume) ∧
    (AEStronglyMeasurable g T'.volume → AEStronglyMeasurable f T.volume ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → eLpNorm f p T.volume ≤ C * eLpNorm g p T'.volume) := by
  obtain ⟨b, hb⟩ := h.exists_opNorm_formMap_le h.isBundleMap
  obtain ⟨b', hb'⟩ := h.exists_opNorm_inv_le
  obtain ⟨C, hC, hν⟩ := h.exists_map_volume_le
  obtain ⟨C', hC', hν'⟩ := h.symm.exists_map_volume_le
  have h1 := h.isBundleMap.isFibreMap_forms.aestronglyMeasurable h.source_eq
    h.quasiMeasurePreserving
  have h2 := (h.isBundleMap.symm h.isPositive).isFibreMap_forms.aestronglyMeasurable h.target_eq
    h.symm.quasiMeasurePreserving
  refine ⟨max (b * C) (b' * C'), fun f => ⟨fun hf => ?_, fun hf => ?_⟩⟩
  · refine (eLpNorm_apply_le h.continuous.measurable hν hC h1 hb hf).imp_right fun h3 p hp =>
      (h3 p hp).trans (mul_le_mul_left (ENNReal.coe_le_coe.2 (le_max_left _ _)) _)
  · have h3 := eLpNorm_apply_le h.symm.continuous.measurable hν' hC' h2 (fun y => hb' _) hf
    have h4 (y : X) : formMap (h.matrix (j.symm y))⁻¹ (U (j.symm y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
        (formMap (h.matrix (j.symm y)) ((U (j.symm y)).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
          (f (j (j.symm y)))) = f y := by rw [h.formMap_inv_apply, h.apply_symm_apply]
    simp only [LinearIsometryEquiv.symm_symm, h4] at h3
    exact h3.imp_right fun h3 p hp =>
      (h3 p hp).trans (mul_le_mul_left (ENNReal.coe_le_coe.2 (le_max_right _ _)) _)

/-- One-forms which correspond are square integrable together. -/
theorem memLp_formMap_iff {f : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} : MemLp (fun x =>
    formMap (h.matrix x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (f (j x))) 2 T'.volume ↔
      MemLp f 2 T.volume := by
  obtain ⟨C, hC⟩ := h.exists_eLpNorm_le
  refine ⟨fun hf => ((hC f).2 hf.1).imp_right fun h1 => ?_,
    fun hf => ((hC f).1 hf.1).imp_right fun h1 => ?_⟩ <;>
  exact (h1 2 one_le_two).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2)

end FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence
