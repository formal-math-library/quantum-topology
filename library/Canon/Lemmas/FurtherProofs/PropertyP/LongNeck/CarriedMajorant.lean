/-
Averaging operators carried along identifications of framed manifolds.
-/
import Canon.Lemmas.Manifold.FrameIdentification
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Perturbation

/-!
# Majorants and identifications

An averaging operator on one framed manifold acts on the functions on another, if parts of both are
identified: functions are carried to the first manifold and their averages back.

## Main definitions

* `FurtherProofs.PropertyP.Majorant.carry`: the averaging operator.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L] [MeasurableSpace L]
  [BorelSpace L]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x} {e' : ι → (x : L) → TangentSpace I x}
  {j : OpenPartialHomeomorph L M} {U : Set L} {S : Set M} {f : M → ℝ≥0∞}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [IsManifold I ∞ L] [Fintype ι] in
/-- Functions carried along an identification are measurable. -/
theorem measurable_indicator_comp (hj : IsFrameIdentification e' e j) (hU : MeasurableSet U)
    (hUj : U ⊆ j.source) (hf : Measurable f) : Measurable (U.indicator (f ∘ j)) := by
  refine measurable_of_restrict_of_restrict_compl hU ?_ ?_
  · have h1 : U.domRestrict (U.indicator (f ∘ j)) = f ∘ U.domRestrict j :=
      funext fun x => indicator_of_mem x.2 _
    rw [h1]
    exact hf.comp (hj.contMDiffOn.continuousOn.mono hUj).domRestrict.measurable
  · have h1 : Uᶜ.domRestrict (U.indicator (f ∘ j)) = 0 :=
      funext fun x => indicator_of_notMem x.2 _
    rw [h1]
    exact measurable_zero

variable [BoundarylessManifold I L] [SigmaCompactSpace L]

/-- The norm of a function carried along an identification. -/
theorem eLpNorm_indicator_comp_le (hj : IsFrameIdentification e' e j) (hUj : U ⊆ j.source)
    (hf : Measurable f) (p : ℝ≥0∞) :
    eLpNorm (U.indicator (f ∘ j)) p (frameVolume e') ≤ eLpNorm f p (frameVolume e) := by
  have h1 : eLpNorm (U.indicator (f ∘ j)) p (frameVolume e') ≤
      eLpNorm (j.source.indicator (f ∘ j)) p (frameVolume e') :=
    eLpNorm_mono_enorm fun x => indicator_le_indicator_of_subset hUj (fun _ => zero_le) x
  refine h1.trans ?_
  rw [eLpNorm_indicator_eq_eLpNorm_restrict j.open_source.measurableSet,
    ← eLpNorm_map_measure hf.aestronglyMeasurable (hj.aemeasurable _), hj.map_restrict]
  exact eLpNorm_mono_measure f Measure.restrict_le_self

variable [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- **Majorants are carried along identifications.** -/
def Majorant.carry (J : Majorant (frameVolume e')) (hj : IsFrameIdentification e' e j)
    (hU : MeasurableSet U) (hUj : U ⊆ j.source) (hS : MeasurableSet S) (hSj : S ⊆ j.target) :
    Majorant (frameVolume e) where
  toFun f := S.indicator (J.toFun (U.indicator (f ∘ j)) ∘ j.symm)
  bound := J.bound
  mono {f h} hfh y := by
    have h1 : U.indicator (f ∘ j) ≤ U.indicator (h ∘ j) := fun x =>
      indicator_le_indicator (hfh (j x))
    exact indicator_le_indicator (J.mono h1 (j.symm y))
  add_le {f h} hf hh := by
    rw [← indicator_add']
    refine fun _ => indicator_le_indicator ?_
    have h1 : U.indicator ((f + h) ∘ j) = U.indicator (f ∘ j) + U.indicator (h ∘ j) :=
      indicator_add' _ _ _
    rw [h1]
    exact J.add_le (measurable_indicator_comp hj hU hUj hf)
      (measurable_indicator_comp hj hU hUj hh) _
  smul c f hf := by
    have h1 : U.indicator ((fun x => c * f x) ∘ j) = fun x => c * U.indicator (f ∘ j) x := by
      ext x
      by_cases hx : x ∈ U <;> simp [hx]
    rw [h1, J.smul c (measurable_indicator_comp hj hU hUj hf)]
    ext y
    by_cases hy : y ∈ S <;> simp [hy]
  measurable hf := measurable_indicator_comp hj.symm hS hSj
    (J.measurable (measurable_indicator_comp hj hU hUj hf))
  eLpNorm_le {f p} hf hp := (eLpNorm_indicator_comp_le hj.symm hSj
    (J.measurable (measurable_indicator_comp hj hU hUj hf)) p).trans
      ((J.eLpNorm_le (measurable_indicator_comp hj hU hUj hf) hp).trans
        (mul_le_mul_right (eLpNorm_indicator_comp_le hj hUj hf p) _))

end FurtherProofs.PropertyP
