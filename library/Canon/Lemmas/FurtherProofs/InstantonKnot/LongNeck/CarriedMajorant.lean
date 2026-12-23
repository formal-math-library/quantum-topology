/-
Averaging operators carried along identifications of Riemannian manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationVolume
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Perturbation

/-!
# Majorants and identifications

An averaging operator on one Riemannian manifold acts on the functions on another, if parts of both
are identified: functions are carried to the first manifold and their averages back.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.IsIdentification.carryMajorant`.
-/

open scoped Manifold ContDiff ENNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (Majorant)

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame.IsIdentification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I M n}
  {T' : MetricFrame I' N n} {j : OpenPartialHomeomorph N M} {U : Set N} {S : Set M} {f : M → ℝ≥0∞}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] in
/-- Functions carried along an identification are measurable. -/
theorem measurable_indicator_comp (h : T'.IsIdentification T j) (hU : MeasurableSet U)
    (hUj : U ⊆ j.source) (hf : Measurable f) : Measurable (U.indicator (f ∘ j)) := by
  refine measurable_of_restrict_of_restrict_compl hU ?_ ?_
  · have h1 : U.domRestrict (U.indicator (f ∘ j)) = f ∘ U.domRestrict j :=
      funext fun x => indicator_of_mem x.2 _
    rw [h1]
    exact hf.comp (h.contMDiffOn.continuousOn.mono hUj).domRestrict.measurable
  · have h1 : Uᶜ.domRestrict (U.indicator (f ∘ j)) = 0 :=
      funext fun x => indicator_of_notMem x.2 _
    rw [h1]
    exact measurable_zero

variable [BoundarylessManifold I' N] [SigmaCompactSpace N]

/-- The norm of a function carried along an identification. -/
theorem eLpNorm_indicator_comp_le (h : T'.IsIdentification T j) (hUj : U ⊆ j.source)
    (hf : Measurable f) (p : ℝ≥0∞) :
    eLpNorm (U.indicator (f ∘ j)) p T'.volume ≤ eLpNorm f p T.volume := by
  have h1 : eLpNorm (U.indicator (f ∘ j)) p T'.volume ≤
      eLpNorm (j.source.indicator (f ∘ j)) p T'.volume :=
    eLpNorm_mono_enorm fun x => indicator_le_indicator_of_subset hUj (fun _ => zero_le) x
  refine h1.trans ?_
  rw [eLpNorm_indicator_eq_eLpNorm_restrict j.open_source.measurableSet,
    ← eLpNorm_map_measure hf.aestronglyMeasurable h.aemeasurable, h.map_restrict]
  exact eLpNorm_mono_measure f Measure.restrict_le_self

variable [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- **Majorants are carried along identifications.** -/
def carryMajorant (h : T'.IsIdentification T j) (J : Majorant T'.volume) (hU : MeasurableSet U)
    (hUj : U ⊆ j.source) (hS : MeasurableSet S) (hSj : S ⊆ j.target) : Majorant T.volume where
  toFun f := S.indicator (J.toFun (U.indicator (f ∘ j)) ∘ j.symm)
  bound := J.bound
  mono {f g} hfg y := by
    have h1 : U.indicator (f ∘ j) ≤ U.indicator (g ∘ j) := fun x =>
      indicator_le_indicator (hfg (j x))
    exact indicator_le_indicator (J.mono h1 (j.symm y))
  add_le {f g} hf hg := by
    rw [← indicator_add']
    refine fun _ => indicator_le_indicator ?_
    have h1 : U.indicator ((f + g) ∘ j) = U.indicator (f ∘ j) + U.indicator (g ∘ j) :=
      indicator_add' _ _ _
    rw [h1]
    exact J.add_le (h.measurable_indicator_comp hU hUj hf) (h.measurable_indicator_comp hU hUj hg) _
  smul c f hf := by
    have h1 : U.indicator ((fun x => c * f x) ∘ j) = fun x => c * U.indicator (f ∘ j) x := by
      ext x
      by_cases hx : x ∈ U <;> simp [hx]
    rw [h1, J.smul c (h.measurable_indicator_comp hU hUj hf)]
    ext y
    by_cases hy : y ∈ S <;> simp [hy]
  measurable hf := h.symm.measurable_indicator_comp hS hSj
    (J.measurable (h.measurable_indicator_comp hU hUj hf))
  eLpNorm_le {f p} hf hp := (h.symm.eLpNorm_indicator_comp_le hSj
    (J.measurable (h.measurable_indicator_comp hU hUj hf)) p).trans
      ((J.eLpNorm_le (h.measurable_indicator_comp hU hUj hf) hp).trans
        (mul_le_mul_right (h.eLpNorm_indicator_comp_le hUj hf p) _))

end FurtherProofs.InstantonKnot.MetricFrame.IsIdentification
