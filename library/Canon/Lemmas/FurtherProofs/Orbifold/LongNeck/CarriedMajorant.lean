/-
Averaging operators carried along identifications of Riemannian manifolds, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationVolume
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Perturbation

/-!
# Majorants and identifications over orbifolds

An averaging operator on one Riemannian manifold acts on the functions on another, if parts of both
are identified: functions are carried to the first manifold and their averages back.

## Main definition

* `FurtherProofs.Orbifold.MetricFrame.IsIdentification.carryMajorant`.
-/

open scoped Manifold ContDiff ENNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (Majorant)

noncomputable section

namespace FurtherProofs.Orbifold.MetricFrame.IsIdentification

/-- Functions carried along a partial homeomorphism are measurable. -/
private theorem measurable_indicator_comp {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (j : OpenPartialHomeomorph X Y) {U : Set X} (hU : MeasurableSet U) (hUj : U ⊆ j.source)
    {f : Y → ℝ≥0∞} (hf : Measurable f) : Measurable (U.indicator (f ∘ j)) := by
  refine measurable_of_restrict_of_restrict_compl hU ?_ ?_
  · have h1 : U.domRestrict (U.indicator (f ∘ j)) = f ∘ U.domRestrict j :=
      funext fun x => indicator_of_mem x.2 _
    rw [h1]
    exact hf.comp (j.continuousOn.mono hUj).domRestrict.measurable
  · have h1 : Uᶜ.domRestrict (U.indicator (f ∘ j)) = 0 :=
      funext fun x => indicator_of_notMem x.2 _
    rw [h1]
    exact measurable_zero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [OrbifoldSpace I' N]
  [I'.Boundaryless] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I M n}
  {T' : MetricFrame I' N n} {j : OpenPartialHomeomorph N M} {U : Set N} {S : Set M} {f : M → ℝ≥0∞}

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
    exact J.add_le (measurable_indicator_comp j hU hUj hf) (measurable_indicator_comp j hU hUj hg) _
  smul c f hf := by
    have h1 : U.indicator ((fun x => c * f x) ∘ j) = fun x => c * U.indicator (f ∘ j) x := by
      ext x
      by_cases hx : x ∈ U <;> simp [hx]
    rw [h1, J.smul c (measurable_indicator_comp j hU hUj hf)]
    ext y
    by_cases hy : y ∈ S <;> simp [hy]
  measurable hf := measurable_indicator_comp j.symm hS hSj
    (J.measurable (measurable_indicator_comp j hU hUj hf))
  eLpNorm_le {f p} hf hp := (h.symm.eLpNorm_indicator_comp_le hSj
    (J.measurable (measurable_indicator_comp j hU hUj hf)) p).trans
      ((J.eLpNorm_le (measurable_indicator_comp j hU hUj hf) hp).trans
        (mul_le_mul_right (h.eLpNorm_indicator_comp_le hUj hf p) _))

end FurtherProofs.Orbifold.MetricFrame.IsIdentification
