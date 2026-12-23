/-
Walls which are carried along identifications.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Carried
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Identification
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Basic

/-!
# Walls which are carried along identifications

A wall in a piece of a four-orbifold with a bundle is a wall in each four-orbifold with a bundle in
which this piece is found.

## Main result

* `FurtherProofs.Orbifold.Wall.exists_carry`: the wall which is carried.
-/

open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {M' : Type*}
  [TopologicalSpace M'] [T2Space M'] [OrbifoldSpace I M'] {T' : MetricFrame I M' 4} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {N : SliceDatum J} {r : ℝ}

/-- **Walls are carried along identifications.**  The function `g` is the place on the new side. -/
theorem Wall.exists_carry (w : Wall F N r) {i : OpenPartialHomeomorph M M'}
    (hi : F.toMetricBundle.IsIdentification F'.toMetricBundle i) (hw : w.core ⊆ i.source)
    {g : M' → ℝ} (hg : Continuous g) (hgi : ∀ x ∈ w.map.target, g (i x) = w.place x)
    (hgt : ∀ y, |g y| < r + 4 → y ∈ i '' w.map.target) :
    ∃ w' : Wall F' N r, w'.core = i '' w.core ∧ w'.place = g ∧ w'.map = w.map.trans i ∧
      ∀ x ∈ i.source, w'.metric.toFun (i x) = w.metric.toFun x := by
  have hc := w.isCompact_core.image_of_continuousOn (i.continuousOn.mono hw)
  obtain ⟨G, hG, hG1⟩ := hi.toIsIdentification.exists_stretch w.metric hc.isClosed
    (image_subset_iff.2 fun x hx => i.map_source (hw hx)) fun x _ h =>
      w.metric_eq_one fun h' => h (mem_image_of_mem i h')
  have hwi := w.target_subset.trans hw
  have ht : (w.map.trans i).target = i '' w.map.target := by
    rw [i.image_eq_target_inter_inv_preimage hwi]
    rfl
  refine ⟨{
    metric := G
    core := i '' w.core
    isCompact_core := hc
    metric_eq_one := hG1 _
    isStraight := fun y => ?_
    map := w.map.trans i
    source_eq := ?_
    isIdentification := w.isIdentification.trans (hi.stretch hG)
    isStraight_mul := fun {c y} hc' hy => ?_
    place := g
    continuous_place := hg
    place_map := fun {p} hp => ?_
    mem_target_iff := fun {y} => ?_
    target_subset := ht ▸ image_mono w.target_subset }, rfl, rfl, rfl, hG⟩
  · by_cases hy : y ∈ i '' w.core
    · obtain ⟨x, hx, rfl⟩ := hy
      exact (hG x (hw hx)).symm ▸ w.isStraight x
    · exact (hG1 y hy).symm ▸ .one
  · exact Eq.trans (inter_eq_left.2 fun p hp => hwi (w.map.map_source hp)) w.source_eq
  · rw [ht] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact (hG x (hwi hx)).symm ▸ w.isStraight_mul hc' hx
  · exact (hgi _ (w.map.map_source hp.1)).trans (w.place_map hp.1)
  · rw [ht]
    refine ⟨?_, hgt y⟩
    rintro ⟨x, hx, rfl⟩
    exact (hgi x hx).symm ▸ w.mem_target_iff.1 hx

end FurtherProofs.Orbifold
