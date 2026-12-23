/-
An incomplete hyperbolic metric of finite volume on the space underlying hyperbolic 3-space.
-/
import Canon.Lemmas.Hyperbolic.ConeModel
import Canon.Lemmas.Hyperbolic.HausdorffVolume
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# An incomplete hyperbolic metric of finite volume on `H³`

The space underlying hyperbolic 3-space is homeomorphic to an open subset of hyperbolic 3-space
of finite volume, contained in the box `‖z‖ < 1`, `1 < t < 3`.  Pulling the hyperbolic distance
back by such a homeomorphism gives a distance on `H³` that induces its topology and is locally
isometric to hyperbolic space, with finite volume.

## Main results

* `Hyperbolic.UpperHalfSpace.boxMap`: an open embedding of hyperbolic 3-space in itself with range
  in the box; `isOpenEmbedding_boxMap`, `volume_range_boxMap_lt_top`.
* `Hyperbolic.hausdorffVolume_induced`: the total Hausdorff measure of an induced distance.
* `Hyperbolic.ConeModel.exists_metricSpace_hausdorffVolume_lt_top`: the distance.
-/

open Real Set Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Hyperbolic

namespace UpperHalfSpace

/-- The map of `ℂ × ℝ` into the box `‖z‖ < 1`, `1 < t < 3` that contracts `ℂ × ℝ` onto its open
unit ball, by `q ↦ q / √(1 + ‖q‖²)`, and then raises it by `2`. -/
def boxCoords (q : ℂ × ℝ) : ℂ × ℝ :=
  (Homeomorph.unitBall q : ℂ × ℝ) + (0, 2)

/-- The map into the box is an open embedding of `ℂ × ℝ`. -/
theorem isOpenEmbedding_boxCoords : IsOpenEmbedding boxCoords :=
  (Homeomorph.addRight ((0 : ℂ), (2 : ℝ))).isOpenEmbedding.comp
    (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding)

/-- The first coordinate of a value of `boxCoords` has norm less than `1`. -/
theorem norm_boxCoords_fst_lt (q : ℂ × ℝ) : ‖(boxCoords q).1‖ < 1 := by
  have h : ‖(Homeomorph.unitBall q : ℂ × ℝ)‖ < 1 :=
    mem_ball_zero_iff.1 (Homeomorph.unitBall q).2
  have h1 : (boxCoords q).1 = (Homeomorph.unitBall q : ℂ × ℝ).1 := by
    simp [boxCoords]
  rw [h1]
  exact lt_of_le_of_lt (norm_fst_le _) h

/-- The height of a value of `boxCoords` lies strictly between `1` and `3`. -/
theorem boxCoords_snd_mem (q : ℂ × ℝ) : 1 < (boxCoords q).2 ∧ (boxCoords q).2 < 3 := by
  have h : ‖(Homeomorph.unitBall q : ℂ × ℝ)‖ < 1 :=
    mem_ball_zero_iff.1 (Homeomorph.unitBall q).2
  have h1 : (boxCoords q).2 = (Homeomorph.unitBall q : ℂ × ℝ).2 + 2 := by
    simp [boxCoords]
  have h2 : |(Homeomorph.unitBall q : ℂ × ℝ).2| < 1 := by
    rw [← Real.norm_eq_abs]
    exact lt_of_le_of_lt (norm_snd_le _) h
  rw [h1]
  constructor <;> linarith [abs_lt.1 h2]

/-- A map of hyperbolic 3-space into its box `‖z‖ < 1`, `1 < t < 3`: in the coordinates `(z, t)`
it is `boxCoords`. -/
def boxMap (p : UpperHalfSpace) : UpperHalfSpace :=
  mk (boxCoords (coords p)).1 (boxCoords (coords p)).2
    (lt_trans one_pos (boxCoords_snd_mem (coords p)).1)

/-- The map into the box is an open embedding of hyperbolic 3-space in itself. -/
theorem isOpenEmbedding_boxMap : IsOpenEmbedding boxMap :=
  IsOpenEmbedding.of_comp boxMap isOpenEmbedding_coords
    (isOpenEmbedding_boxCoords.comp isOpenEmbedding_coords)

/-- The range of the map into the box has finite hyperbolic volume. -/
theorem volume_range_boxMap_lt_top : volume (range boxMap) < ⊤ := by
  have hsub : range boxMap ⊆ {p : UpperHalfSpace | ‖p.z‖ < p.t * Real.sinh 1 ∧ 1 ≤ p.t ∧
      p.t < Real.exp 2} := by
    rintro _ ⟨p, rfl⟩
    have h1 : ‖(boxMap p).z‖ < 1 := norm_boxCoords_fst_lt (coords p)
    have h2 : 1 < (boxMap p).t ∧ (boxMap p).t < 3 := boxCoords_snd_mem (coords p)
    have h3 : (1 : ℝ) ≤ Real.sinh 1 := Real.self_le_sinh_iff.2 zero_le_one
    have h4 : (2 : ℝ) + 1 < Real.exp 2 := Real.add_one_lt_exp (by norm_num)
    refine ⟨?_, h2.1.le, by linarith⟩
    nlinarith
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [volume_tubeSlab (by norm_num) zero_le_one]
  exact ENNReal.ofReal_lt_top

end UpperHalfSpace

/-- The total Hausdorff measure of the distance that an injective map to a metric space induces
is the total Hausdorff measure of the range of the map. -/
theorem hausdorffVolume_induced {Y Z : Type*} [MetricSpace Z] (f : Y → Z)
    (hf : Function.Injective f) (d : ℕ) :
    @hausdorffVolume d Y (MetricSpace.induced f hf inferInstance).toEMetricSpace =
      hausdorffVolume d ↥(range f) := by
  let _ : MetricSpace Y := MetricSpace.induced f hf inferInstance
  have iso : Y ≃ᵢ ↥(range f) :=
    ⟨Equiv.ofInjective f hf, fun a b => by
      rw [Subtype.edist_eq]
      simp only [Equiv.toFun_as_coe, Equiv.ofInjective_apply]
      rfl⟩
  exact hausdorffVolume_eq_of_isometryEquiv iso d

namespace ConeModel

open UpperHalfSpace

/-- The space underlying hyperbolic 3-space carries a distance that induces its topology, for
which every point is the centre of a ball isometric to a ball of hyperbolic space, and for which
the volume of the whole space is finite. -/
theorem exists_metricSpace_hausdorffVolume_lt_top :
    ∃ m : MetricSpace UpperHalfSpace,
      m.toUniformSpace.toTopologicalSpace = UpperHalfSpace.instTopologicalSpace ∧
      (∀ y : UpperHalfSpace, @HasSmoothChart UpperHalfSpace m y) ∧
      @hausdorffVolume 3 UpperHalfSpace m.toEMetricSpace < ⊤ := by
  have he := isOpenEmbedding_boxMap
  refine ⟨MetricSpace.induced boxMap he.injective inferInstance, ?_, fun y => ?_, ?_⟩
  · exact he.isInducing.eq_induced.symm
  · obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 he.isOpen_range (boxMap y) (mem_range_self y)
    refine ⟨ε, hε, boxMap, fun a _ b _ => rfl, ?_⟩
    ext q
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hq
      obtain ⟨a, rfl⟩ := hsub hq
      exact ⟨a, hq, rfl⟩
  · rw [hausdorffVolume_induced, hausdorffVolume_three_subtype]
    exact volume_range_boxMap_lt_top

end ConeModel

end Hyperbolic
