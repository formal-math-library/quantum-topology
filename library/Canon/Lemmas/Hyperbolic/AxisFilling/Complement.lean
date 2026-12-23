/-
Spaces that complete a hyperbolic length space.
-/
import Canon.Hyperbolic.ConeVolume
import Canon.Lemmas.Hyperbolic.AxisFilling.ConeChart
import Canon.Lemmas.Hyperbolic.Branched.Volume

/-!
# Completions of hyperbolic length spaces

A space that contains a hyperbolic length space isometrically as the dense complement of a locus is
hyperbolic off the locus, and its distance off the locus is the infimum of the lengths of paths.  If
there are developing maps about the locus for which a turn is a rotation, it is a cone manifold, and
it has the volume of the length space.

## Main results

* `Hyperbolic.isConeManifold_of_range_eq_compl`
* `Hyperbolic.metricVolume_eq_of_range_eq_compl`
-/

open Set Metric Topology Filter MeasureTheory
open scoped ENNReal

namespace Hyperbolic

open ConeModel

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {ι : X → Y} (hι : Isometry ι) {Sing : Set Y}
  (hrange : range ι = Singᶜ)
include hι hrange

/-- The points of the complement are centres of hyperbolic balls. -/
theorem hasSmoothChart_of_range_eq_compl (hcl : ∀ y ∈ Sing, y ∈ closure Singᶜ) {x : X}
    (h : HasSmoothChart X x) : HasSmoothChart Y (ι x) := by
  obtain ⟨ε, hε, f, f1, f2⟩ := id h
  refine HasSmoothChart.of_isometry hι hε (fun y hy => by_contra fun hy' => ?_) h
  rw [hrange, notMem_compl_iff] at hy'
  obtain ⟨u, hu, huy⟩ := mem_closure_iff_seq_limit.1 (hcl y hy')
  rw [← hrange] at hu
  obtain ⟨N, hN⟩ := eventually_atTop.1 (huy.eventually (isOpen_ball.mem_nhds hy))
  choose v hv using fun n => hu (n + N)
  have hvu : Tendsto (fun n => ι (v n)) atTop (𝓝 y) := by
    simp only [hv]
    exact huy.comp (tendsto_add_atTop_nat N)
  have hvx : ∀ n, v n ∈ ball x ε := fun n => by
    rw [mem_ball, ← hι.dist_eq, hv]
    exact hN _ (Nat.le_add_left _ _)
  have h1 : CauchySeq fun n => f (v n) := Metric.cauchySeq_iff.2 fun δ hδ => by
    obtain ⟨n, hn⟩ := Metric.cauchySeq_iff.1 hvu.cauchySeq δ hδ
    refine ⟨n, fun i hi j hj => ?_⟩
    rw [f1 _ (hvx i) _ (hvx j), ← hι.dist_eq]
    exact hn i hi j hj
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete h1
  have h2 : dist z (f x) = dist y (ι x) := by
    refine tendsto_nhds_unique (hz.dist tendsto_const_nhds)
      ((hvu.dist tendsto_const_nhds).congr fun n => ?_)
    rw [f1 _ (hvx n) _ (mem_ball_self hε), hι.dist_eq]
  obtain ⟨x', hx', rfl⟩ : z ∈ f '' ball x ε := by
    rw [f2, mem_ball, h2]
    exact hy
  have h3 : Tendsto (fun n => ι (v n)) atTop (𝓝 (ι x')) := by
    refine tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 hz).congr fun n => ?_)
    rw [f1 _ (hvx n) _ hx', hι.dist_eq]
  have h4 : y ∈ range ι := ⟨x', tendsto_nhds_unique h3 hvu⟩
  rw [hrange] at h4
  exact h4 hy'

/-- The distance off the locus is the infimum of the lengths of paths. -/
theorem isLengthOff_of_range_eq_compl
    (hlen : ∀ x x' : X, edist x x' = ⨅ γ : Path x x', eVariationOn γ univ) : IsLengthOff Sing := by
  intro y hy y' hy' δ hδ
  obtain ⟨x, rfl⟩ : y ∈ range ι := hrange ▸ hy
  obtain ⟨x', rfl⟩ : y' ∈ range ι := hrange ▸ hy'
  have h1 : ⨅ γ : Path x x', eVariationOn γ univ < edist x x' + ENNReal.ofReal δ := by
    rw [← hlen]
    exact ENNReal.lt_add_right (edist_ne_top _ _) (ENNReal.ofReal_pos.2 hδ).ne'
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.1 h1
  refine ⟨γ.map hι.continuous, fun t => ?_, ?_⟩
  · rw [← notMem_compl_iff, not_not, ← hrange]
    exact mem_range_self _
  · rw [hι.edist_eq]
    exact (eVariationOn.eq_of_locally_edist_eq fun t => ⟨univ, isOpen_univ, mem_univ t,
      fun a _ b _ => hι.edist_eq _ _⟩).trans_le hγ.le

/-- **A completion by axes is a cone manifold.** -/
theorem isConeManifold_of_range_eq_compl [CompleteSpace Y] (hX : ∀ x, HasSmoothChart X x)
    (hlen : ∀ x x' : X, edist x x' = ⨅ γ : Path x x', eVariationOn γ univ) {α : Y → ℝ}
    (hD : ∀ y ∈ Sing, ∃ (D : AxisDevelopment Y Sing) (s : ℝ), D.angle = α y ∧ D.chart (0, s) = y) :
    IsConeManifold Y Sing α := by
  have hs : ∀ y ∉ Sing, HasSmoothChart Y y := fun y hy => by
    obtain ⟨x, rfl⟩ : y ∈ range ι := hrange ▸ hy
    refine hasSmoothChart_of_range_eq_compl hι hrange (fun z hz => ?_) (hX x)
    obtain ⟨D, s, -, rfl⟩ := hD z hz
    exact D.chart_mem_closure _
  refine ⟨hs, fun y hy => ?_⟩
  obtain ⟨D, s, h1, rfl⟩ := hD y hy
  rw [← h1]
  exact ⟨D.angle_pos, D.hasConeChart (isLengthOff_of_range_eq_compl hι hrange hlen) hs s⟩

/-- **The singular locus has no volume.** -/
theorem metricVolume_eq_of_range_eq_compl [SecondCountableTopology Y] {α : Y → ℝ}
    (h : IsConeManifold Y Sing α) :
    deformedVolume.metricVolume Y = deformedVolume.metricVolume X := by
  let _ : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have h1 := hι.euclideanHausdorffMeasure_image (d := 3) univ
  rw [image_univ, hrange] at h1
  refine Eq.trans (le_antisymm ?_ (measure_mono (subset_univ _))) h1
  change (μHE[3] : Measure Y) univ ≤ _
  rw [← compl_union_self Sing]
  refine (measure_union_le _ _).trans_eq ?_
  rw [Branched.measure_sing_eq_zero fun y hy => (h.2 y hy).2, add_zero]

end Hyperbolic
