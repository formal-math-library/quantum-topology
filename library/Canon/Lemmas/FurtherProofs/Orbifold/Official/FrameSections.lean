/-
Sections of a bundle over the orbifold of a bifold in the frames of the charts.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.ChartMap
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ChartFrames

/-!
# Sections in smooth frames of the charts

At the regular points of a chart the smooth sections of a bundle over the orbifold of a bifold are
the smooth functions in a smooth frame of the chart.

## Main result

* `FurtherProofs.Orbifold.Official.IsChartFrame.isSmoothAt_iff`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb GaugeAnalysis
open FarTopology.Excision.FrameHolonomy (isRotation_star)
open GaugeAnalysis.BifoldConnection (contDiff_star dense_setOf_isFree)
open FurtherProofs.InstantonKnot.Official (exists_contDiff_quaternionTurn isRotation_imTurn
  quaternionTurn quaternionTurn_imTurn quaternionTurn_mul_apply quaternionTurn_one)
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M S}
  {T : MetricFrame 𝓘(ℝ, Coord n) (Bifold A) n} {F : QuaternionBundle T} {i : A.Index}
  {V : Coord n → End3} {x : Coord n}

/-- **Smooth sections** in a smooth frame of a chart, at a regular point. -/
theorem IsChartFrame.isSmoothAt_iff (h : IsChartFrame F i V) (hx : A.IsRegularPoint i x)
    {f : Bifold A → ℍ[ℝ]} : F.IsSmoothAt f (A.chart i x) ↔
      ContDiffAt ℝ ∞ (fun y => quaternionTurn (V y) (f (A.chart i y))) x := by
  obtain ⟨e, hie, hxe, hex, hl, hee⟩ := exists_chosenChart hx.1
  let l := T.cover.index (chosen i x)
  have hO : IsOpen (e.source ∩ e ⁻¹' T.cover.source l) :=
    e.isOpen_inter_preimage (T.cover.isOpen_source l)
  have hxO : x ∈ e.source ∩ e ⁻¹' T.cover.source l :=
    ⟨hxe, by rw [mem_preimage, hex]; exact T.cover.mem_source_index _⟩
  obtain ⟨c, hc, hcr, hcV⟩ := exists_smoothFactor (isRotation_gaugeAlong F l (chosen i x).index
    (toChosen i x)) h.isRotation (dense_setOf_isFree (A.axes i)) hO fun y hy =>
      h.isSmoothChange hl hy.1 (by rw [← hee y]; exact hy.2)
  obtain ⟨Λ, hΛ, hΛ'⟩ := exists_contDiff_quaternionTurn
  have h1 : ∀ᶠ y in 𝓝 x, quaternionTurn (V y) (f (A.chart i y)) =
      quaternionTurn (c y) (F.cover.read l (f ∘ proj) (e y)) := by
    filter_upwards [hO.mem_nhds hxO, (isOpen_setOf_isFree (A.axes i)).mem_nhds hx.2] with y hy hf
    have h2 := hcV y ⟨hy, hf⟩
    rw [gaugeAlong, ← hee y] at h2
    rw [← h2, quaternionTurn_mul_apply (hcr y) (isRotation_imTurn (F.turn_mul l _)),
      quaternionTurn_imTurn (F.turn_mul l _), ← hie.proj_apply hy.1]
    rfl
  have h2 := hc.contDiffAt (hO.mem_nhds hxO)
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · have h3 : ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, ℍ[ℝ]) ∞ (F.cover.read l (f ∘ proj)) (e x) := by
      rw [hex]
      exact hf
    refine ((hΛ.contDiffAt.comp x h2).clm_apply (h3.comp x (hie.contMDiffOn.contMDiffAt
      (e.open_source.mem_nhds hxe))).contDiffAt).congr_of_eventuallyEq (h1.mono fun y hy => ?_)
    exact hy.trans (hΛ' _ (hcr y) _).symm
  · have h3 : ContDiffAt ℝ ∞ (fun y => Λ (star (c y)) (quaternionTurn (V y) (f (A.chart i y)))) x :=
      (hΛ.contDiffAt.comp x (contDiff_star.contDiffAt.comp x h2)).clm_apply hf
    have h4 : e.symm (chosen i x) = x := by rw [← hex, e.left_inv hxe]
    have h5 : chosen i x ∈ e.target := hex ▸ e.map_source hxe
    have h6 := hie.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds h5)
    refine ContMDiffAt.congr_of_eventuallyEq (f := fun z => Λ (star (c (e.symm z)))
      (quaternionTurn (V (e.symm z)) (f (A.chart i (e.symm z))))) (ContMDiffAt.comp _
        (h4.symm ▸ h3.contMDiffAt) h6) ?_
    have h7 := e.symm.continuousAt h5
    rw [ContinuousAt, h4] at h7
    filter_upwards [h7.eventually h1, e.open_target.mem_nhds h5] with z hz hz'
    rw [hz, e.right_inv hz', hΛ' _ (isRotation_star (hcr _)),
      ← quaternionTurn_mul_apply (isRotation_star (hcr _)) (hcr _), (hcr _).1, quaternionTurn_one]
    rfl

end FurtherProofs.Orbifold.Official
